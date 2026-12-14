/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Clight
import Mathlib.Tactic.IntervalCases
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Definitions used by generated Clight files -/

namespace ClightPlus.Clightdefs

@[rocq_alias Clightdefs.tvoid]
abbrev tvoid := Ctypes.Tvoid
@[rocq_alias Clightdefs.tschar]
def tschar := Ctypes.Tint Ctypes.I8 Ctypes.Signed Ctypes.noattr
@[rocq_alias Clightdefs.tuchar]
def tuchar := Ctypes.Tint Ctypes.I8 Ctypes.Unsigned Ctypes.noattr
@[rocq_alias Clightdefs.tshort]
def tshort := Ctypes.Tint Ctypes.I16 Ctypes.Signed Ctypes.noattr
@[rocq_alias Clightdefs.tushort]
def tushort := Ctypes.Tint Ctypes.I16 Ctypes.Unsigned Ctypes.noattr
@[rocq_alias Clightdefs.tint]
def tint := Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr
@[rocq_alias Clightdefs.tuint]
def tuint := Ctypes.Tint Ctypes.I32 Ctypes.Unsigned Ctypes.noattr
@[rocq_alias Clightdefs.tbool]
def tbool := Ctypes.Tint Ctypes.IBool Ctypes.Unsigned Ctypes.noattr
@[rocq_alias Clightdefs.tlong]
def tlong := Ctypes.Tlong Ctypes.Signed Ctypes.noattr
@[rocq_alias Clightdefs.tulong]
def tulong := Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr
@[rocq_alias Clightdefs.tfloat]
def tfloat := Ctypes.Tfloat Ctypes.F32 Ctypes.noattr
@[rocq_alias Clightdefs.tdouble]
def tdouble := Ctypes.Tfloat Ctypes.F64 Ctypes.noattr
@[rocq_alias Clightdefs.tptr]
def tptr (t : Ctypes.type) := Ctypes.Tpointer t Ctypes.noattr
@[rocq_alias Clightdefs.tarray]
def tarray (t : Ctypes.type) (sz : _root_.Int) := Ctypes.Tarray t sz Ctypes.noattr

@[rocq_alias Clightdefs.volatile_attr]
def volatile_attr : Ctypes.attr := ⟨true, none⟩

@[rocq_alias Clightdefs.tattr]
def tattr (a : Ctypes.attr) : Ctypes.type → Ctypes.type
  | Ctypes.Tvoid => Ctypes.Tvoid
  | Ctypes.Tint sz si _ => Ctypes.Tint sz si a
  | Ctypes.Tlong si _ => Ctypes.Tlong si a
  | Ctypes.Tfloat sz _ => Ctypes.Tfloat sz a
  | Ctypes.Tpointer elt _ => Ctypes.Tpointer elt a
  | Ctypes.Tarray elt sz _ => Ctypes.Tarray elt sz a
  | Ctypes.Tfunction args res cc => Ctypes.Tfunction args res cc
  | Ctypes.Tstruct id _ => Ctypes.Tstruct id a
  | Ctypes.Tunion id _ => Ctypes.Tunion id a

@[rocq_alias Clightdefs.tvolatile]
def tvolatile (ty : Ctypes.type) := tattr volatile_attr ty
@[rocq_alias Clightdefs.talignas]
def talignas (n : Nat) (ty : Ctypes.type) := tattr ⟨false, some n⟩ ty
@[rocq_alias Clightdefs.tvolatile_alignas]
def tvolatile_alignas (n : Nat) (ty : Ctypes.type) := tattr ⟨true, some n⟩ ty

/-! ## Constructor for programs and compilation units -/

@[rocq_alias Clightdefs.wf_composites]
def wf_composites (types : List Ctypes.composite_definition) : Prop :=
  match Ctypes.build_composite_env types with
  | Errors.OK _ => True
  | Errors.Error _ => False

@[rocq_alias Clightdefs.build_composite_env']
def build_composite_env' (types : List Ctypes.composite_definition)
    (WF : wf_composites types) :
    {ce // Ctypes.build_composite_env types = Errors.OK ce} := by
  cases h : Ctypes.build_composite_env types with
  | OK ce => exact ⟨ce, rfl⟩
  | Error msg => simp [wf_composites, h] at WF

@[rocq_alias Clightdefs.mkprogram]
def mkprogram (types : List Ctypes.composite_definition)
    (defs : List (ClightPlus.ident ×
      ClightPlus.globdef Clight.fundef Ctypes.type))
    («public» : List ClightPlus.ident) (main : ClightPlus.ident)
    (WF : wf_composites types) : Clight.program :=
  let ce := build_composite_env' types WF
  { prog_defs := defs
    prog_public := «public»
    prog_main := main
    prog_types := types
    prog_comp_env := ce.val
    prog_comp_env_eq := ce.property }

@[rocq_alias Clightdefs.append_bit_pos]
def append_bit_pos (b : Bool) (p : Pos) : Pos := if b then Pos.xI p else Pos.xO p

def append_bits_pos : Nat → Nat → Pos → Pos
  | 0, _, p => p
  | n + 1, bits, p =>
      append_bit_pos (bits % 2 = 1) (append_bits_pos n (bits / 2) p)

def append_bits_pos_msb : Nat → Nat → Pos → Pos
  | 0, _, p => p
  | n + 1, bits, p =>
      append_bit_pos (bits / 2 ^ n % 2 = 1) (append_bits_pos_msb n bits p)

@[rocq_alias Clightdefs.append_char_pos_default]
def append_char_pos_default (c : Char) (p : Pos) : Pos :=
  append_bits_pos 6 63 (append_bits_pos_msb 8 (c.toNat % 256) p)

@[rocq_alias Clightdefs.append_char_pos]
def append_char_pos (c : Char) (p : Pos) : Pos :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then append_bits_pos 6 (n - 48) p
  else if 97 ≤ n ∧ n ≤ 122 then append_bits_pos 6 (10 + n - 97) p
  else if 65 ≤ n ∧ n ≤ 90 then append_bits_pos 6 (36 + n - 65) p
  else if n = 95 then append_bits_pos 6 62 p
  else append_char_pos_default c p

def ident_of_bytes : List UInt8 → ClightPlus.ident
  | [] => Pos.xH
  | c :: s => append_char_pos (Char.ofNat c.toNat) (ident_of_bytes s)

@[rocq_alias Clightdefs.ident_of_string]
def ident_of_string (s : String) : ClightPlus.ident :=
  ident_of_bytes s.toUTF8.data.toList

@[rocq_alias Clightdefs.decode_n_bits]
def decode_n_bits (rec : Pos → String) : Nat → List Bool → Pos → String
  | 0, l, p =>
      match l with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
          let bit (b : Bool) (n : Nat) := if b then n else 0
          String.singleton (Char.ofNat
            (bit b0 1 + bit b1 2 + bit b2 4 + bit b3 8 +
              bit b4 16 + bit b5 32 + bit b6 64 + bit b7 128)) ++ rec p
      | _ => ""
  | n + 1, l, p =>
      match p with
      | Pos.xO q => decode_n_bits rec n (false :: l) q
      | Pos.xI q => decode_n_bits rec n (true :: l) q
      | Pos.xH => ""

@[rocq_alias Clightdefs.decode_8_bits]
def decode_8_bits (rec : Pos → String) (p : Pos) : String :=
  decode_n_bits rec 8 [] p

/-- The byte-level inverse decoder for CompCert's positive-number identifier encoding. -/
def string_of_ident_raw : Pos → String
  | Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 48) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 49) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 50) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 51) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 52) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 53) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 54) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 55) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 56) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 57) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 97) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 98) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 99) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 100) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 101) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 102) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 103) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 104) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 105) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 106) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 107) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 108) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 109) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 110) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 111) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 112) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 113) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 114) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 115) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 116) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 117) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))) =>
      String.singleton (Char.ofNat 118) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 119) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 120) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 121) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 122) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 65) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 66) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 67) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 68) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 69) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 70) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 71) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 72) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 73) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 74) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 75) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 76) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 77) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 78) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 79) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 80) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 81) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 82) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 83) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 84) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 85) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 86) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 87) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 88) ++ string_of_ident_raw p
  | Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 89) ++ string_of_ident_raw p
  | Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 90) ++ string_of_ident_raw p
  | Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))) =>
      String.singleton (Char.ofNat 95) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 0) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 1) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 2) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 3) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 4) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 5) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 6) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 7) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 8) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 9) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 10) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 11) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 12) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 13) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 14) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 15) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 16) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 17) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 18) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 19) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 20) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 21) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 22) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 23) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 24) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 25) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 26) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 27) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 28) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 29) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 30) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 31) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 32) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 33) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 34) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 35) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 36) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 37) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 38) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 39) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 40) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 41) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 42) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 43) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 44) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 45) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 46) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 47) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 48) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 49) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 50) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 51) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 52) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 53) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 54) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 55) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 56) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 57) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 58) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 59) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 60) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 61) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 62) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 63) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 64) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 65) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 66) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 67) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 68) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 69) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 70) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 71) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 72) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 73) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 74) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 75) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 76) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 77) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 78) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 79) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 80) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 81) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 82) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 83) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 84) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 85) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 86) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 87) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 88) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 89) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 90) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 91) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 92) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 93) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 94) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 95) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 96) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 97) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 98) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 99) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 100) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 101) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 102) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 103) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 104) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 105) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 106) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 107) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 108) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 109) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 110) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 111) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 112) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 113) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 114) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 115) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 116) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 117) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 118) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 119) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 120) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 121) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 122) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 123) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 124) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 125) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 126) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 127) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 128) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 129) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 130) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 131) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 132) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 133) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 134) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 135) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 136) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 137) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 138) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 139) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 140) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 141) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 142) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 143) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 144) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 145) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 146) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 147) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 148) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 149) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 150) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 151) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 152) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 153) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 154) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 155) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 156) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 157) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 158) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 159) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 160) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 161) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 162) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 163) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 164) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 165) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 166) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 167) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 168) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 169) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 170) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 171) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 172) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 173) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 174) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 175) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 176) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 177) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 178) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 179) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 180) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 181) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 182) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 183) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 184) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 185) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 186) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 187) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 188) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 189) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 190) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 191) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 192) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 193) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 194) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 195) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 196) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 197) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 198) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 199) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 200) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 201) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 202) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 203) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 204) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 205) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 206) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 207) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 208) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 209) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 210) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 211) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 212) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 213) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 214) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 215) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 216) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 217) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 218) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 219) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 220) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 221) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 222) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 223) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 224) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 225) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 226) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 227) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 228) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 229) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 230) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 231) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 232) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 233) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 234) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 235) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 236) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 237) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 238) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 239) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 240) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 241) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 242) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 243) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 244) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 245) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 246) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 247) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 248) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 249) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 250) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 251) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 252) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 253) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xO (p)))))))))))))) =>
      String.singleton (Char.ofNat 254) ++ string_of_ident_raw p
  | Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (Pos.xI (p)))))))))))))) =>
      String.singleton (Char.ofNat 255) ++ string_of_ident_raw p
  | _ => ""

def bytes_of_ident (p : Pos) : List UInt8 :=
  (string_of_ident_raw p).toList.map fun c => UInt8.ofNat c.toNat

def string_of_bytes (s : List UInt8) : String :=
  if h : s.toByteArray.IsValidUTF8 then
    String.fromUTF8 s.toByteArray h
  else
    String.ofList (s.map fun c => Char.ofNat c.toNat)

/-- Exact inverse decoder for CompCert's positive-number identifier encoding.

Coq strings are byte strings, whereas Lean strings contain Unicode scalar values.  The CompCert
codec is therefore applied to Lean's UTF-8 bytes.  This preserves the original encoding exactly
for ASCII identifiers and gives an injective conversion for every Lean string. -/
@[rocq_alias Clightdefs.string_of_ident]
def string_of_ident (p : Pos) : String := string_of_bytes (bytes_of_ident p)

private theorem toByteArray_data_toList (s : ByteArray) :
    s.data.toList.toByteArray = s := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

private theorem string_of_bytes_toUTF8 (s : String) :
    string_of_bytes s.toUTF8.data.toList = s := by
  have hvalid : s.toUTF8.data.toList.toByteArray.IsValidUTF8 := by
    simpa only [String.toUTF8_eq_toByteArray, toByteArray_data_toList] using
      s.isValidUTF8
  simp only [string_of_bytes, dif_pos hvalid]
  apply String.toByteArray_inj.mp
  simp only [String.fromUTF8]
  simpa only [String.toUTF8_eq_toByteArray] using
    toByteArray_data_toList s.toByteArray

private theorem ofNat_charOfNat_toNat (c : UInt8) :
    UInt8.ofNat (Char.ofNat c.toNat).toNat = c := by
  rcases c with ⟨⟨n, hn⟩⟩
  change UInt8.ofNat (Char.ofNat n).toNat = ⟨⟨n, hn⟩⟩
  interval_cases n <;> rfl

private theorem string_of_ident_raw_append_byte (c : UInt8) (p : Pos) :
    string_of_ident_raw (append_char_pos (Char.ofNat c.toNat) p) =
      String.singleton (Char.ofNat c.toNat) ++ string_of_ident_raw p := by
  rcases c with ⟨⟨n, hn⟩⟩
  change string_of_ident_raw (append_char_pos (Char.ofNat n) p) =
    String.singleton (Char.ofNat n) ++ string_of_ident_raw p
  interval_cases n <;> rfl

private theorem string_of_ident_raw_ident_of_bytes (s : List UInt8) :
    string_of_ident_raw (ident_of_bytes s) =
      String.ofList (s.map fun c => Char.ofNat c.toNat) := by
  induction s with
  | nil => rfl
  | cons c s ih =>
      rw [ident_of_bytes, string_of_ident_raw_append_byte, ih]
      simp

private theorem bytes_of_ident_ident_of_bytes (s : List UInt8) :
    bytes_of_ident (ident_of_bytes s) = s := by
  rw [bytes_of_ident, string_of_ident_raw_ident_of_bytes]
  simp only [String.toList_ofList, List.map_map]
  induction s with
  | nil => rfl
  | cons c s ih => simp [ofNat_charOfNat_toNat, ih]

@[rocq_alias Clightdefs.string_of_ident_of_string]
theorem string_of_ident_of_string (s : String) :
    string_of_ident (ident_of_string s) = s := by
  rw [string_of_ident, ident_of_string, bytes_of_ident_ident_of_bytes]
  exact string_of_bytes_toUTF8 s

@[rocq_alias Clightdefs.ident_of_string_injective]
theorem ident_of_string_injective (s1 s2 : String)
    (H : ident_of_string s1 = ident_of_string s2) : s1 = s2 := by
  rw [← string_of_ident_of_string s1, ← string_of_ident_of_string s2, H]

end ClightPlus.Clightdefs
