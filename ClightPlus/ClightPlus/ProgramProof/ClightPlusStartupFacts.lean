module
public import ClightPlus.ProgramProof.ClightPlusStartupProof
@[expose] public section
namespace ClightPlus.StartupProof
open StartupSpec

theorem byte_roundtrip (b : Byte.int) :
    decode_val Mint8unsigned (encode_val Mint8unsigned (Startup.byte_value b)) =
      Startup.byte_value b := by
  have RANGE : 0 ≤ Byte.unsigned b ∧ Byte.unsigned b < 256 := by
    simpa [Byte.modulus, wordModulus] using Byte.unsigned_range b
  have REPR : Int.unsigned (Int.repr (Byte.unsigned b)) = Byte.unsigned b :=
    Int.unsigned_repr _ ⟨RANGE.1, le_trans (by omega) (by decide : 255 ≤ Int.max_unsigned)⟩
  have EXT : Int.zero_ext 8 (Int.repr (Byte.unsigned b)) = Int.repr (Byte.unsigned b) := by
    apply word_ext
    change Int.unsigned _ = Int.unsigned _
    rw [Int.zero_ext_mod _ _ (by decide), REPR]
    change Byte.unsigned b % 256 = Byte.unsigned b
    exact _root_.Int.emod_eq_of_lt RANGE.1 RANGE.2
  have ROUND := decode_encode_val_general (Startup.byte_value b) Mint8unsigned Mint8unsigned
  simpa only [Startup.byte_value, decode_encode_val, EXT] using ROUND

theorem string_terminator (bytes : List Byte.int) :
    string_contents bytes = encoded Mint8unsigned (bytes.map Startup.byte_value) ++
      encode_val Mint8unsigned (Startup.byte_value Byte.zero) := by
  simp [string_contents, encoded]

theorem argv_sentinel (ps : List val) :
    encoded Mptr (ps ++ [Vnullptr]) = encoded Mptr ps ++ encode_val Mptr Vnullptr := by
  simp [encoded]

theorem empty_argv_sentinel : encoded Mptr ([] ++ [Vnullptr]) = encode_val Mptr Vnullptr := by
  simp [encoded]

theorem sentinel_roundtrip : decode_val Mptr (encode_val Mptr Vnullptr) = Vnullptr := by
  have ROUND := decode_encode_val_general Vnullptr Mptr Mptr
  simpa [Mptr, Vnullptr, Archi.ptr64, decode_encode_val] using ROUND
end ClightPlus.StartupProof
