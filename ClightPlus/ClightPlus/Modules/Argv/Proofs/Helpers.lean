module
public import ClightPlus.Modules.Argv.Layout
public import ClightPlus.ProgramProof.ClightPlusStartupFacts
@[expose] public section
namespace ClightPlus.Modules.Argv.Proofs.Helpers

theorem sentinel_bound (args : Startup.arguments) (VALID : Startup.valid_input args) :
    0 ≤ Startup.argc args * size_chunk Mptr ∧
      Startup.argc args * size_chunk Mptr ≤ Ptrofs.max_unsigned := by
  have LO := VALID.1.1
  have HI := VALID.2.2.2
  simp only [Startup.array_size, Mptr, Archi.ptr64, if_true, size_chunk] at *
  omega

theorem sentinel_offset (args : Startup.arguments) (VALID : Startup.valid_input args) :
    Ptrofs.add Ptrofs.zero
      (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr (Startup.argc args)))) =
      Ptrofs.repr (Startup.argc args * size_chunk Mptr) := by
  rw [Ptrofs.add_zero_l]
  simp only [Ptrofs.of_ints, StartupProof.argc_signed args VALID]
  have MUL (x y : ptrofs) : Ptrofs.mul x y =
      Ptrofs.repr (Ptrofs.unsigned x * Ptrofs.unsigned y) := by
    simp only [Ptrofs.mul, Ptrofs.repr, wordMul, Ptrofs.unsigned, Ptrofs.intval]
  rw [MUL]
  rw [Ptrofs.unsigned_repr 8 (by simp [Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus, Ptrofs.wordsize, Archi.ptr64]),
    Ptrofs.unsigned_repr _ ⟨VALID.1.1, le_trans VALID.1.2 (by simp [Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus, Ptrofs.wordsize, Archi.ptr64, Int.max_signed, wordMaxSigned, wordHalfModulus])⟩]
  simp [Mptr, Archi.ptr64, size_chunk, _root_.Int.mul_comm]

theorem string_head (bytes : List Byte.int) : ∃ tail,
    StartupSpec.string_contents bytes =
      encode_val Mint8unsigned (Startup.byte_value (bytes.headD Byte.zero)) ++ tail := by
  cases bytes with
  | nil => exact ⟨[], by simp [StartupSpec.string_contents, StartupSpec.encoded]⟩
  | cons b rest => exact ⟨StartupSpec.string_contents rest, rfl⟩

theorem byte_cast (b : Byte.int) :
    Int.zero_ext 8 (Int.zero_ext 8 (Int.sign_ext 8 (Int.repr (Byte.unsigned b)))) =
      Int.repr (Byte.unsigned b) := by
  rw [Int.zero_ext_idem _ _ (by decide)]
  have RANGE : 0 ≤ Byte.unsigned b ∧ Byte.unsigned b < 256 := by
    simpa [Byte.modulus, wordModulus] using Byte.unsigned_range b
  apply word_ext
  simp only [Int.zero_ext, Int.sign_ext, wordZeroExt, wordSignExt,
    Int.repr, wordRepr, wordModulus]
  simp
  split <;> omega
end ClightPlus.Modules.Argv.Proofs.Helpers
