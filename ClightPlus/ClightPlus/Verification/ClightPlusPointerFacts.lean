module
public import ClightPlus.Verification.ClightPlusPure
public import ClightPlus.CompCert.Memdata
@[expose] public section
namespace ClightPlus.ClightPointerFacts
open CRIS itreeS Clight Ctypes Clightdefs
noncomputable section

theorem decode_encode_Mptr_is_ptr p (PTR : is_ptr_val p = true) :
    decode_val Mptr (encode_val Mptr p) = p := by
  have DECODE := decode_encode_val_general p Mint64 Mint64
  cases p <;> simp only [is_ptr_val, Archi.ptr64] at PTR <;> try contradiction
  · simpa only [decode_encode_val, Mptr, Archi.ptr64, if_true] using DECODE
  · simpa only [decode_encode_val, Mptr, Archi.ptr64, if_true] using DECODE

theorem decode_encode_Mptr_not_ptr p (PTR : is_ptr_val p = false) :
    decode_val Mptr (encode_val Mptr p) = Vundef := by
  have DECODE := decode_encode_val_general p Mint64 Mint64
  cases p <;> simp only [is_ptr_val, Archi.ptr64] at PTR <;> try contradiction
  · simpa only [decode_encode_val, Mptr, Archi.ptr64, if_true] using DECODE
  · simpa only [decode_encode_val, Mptr, Archi.ptr64, if_true] using DECODE
  · simpa only [decode_encode_val, Mptr, Archi.ptr64, if_true] using DECODE
  · simpa only [decode_encode_val, Mptr, Archi.ptr64, if_true] using DECODE

variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

omit [callE.{0} -< eff] in
theorem cast_to_ptr_Vlong mode n :
    cast_to_ptr_mode (eff := eff) mode (Vlong n) = Ret (Vlong n) := by
  simp only [cast_to_ptr_mode, Archi.ptr64, if_true]

omit [callE.{0} -< eff] in
theorem cast_to_ptr_Vptr mode b ofs :
    cast_to_ptr_mode (eff := eff) mode (Vptr b ofs) = Ret (Vptr b ofs) := rfl

omit [callE.{0} -< eff] in
theorem cast_to_ptr_Vundef mode :
    cast_to_ptr_mode (eff := eff) mode Vundef = FailureMode.fail mode := rfl

omit [callE.{0} -< eff] in
theorem cast_to_ptr_is_ptr mode p (PTR : is_ptr_val p = true) :
    cast_to_ptr_mode (eff := eff) mode p = Ret p := by
  cases p <;> simp only [is_ptr_val, Archi.ptr64] at PTR <;> try contradiction
  · exact cast_to_ptr_Vlong _ _
  · rfl

theorem sem_add_ptr_one mode ce p ty (PTR : is_ptr_val p = true) :
    sem_add_c_mode (eff := eff) mode ce p (tptr ty) (Vint (Int.repr 1)) tint =
      Ret (Val.addl p (Vptrofs (Ptrofs.repr (sizeof ce ty)))) := by
  have ONE : Int.signed (Int.repr 1) = 1 := by
    simpa only [Int.one] using Int.signed_one (by decide)
  have MUL64 (x : int64) : Int64.mul x (Int64.repr 1) = x := by
    simpa only [Int64.one] using Int64.mul_one x
  cases p <;> simp only [is_ptr_val, Archi.ptr64] at PTR <;> try contradiction
  · simp only [sem_add_c_mode, sem_add_c_body_mode, sem_add_ptr_int_c_mode,
      Cop.classify_add, tptr, tint, typeconv, remove_attributes, change_attributes,
      Archi.ptr64, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      Cop.cast_int_long, Vptrofs, Val.addl]
    rw [ONE]
    rw [MUL64, Ptrofs.agree64_to_int_eq _ _ (Ptrofs.agree64_repr (by simp [Archi.ptr64]) _)]
  · simp only [sem_add_c_mode, sem_add_c_body_mode, sem_add_ptr_int_c_mode,
      Cop.classify_add, tptr, tint, typeconv, remove_attributes, change_attributes,
      Cop.ptrofs_of_int, Vptrofs, Archi.ptr64, if_true, Val.addl,
      Ptrofs.of_int64_to_int64]
    simp only [Ptrofs.of_ints, ONE]
    change Ret (Vptr _ (Ptrofs.add _ (Ptrofs.mul (Ptrofs.repr _) (Ptrofs.repr 1)))) = _
    have MUL (x : ptrofs) : Ptrofs.mul x (Ptrofs.repr 1) = x := by
      apply word_ext
      simp only [Ptrofs.mul, Ptrofs.repr, wordMul, wordRepr]
      have RANGE := x.intrange
      simp only [wordModulus, Ptrofs.wordsize, Archi.ptr64, if_true] at RANGE ⊢
      omega
    rw [MUL]

theorem sem_add_ptr_zero mode ce p ty (PTR : is_ptr_val p = true) :
    sem_add_c_mode (eff := eff) mode ce p (tptr ty) (Vint Int.zero) tint = Ret p := by
  cases p <;> simp only [is_ptr_val, Archi.ptr64] at PTR <;> try contradiction
  · simp only [sem_add_c_mode, sem_add_c_body_mode, sem_add_ptr_int_c_mode,
      Cop.classify_add, tptr, tint, typeconv, remove_attributes, change_attributes,
      Archi.ptr64, Bool.not_true, Bool.false_eq_true, if_false,
      Cop.cast_int_long, Int.signed_zero]
    exact congrArg (fun x => Ret (Vlong x))
      ((congrArg (Int64.add _) (Int64.mul_zero _)).trans (Int64.add_zero _))
  · simp only [sem_add_c_mode, sem_add_c_body_mode, sem_add_ptr_int_c_mode,
      Cop.classify_add, tptr, tint, typeconv, remove_attributes, change_attributes,
      Cop.ptrofs_of_int, Ptrofs.of_ints, Int.signed_zero]
    have MUL (x : ptrofs) : Ptrofs.mul x (Ptrofs.repr 0) = Ptrofs.zero := by
      apply word_ext
      simp [Ptrofs.mul, Ptrofs.zero, Ptrofs.repr, wordMul, wordRepr]
    rw [MUL, Ptrofs.add_zero]

end
end ClightPlus.ClightPointerFacts
