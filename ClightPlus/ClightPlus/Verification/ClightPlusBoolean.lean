module
public import ClightPlus.Verification.ClightPlusPure
@[expose] public section
namespace ClightPlus.ClightBoolean
open CRIS itreeS Clight Ctypes Cop Clightdefs
open scoped itreeS.ITreeNotations
noncomputable section
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

theorem cast_bool mode b :
    sem_cast_c_mode (eff := eff) mode (Val.of_bool b) tint tbool =
      Ret (Val.of_bool b) := by
  cases b <;>
    simp [sem_cast_c_mode, sem_cast_c_body_mode, Val.of_bool, tint, tbool,
      classify_cast, Vtrue, Vfalse, Int.eq, Int.zero, Int.one,
      Int.repr, wordEq, wordRepr, wordModulus]

theorem temp_not_cast genv ce e le mode id n (TEMP : alist_find id le = some (Vint n)) :
    eval_expr_c_mode (eff := eff) genv ce e le mode
      (Ecast (Eunop Onotbool (Etempvar id tint) tint) tbool) =
      Ret (Val.of_bool (Int.eq n Int.zero)) := by
  simp only [eval_expr_c_mode, TEMP, FailureMode.unwrap, bind_ret_l, typeof,
    ClightPure.int_not, cast_bool]
end
end ClightPlus.ClightBoolean
