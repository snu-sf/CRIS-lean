module

public import ClightPlus.Verification.ClightPlusVariadicStmt
public import ClightPlus.Verification.ClightPlusPureSteps

@[expose] public section

/-! Pure return certificates for the existing variadic statement interpreter.

These equations stop at the statement iterator's result. They do not remove
cleanup, evaluate an effect, or change a continuation, failure mode, or frame.
-/
namespace ClightPlus.VariadicStmt
open CRIS itreeS Clight Ctypes
open scoped itreeS.ITreeNotations
noncomputable section
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

/-- Compose expression and return-cast certificates without unfolding either
computation. Returning adds no Tau and preserves the current temporaries. -/
theorem run_return_value genv ce publics (fn : function) mode frame a k e le v ret
    (EVAL : eval_expr_c_mode (eff := eff) genv ce e le mode a = Ret v)
    (CAST : sem_cast_c_mode (eff := eff) mode v (typeof a) fn.fn_return = Ret ret) :
    run (eff := eff) genv ce publics fn mode frame (Sreturn (some a), k, e, le) =
      Ret (none, le, ret) := by
  rw [run_return, EVAL, bind_ret_l, CAST, bind_ret_l]

/-- The temporary case uses the existing lookup-to-expression certificate.
Lookup automation remains in `clTemp` / `clTempClight`. -/
theorem run_return_temp genv ce publics (fn : function) mode frame id ty k e le v ret
    (TEMP : alist_find id le = some v)
    (CAST : sem_cast_c_mode (eff := eff) mode v ty fn.fn_return = Ret ret) :
    run (eff := eff) genv ce publics fn mode frame
      (Sreturn (some (Etempvar id ty)), k, e, le) = Ret (none, le, ret) := by
  exact run_return_value genv ce publics fn mode frame (Etempvar id ty) k e le v ret
    (ClightPureSteps.temp genv ce e le mode id ty v TEMP) CAST

end
end ClightPlus.VariadicStmt
