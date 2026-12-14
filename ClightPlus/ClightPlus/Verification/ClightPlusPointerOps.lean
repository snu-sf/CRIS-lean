module
public import ClightPlus.Verification.ClightPlusPointerFacts
public import ClightPlus.Verification.ClightPlusMemAccess
@[expose] public section
namespace ClightPlus.ClightPointerOps
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section

variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]
theorem temp_add_one genv ce e le mode id p ty
    (TEMP : alist_find id le = some p) (PTR : is_ptr_val p = true) :
    eval_expr_c_mode (eff := eff) genv ce e le mode
      (Ebinop Oadd (Etempvar id (tptr ty)) (Econst_int (Int.repr 1) tint) (tptr ty)) =
      Ret (Val.addl p (Vptrofs (Ptrofs.repr (sizeof ce ty)))) := by
  simp only [eval_expr_c_mode, TEMP, FailureMode.unwrap, bind_ret_l, typeof, binary_op_c_mode]
  exact ClightPointerFacts.sem_add_ptr_one _ _ _ _ PTR

theorem load_temp_zero genv ce e le mode id p ty chunk
    (TEMP : alist_find id le = some p) (PTR : is_ptr_val p = true)
    (ACCESS : access_mode ty = By_value chunk) :
    eval_expr_c_mode (eff := eff) genv ce e le mode
      (Ederef (Ebinop Oadd (Etempvar id (tptr ty)) (Econst_int Int.zero tint) (tptr ty)) ty) =
      FailureMode.ccall mode MemName.load (chunk, p) := by
  simp only [eval_expr_c_mode, TEMP, FailureMode.unwrap, bind_ret_l,
    typeof, binary_op_c_mode, ClightPointerFacts.sem_add_ptr_zero mode ce p ty PTR,
    PTR, ite_true, deref_loc_c_mode, ACCESS, bind_ret_r]

variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]
theorem open_offset p m tg ql ofs q bytes :
    (iprop(is_alive m tg ql p ∗ points_to (Val.addl p (Vptrofs ofs)) m bytes q) : iProp «Σ») ⊢
    iprop(ClightMemAccess.owns ⟨m, tg, ql, ofs⟩ (Val.addl p (Vptrofs ofs)) q bytes ∗
      (ClightMemAccess.owns ⟨m, tg, ql, ofs⟩ (Val.addl p (Vptrofs ofs)) q bytes -∗
        is_alive m tg ql p ∗ points_to (Val.addl p (Vptrofs ofs)) m bytes q)) := by
  iintro ⟨LIVE, POINTS⟩
  isplitl [LIVE POINTS]
  · iunfold ClightMemAccess.owns
    isplitl [LIVE]
    · iapply live_slide $$ LIVE
    · iexact POINTS
  · iintro OWN
    iunfold ClightMemAccess.owns in OWN
    icases OWN with ⟨LIVE, POINTS⟩
    isplitl [LIVE]
    · iapply live_slide_rev $$ LIVE
    · iexact POINTS

end
end ClightPlus.ClightPointerOps
