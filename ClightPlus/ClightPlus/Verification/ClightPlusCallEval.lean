module
public import ClightPlus.Verification.ClightPlusStmt
@[expose] public section
namespace ClightPlus.ClightCallEval
open CRIS itreeS Clight Ctypes Cop Clightdefs
open scoped itreeS.ITreeNotations
noncomputable section
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

/-- Resolve the callee once, leaving argument effects and the dynamic type check intact. -/
theorem scall_known genv ce publics mode e le a args b name gd tys ty cc
    (CLASS : classify_fun (typeof a) = fun_case_f tys ty cc)
    (CALLEE : eval_expr_c_mode (eff := eff) genv ce e le mode a = Ret (Vptr b Ptrofs.zero))
    (LOOKUP : genv[Nat.pred (Pos.toNat b)]? = some (name, gd)) :
    scall_c_mode (eff := eff) genv ce publics mode e le a args =
      (vs <- eval_exprlist_c_mode genv ce e le mode args tys ;;
       scall_c_body_main_mode genv publics mode tys ty cc vs name gd) := by
  simp only [scall_c_mode, scall_c_body_mode, CLASS, CALLEE, bind_ret_l,
    LOOKUP, FailureMode.unwrap, Ptrofs.eq, wordEq, decide_true, if_true]

theorem eval_global_function genv ce le mode id idx tys ty cc
    (VALID : valid_ident id = true)
    (LOOKUP : (CEnv.load_genvenv genv).id2blk (string_of_ident id) = some idx) :
    eval_expr_c_mode (eff := eff) genv ce [] le mode (Evar id (Tfunction tys ty cc)) =
      Ret (Vptr (Pos.of_succ_nat idx) Ptrofs.zero) := by
  simp only [eval_expr_c_mode, VALID, Bool.not_true, Bool.false_eq_true, if_false,
    alist_find, LOOKUP, bind_ret_l, deref_loc_c_mode, typeof, access_mode]

theorem scall_global genv ce publics mode le id idx name gd tys ty cc args
    (VALID : valid_ident id = true)
    (ID : (CEnv.load_genvenv genv).id2blk (string_of_ident id) = some idx)
    (GD : genv[idx]? = some (name, gd)) :
    scall_c_mode (eff := eff) genv ce publics mode [] le
      (Evar id (Tfunction tys ty cc)) args =
      (vs <- eval_exprlist_c_mode genv ce [] le mode args tys ;;
       scall_c_body_main_mode genv publics mode tys ty cc vs name gd) := by
  apply scall_known
  · rfl
  · exact eval_global_function genv ce le mode id idx tys ty cc VALID ID
  · simpa only [SuccNat2Pos.pred_id] using GD
end
end ClightPlus.ClightCallEval
