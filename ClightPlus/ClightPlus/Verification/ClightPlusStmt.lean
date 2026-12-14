module

public import ClightPlus.Compiler.ClightPlusFungen

@[expose] public section

/-! Folded statement boundaries for the existing interpreter.
Port of `theories/verification/ClightPlusStmt.v` at sbase-all revision
`71de895efea750be36ea602aab064e4afb5fc269`. Every iterator Tau is retained.
-/
namespace ClightPlus.ClightStmt
open CRIS itreeS Clight Ctypes
open scoped itreeS.ITreeNotations
noncomputable section

abbrev result := Option ct_typ × cp_tenv × val
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]
variable (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String) (fn : function)

def run (mode : FailureMode.t) (rho : runtime_env) : itree eff result :=
  ITree.iter (handle_runtime_env_mode genv ce publics fn mode) rho

def resume (mode : FailureMode.t) : runtime_env ⊕ result → itree eff result
  | .inl rho => Tau (run genv ce publics fn mode rho)
  | .inr out => Ret out

theorem run_unfold (mode : FailureMode.t) (rho : runtime_env) :
    run (eff := eff) genv ce publics fn mode rho =
      ITree.bind (handle_runtime_env_mode genv ce publics fn mode rho)
        (resume genv ce publics fn mode) := by
  rw [run, unfold_iter]
  congr 1
  funext out
  cases out <;> rfl

variable (mode : FailureMode.t)

theorem run_seq s1 s2 k e le :
    run (eff := eff) genv ce publics fn mode (Ssequence s1 s2, k, e, le) =
      Tau (run genv ce publics fn mode (s1, Kseq s2 k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_skip_seq s k e le :
    run (eff := eff) genv ce publics fn mode (Sskip, Kseq s k, e, le) =
      Tau (run genv ce publics fn mode (s, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_loop body incr k e le :
    run (eff := eff) genv ce publics fn mode (Sloop body incr, k, e, le) =
      Tau (run genv ce publics fn mode (body, Kloop1 body incr k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_skip_loop1 body incr k e le :
    run (eff := eff) genv ce publics fn mode (Sskip, Kloop1 body incr k, e, le) =
      Tau (run genv ce publics fn mode (incr, Kloop2 body incr k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_skip_loop2 body incr k e le :
    run (eff := eff) genv ce publics fn mode (Sskip, Kloop2 body incr k, e, le) =
      Tau (run genv ce publics fn mode (Sloop body incr, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_break_seq s k e le :
    run (eff := eff) genv ce publics fn mode (Sbreak, Kseq s k, e, le) =
      Tau (run genv ce publics fn mode (Sbreak, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_break_loop1 body incr k e le :
    run (eff := eff) genv ce publics fn mode (Sbreak, Kloop1 body incr k, e, le) =
      Tau (run genv ce publics fn mode (Sskip, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_break_loop2 body incr k e le :
    run (eff := eff) genv ce publics fn mode (Sbreak, Kloop2 body incr k, e, le) =
      Tau (run genv ce publics fn mode (Sskip, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_continue_seq s k e le :
    run (eff := eff) genv ce publics fn mode (Scontinue, Kseq s k, e, le) =
      Tau (run genv ce publics fn mode (Scontinue, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_continue_loop1 body incr k e le :
    run (eff := eff) genv ce publics fn mode (Scontinue, Kloop1 body incr k, e, le) =
      Tau (run genv ce publics fn mode (incr, Kloop2 body incr k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_skip_switch k e le :
    run (eff := eff) genv ce publics fn mode (Sskip, Kswitch k, e, le) =
      Tau (run genv ce publics fn mode (Sskip, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_break_switch k e le :
    run (eff := eff) genv ce publics fn mode (Sbreak, Kswitch k, e, le) =
      Tau (run genv ce publics fn mode (Sskip, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_continue_switch k e le :
    run (eff := eff) genv ce publics fn mode (Scontinue, Kswitch k, e, le) =
      Tau (run genv ce publics fn mode (Scontinue, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_label lbl s k e le :
    run (eff := eff) genv ce publics fn mode (Slabel lbl s, k, e, le) =
      Tau (run genv ce publics fn mode (s, k, e, le)) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_skip_stop e le :
    run (eff := eff) genv ce publics fn mode (Sskip, Kstop, e, le) = Ret (none, le, Vundef) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_return_none k e le :
    run (eff := eff) genv ce publics fn mode (Sreturn none, k, e, le) = Ret (none, le, Vundef) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_ret_l, resume]

theorem run_set id a k e le :
    run (eff := eff) genv ce publics fn mode (Sset id a, k, e, le) =
      (v <- eval_expr_c_mode genv ce e le mode a ;;
      Tau (run genv ce publics fn mode (Sskip, k, e, alist_add id v le))) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_assign lhs rhs k e le :
    run (eff := eff) genv ce publics fn mode (Sassign lhs rhs, k, e, le) =
      (p <- eval_lvalue_c_mode genv ce e le mode lhs ;;
      v <- eval_expr_c_mode genv ce e le mode rhs ;;
      v' <- sem_cast_c_mode mode v (typeof rhs) (typeof lhs) ;;
      assign_loc_c_mode ce mode (typeof lhs) p v' ;;;
      Tau (run genv ce publics fn mode (Sskip, k, e, le))) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_if a s1 s2 k e le :
    run (eff := eff) genv ce publics fn mode (Sifthenelse a s1 s2, k, e, le) =
      (v <- eval_expr_c_mode genv ce e le mode a ;;
      b <- bool_val_c_mode mode v (typeof a) ;;
      Tau (run genv ce publics fn mode (if b then s1 else s2, k, e, le))) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_call id a args k e le :
    run (eff := eff) genv ce publics fn mode (Scall id a args, k, e, le) =
      (v <- scall_c_mode genv ce publics mode e le a args ;;
      Tau (run genv ce publics fn mode (Sskip, k, e, set_opttemp_alist id v le))) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_return a k e le :
    run (eff := eff) genv ce publics fn mode (Sreturn (some a), k, e, le) =
      (v <- eval_expr_c_mode genv ce e le mode a ;;
      v' <- sem_cast_c_mode mode v (typeof a) fn.fn_return ;;
      Ret (none, le, v')) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_switch a sl k e le :
    run (eff := eff) genv ce publics fn mode (Sswitch a sl, k, e, le) =
      (v <- eval_expr_c_mode genv ce e le mode a ;;
      n <- FailureMode.unwrap mode (Cop.sem_switch_arg v (typeof a)) ;;
      Tau (run genv ce publics fn mode
        (seq_of_labeled_statement (select_switch n sl), Kswitch k, e, le))) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_goto lbl k e le :
    run (eff := eff) genv ce publics fn mode (Sgoto lbl, k, e, le) =
      (sk <- FailureMode.unwrap mode (find_label lbl fn.fn_body Kstop) ;;
      Tau (run genv ce publics fn mode (sk.1, sk.2, e, le))) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_builtin id ef tys args k e le :
    run (eff := eff) genv ce publics fn mode (Sbuiltin id ef tys args, k, e, le) =
      (vs <- eval_exprlist_c_mode genv ce e le mode args tys ;;
      v <- _extcall_c_mode genv publics mode ef vs ;;
      Tau (run genv ce publics fn mode (Sskip, k, e, set_opttemp_alist id v le))) := by
  rw [run_unfold]
  simp only [handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

/-- Representation and access-mode facts do not imply memory validity. -/
theorem eval_load_temp (ptr_id : ident) ptr_ty ty chunk p e le
    (TEMP : alist_find ptr_id le = some p) (PTR : is_ptr_val p = true)
    (ACCESS : access_mode ty = By_value chunk) :
    eval_expr_c_mode (eff := eff) genv ce e le mode
      (Ederef (Etempvar ptr_id ptr_ty) ty) =
      FailureMode.ccall mode MemName.load (chunk, p) := by
  simp only [eval_expr_c_mode, TEMP, FailureMode.unwrap, bind_ret_l, PTR,
    ite_true, deref_loc_c_mode, ACCESS, bind_ret_r, typeof]

theorem run_set_load id (ptr_id : ident) ptr_ty ty chunk p k e le
    (TEMP : alist_find ptr_id le = some p) (PTR : is_ptr_val p = true)
    (ACCESS : access_mode ty = By_value chunk) :
    run (eff := eff) genv ce publics fn mode
      (Sset id (Ederef (Etempvar ptr_id ptr_ty) ty), k, e, le) =
      (v <- FailureMode.ccall mode MemName.load (chunk, p) ;;
       Tau (run genv ce publics fn mode (Sskip, k, e, alist_add id v le))) := by
  rw [run_set, eval_load_temp genv ce mode ptr_id ptr_ty ty chunk p e le TEMP PTR ACCESS]

end
end ClightPlus.ClightStmt
