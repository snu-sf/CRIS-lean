module

public import ClightPlus.Compiler.ClightPlusVariadicFungen

@[expose] public section

/-! Statement equations for direct proofs about the variadic interpreter.

The iterator retains its frame across every statement and preserves each Tau
step. Ordinary expression and memory effects use the existing interpreter;
function calls and builtins use the variadic operations.
-/
namespace ClightPlus.VariadicStmt

open CRIS itreeS Clight Ctypes
open scoped itreeS.ITreeNotations

noncomputable section

abbrev result := Option ct_typ × cp_tenv × val

variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]
variable (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String) (fn : function)

def run (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame)
    (state : runtime_env) : itree eff result :=
  ITree.iter (Variadic.step genv ce publics fn mode frame) state

def resume (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame) :
    runtime_env ⊕ result → itree eff result
  | .inl state => Tau (run genv ce publics fn mode frame state)
  | .inr out => Ret out

theorem run_unfold (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame)
    (state : runtime_env) :
    run (eff := eff) genv ce publics fn mode frame state =
      ITree.bind (Variadic.step genv ce publics fn mode frame state)
        (resume genv ce publics fn mode frame) := by
  rw [run, unfold_iter]
  congr 1
  funext out
  cases out <;> rfl

/-- Reattach the interpreter's cleanup after proving the statement iterator. -/
theorem interpreter_run (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame)
    (state : runtime_env) :
    Variadic.run (eff := eff) genv ce publics fn mode frame state =
      (out <- run genv ce publics fn mode frame state ;;
       interp_runtime_free_mode ce mode state.2.2.1 out.1 out.2.2) := rfl

variable (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame)

theorem run_seq s1 s2 k e le :
    run (eff := eff) genv ce publics fn mode frame (Ssequence s1 s2, k, e, le) =
      Tau (run genv ce publics fn mode frame (s1, Kseq s2 k, e, le)) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_ret_l, resume]

theorem run_skip_seq s k e le :
    run (eff := eff) genv ce publics fn mode frame (Sskip, Kseq s k, e, le) =
      Tau (run genv ce publics fn mode frame (s, k, e, le)) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_ret_l, resume]

theorem run_skip_stop e le :
    run (eff := eff) genv ce publics fn mode frame (Sskip, Kstop, e, le) =
      Ret (none, le, Vundef) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_ret_l, resume]

theorem run_loop body incr k e le :
    run (eff := eff) genv ce publics fn mode frame (Sloop body incr, k, e, le) =
      Tau (run genv ce publics fn mode frame (body, Kloop1 body incr k, e, le)) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_ret_l, resume]

theorem run_skip_loop1 body incr k e le :
    run (eff := eff) genv ce publics fn mode frame (Sskip, Kloop1 body incr k, e, le) =
      Tau (run genv ce publics fn mode frame (incr, Kloop2 body incr k, e, le)) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_ret_l, resume]

theorem run_skip_loop2 body incr k e le :
    run (eff := eff) genv ce publics fn mode frame (Sskip, Kloop2 body incr k, e, le) =
      Tau (run genv ce publics fn mode frame (Sloop body incr, k, e, le)) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_ret_l, resume]

theorem run_set id a k e le :
    run (eff := eff) genv ce publics fn mode frame (Sset id a, k, e, le) =
      (v <- eval_expr_c_mode genv ce e le mode a ;;
       Tau (run genv ce publics fn mode frame (Sskip, k, e, alist_add id v le))) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_assign lhs rhs k e le :
    run (eff := eff) genv ce publics fn mode frame (Sassign lhs rhs, k, e, le) =
      (p <- eval_lvalue_c_mode genv ce e le mode lhs ;;
       v <- eval_expr_c_mode genv ce e le mode rhs ;;
       v' <- sem_cast_c_mode mode v (typeof rhs) (typeof lhs) ;;
       assign_loc_c_mode ce mode (typeof lhs) p v' ;;;
       Tau (run genv ce publics fn mode frame (Sskip, k, e, le))) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_if a s1 s2 k e le :
    run (eff := eff) genv ce publics fn mode frame (Sifthenelse a s1 s2, k, e, le) =
      (v <- eval_expr_c_mode genv ce e le mode a ;;
       b <- bool_val_c_mode mode v (typeof a) ;;
       Tau (run genv ce publics fn mode frame (if b then s1 else s2, k, e, le))) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_return a k e le :
    run (eff := eff) genv ce publics fn mode frame (Sreturn (some a), k, e, le) =
      (v <- eval_expr_c_mode genv ce e le mode a ;;
       v' <- sem_cast_c_mode mode v (typeof a) fn.fn_return ;;
       Ret (none, le, v')) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_bind, bind_ret_l, resume]

theorem run_return_none k e le :
    run (eff := eff) genv ce publics fn mode frame (Sreturn none, k, e, le) =
      Ret (none, le, Vundef) := by
  rw [run_unfold]
  simp only [Variadic.step, handle_runtime_env_mode, bind_ret_l, resume]

theorem run_call id a args k e le :
    run (eff := eff) genv ce publics fn mode frame (Scall id a args, k, e, le) =
      (v <- Variadic.scall genv ce publics mode frame e le a args ;;
       Tau (run genv ce publics fn mode frame
         (Sskip, k, e, set_opttemp_alist id v le))) := by
  rw [run_unfold]
  simp only [Variadic.step, bind_bind, bind_ret_l, resume]

theorem run_builtin id ef tys args k e le :
    run (eff := eff) genv ce publics fn mode frame (Sbuiltin id ef tys args, k, e, le) =
      (vs <- eval_exprlist_c_mode genv ce e le mode args tys ;;
       v <- Variadic.extcall genv publics mode frame ef vs ;;
       Tau (run genv ce publics fn mode frame
         (Sskip, k, e, set_opttemp_alist id v le))) := by
  rw [run_unfold]
  simp only [Variadic.step, bind_bind, bind_ret_l, resume]

end
end ClightPlus.VariadicStmt
