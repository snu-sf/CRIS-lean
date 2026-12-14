module

public import ClightPlus.Verification.ClightPlusStmt

@[expose] public section
namespace ClightPlus.ClightFunction
open CRIS itreeS Clight
open scoped itreeS.ITreeNotations
noncomputable section

/-- Exactly the interpreter's identifier checks; this does not check argument types. -/
def identifiers_ok (f : function) : Prop :=
  (id_list_norepet_c (var_names f.fn_vars) &&
   id_list_norepet_c (var_names f.fn_params) &&
   id_list_disjoint_c (var_names f.fn_params) (var_names f.fn_temps)) = true

def binds (f : function) (args : List val) (le : cp_tenv) : Prop :=
  bind_parameter_temps f.fn_params args (create_undef_temps f.fn_temps) = some le

variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

theorem entry ce f mode args le (IDS : identifiers_ok f) (ARGS : binds f args le) :
    function_entry_c_mode (eff := eff) mode ce f args =
      (e <- alloc_variables_c_mode mode ce [] f.fn_vars ;; Ret (e, le)) := by
  simp only [function_entry_c_mode, identifiers_ok] at IDS ⊢
  rw [IDS, if_pos rfl]
  simp only [binds] at ARGS
  simp only [ARGS, FailureMode.unwrap, bind_ret_l]

theorem entry_no_locals ce f mode args le (IDS : identifiers_ok f)
    (ARGS : binds f args le) (LOCALS : f.fn_vars = []) :
    function_entry_c_mode (eff := eff) mode ce f args = Ret ([], le) := by
  rw [entry ce f mode args le IDS ARGS, LOCALS]
  simp only [alloc_variables_c_mode, bind_ret_l]

/-- Keep the actual local-allocation cleanup on every normal return. -/
def finish (ce : cp_cenv) (mode : FailureMode.t) (e : cp_env) (out : ClightStmt.result) : itree eff val :=
  interp_runtime_free_mode ce mode e out.1 out.2.2

theorem body genv ce publics f mode e le :
    interp_runtime_env_mode (eff := eff) genv ce publics f mode (f.fn_body, Kstop, e, le) =
      (out <- ClightStmt.run genv ce publics f mode (f.fn_body, Kstop, e, le) ;;
       finish ce mode e out) := rfl

theorem enter genv ce publics f mode args le (IDS : identifiers_ok f)
    (ARGS : binds f args le) :
    interp_function_mode (eff := eff) genv ce publics f
      (function_entry_c_mode mode) mode args =
      (e <- alloc_variables_c_mode mode ce [] f.fn_vars ;;
       out <- ClightStmt.run genv ce publics f mode (f.fn_body, Kstop, e, le) ;;
       finish ce mode e out) := by
  rw [interp_function_mode, entry ce f mode args le IDS ARGS]
  simp only [bind_bind, bind_ret_l, body]

theorem enter_no_locals genv ce publics f mode args le (IDS : identifiers_ok f)
    (ARGS : binds f args le) (LOCALS : f.fn_vars = []) :
    interp_function_mode (eff := eff) genv ce publics f
      (function_entry_c_mode mode) mode args =
      (out <- ClightStmt.run genv ce publics f mode (f.fn_body, Kstop, [], le) ;;
       finish ce mode [] out) := by
  rw [enter genv ce publics f mode args le IDS ARGS, LOCALS]
  simp only [alloc_variables_c_mode, bind_ret_l]

theorem finish_return ce mode e le v :
    finish (eff := eff) ce mode e (none, le, v) =
      (free_list_aux_mode mode (blocks_of_env ce (PTree.elements (PTree_Properties.of_list e))) ;;;
       Ret v) := rfl

theorem finish_return_no_locals ce mode le v :
    finish (eff := eff) ce mode [] (none, le, v) = Ret v := by
  change ITree.bind (Ret ()) (fun _ => Ret v) = Ret v
  exact bind_ret_l _ _

end
end ClightPlus.ClightFunction
