module

public import ClightPlus.Verification.ClightPlusVariadicStmtSim
public import ClightPlus.Verification.ClightPlusFunction
public import ClightPlus.Verification.ClightPlusPure

@[expose] public section

namespace ClightPlus.VariadicFunctionSim
open CRIS itreeS Clight Ctypes Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
variable (sp_s sp_t : specmap.{0} «Σ») (msk_s msk_t : emask.{0} «Σ»)
variable (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
variable (fn_s fn_t : function) (mode_s mode_t : FailureMode.t)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

/-- Expose the actual fixed-arity body after checked entry. The ordinary
    cleanup continuation remains attached, including all allocated locals. -/
theorem wsim_fixed_entry args_s args_t e_s e_t le_s le_t
    (FIXED_S : fn_s.fn_callconv.cc_vararg = none)
    (FIXED_T : fn_t.fn_callconv.cc_vararg = none)
    (ENTRY_S : Variadic.function_entry (eff := crisE «Σ») mode_s ce fn_s args_s = Ret (e_s, le_s))
    (ENTRY_T : Variadic.function_entry (eff := crisE «Σ») mode_t ce fn_t args_t = Ret (e_t, le_t))
    (RR : retr_type «Σ» val val) ps pt :
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec_s (VariadicStmt.run genv ce publics fn_s mode_s none
        (fn_s.fn_body, Kstop, e_s, le_s)))
        (fun out => exec_s (ClightFunction.finish ce mode_s e_s out)))
      (ITree.bind (exec_t (VariadicStmt.run genv ce publics fn_t mode_t none
        (fn_t.fn_body, Kstop, e_t, le_t)))
        (fun out => exec_t (ClightFunction.finish ce mode_t e_t out))) ⊢
    sim Ep g _ _ RR ps pt
      (exec_s (Variadic.interp_function genv ce publics fn_s mode_s args_s))
      (exec_t (Variadic.interp_function genv ce publics fn_t mode_t args_t)) := by
  simp only [Variadic.interp_function, ENTRY_S, ENTRY_T, bind_ret_l,
    FIXED_S, FIXED_T, VariadicStmt.interpreter_run, exec_bind, ClightFunction.finish]
  iintro BODY
  iexact BODY

/-- Integer literal returns use the existing typed cast certificate. No
    expression evaluator or return-cast proof is repeated by the client. -/
theorem wsim_return_int n_s n_t frame_s frame_t k_s k_t e_s e_t le_s le_t
    (RETURN_S : fn_s.fn_return = tint) (RETURN_T : fn_t.fn_return = tint)
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g _ _ RR ps pt (ks (none, le_s, Vint n_s)) (kt (none, le_t, Vint n_t)) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec_s (VariadicStmt.run genv ce publics fn_s mode_s frame_s
        (Sreturn (some (Econst_int n_s tint)), k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (VariadicStmt.run genv ce publics fn_t mode_t frame_t
        (Sreturn (some (Econst_int n_t tint)), k_t, e_t, le_t))) kt) := by
  iintro CONT
  iapply VariadicStmtSim.wsim_return_pure
    (vs := Vint n_s) (vt := Vint n_t) (out_s := Vint n_s) (out_t := Vint n_t)
    (EVAL_S := rfl) (EVAL_T := rfl)
    (CAST_S := by simpa only [typeof, RETURN_S] using
      (ClightPure.cast_int (eff := crisE «Σ») mode_s n_s))
    (CAST_T := by simpa only [typeof, RETURN_T] using
      (ClightPure.cast_int (eff := crisE «Σ») mode_t n_t))
  iexact CONT

end
end ClightPlus.VariadicFunctionSim
