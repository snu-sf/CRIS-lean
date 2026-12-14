module

public import ClightPlus.Verification.ClightPlusVariadicStmtSim
public import ClightPlus.Verification.ClightPlusFunction
public import ClightPlus.Verification.ClightPlusCallEval

@[expose] public section
namespace ClightPlus.VariadicExampleSupport
open CRIS itreeS Clight Ctypes Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section

section Equations
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

/-- Checked ordinary entry, actual variadic statement interpreter and cleanup. -/
theorem enter_no_locals (genv : GEnv.t.{0}) (ce : cp_cenv)
    (publics : List String) (f : function) (mode : FailureMode.t)
    (args : List val) (le : cp_tenv)
    (FIXED : f.fn_callconv.cc_vararg = none)
    (IDS : ClightFunction.identifiers_ok f)
    (ARGS : ClightFunction.binds f args le) (LOCALS : f.fn_vars = []) :
    Variadic.interp_function (eff := eff) genv ce publics f mode args =
      (out <- VariadicStmt.run genv ce publics f mode none
        (f.fn_body, Kstop, [], le) ;;
       ClightFunction.finish ce mode [] out) := by
  rw [Variadic.interp_function,
    Variadic.function_entry_nonvariadic mode ce f args FIXED,
    ClightFunction.entry_no_locals ce f mode args le IDS ARGS LOCALS]
  simp only [bind_ret_l, FIXED, VariadicStmt.interpreter_run,
    ClightFunction.finish]

/-- Resolve the actual variadic global call; only argument-list evaluation
uses the nonvariadic convention. The actual definition is still checked. -/
theorem scall_global (genv : GEnv.t.{0}) (ce : cp_cenv)
    (publics : List String) (mode : FailureMode.t)
    (frame : Option VarargsRuntime.Frame) (le : cp_tenv)
    (id : ident) (idx : Nat) (name : String) (gd : Any.t.{0})
    (tys : typelist) (ty : Ctypes.type) (cc : calling_convention)
    (args : List expr)
    (VALID : valid_ident id = true)
    (ID : (CEnv.load_genvenv genv).id2blk (string_of_ident id) = some idx)
    (GD : genv[idx]? = some (name, gd)) (FIXED : cc.cc_vararg = none) :
    Variadic.scall (eff := eff) genv ce publics mode frame [] le
      (Evar id (Tfunction tys ty cc)) args =
      (vs <- eval_exprlist_c_mode genv ce [] le mode args tys ;;
       Variadic.call_body genv publics mode frame tys ty cc vs name gd) := by
  rw [Variadic.scall_known
    (CLASS := rfl)
    (CALLEE := ClightCallEval.eval_global_function
      genv ce le mode id idx tys ty cc VALID ID)
    (LOOKUP := by simpa only [SuccNat2Pos.pred_id] using GD)]
  rw [eval_call_args_c_mode_nonvariadic genv ce [] le mode args tys cc FIXED]
end Equations

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
variable {R_s R_t : Type} (RR : retr_type.{0,0,0} «Σ» R_s R_t) (ps pt : Bool)
variable (sp_s sp_t : specmap.{0} «Σ») (msk_s msk_t : emask.{0} «Σ»)
variable (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
variable (fn_s fn_t : function) (mode_s mode_t : FailureMode.t)
variable (frame_s frame_t : Option VarargsRuntime.Frame)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "run_s" => VariadicStmt.run genv ce publics fn_s mode_s frame_s
local notation "run_t" => VariadicStmt.run genv ce publics fn_t mode_t frame_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

/-- The existing wsim_bind rule splits the real call and caller continuation.
No callee body or simulation is introduced as an extra precondition. -/
theorem wsim_call (QQ : retr_type «Σ» val val)
    id_s id_t a_s a_t args_s args_t k_s k_t e_s e_t le_s le_t
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    iprop(sim Ep g val val QQ ps pt
      (exec_s (Variadic.scall genv ce publics mode_s frame_s e_s le_s a_s args_s))
      (exec_t (Variadic.scall genv ce publics mode_t frame_t e_t le_t a_t args_t)) ∗
      (∀ vs vt, QQ vs vt -∗ sim (∅, ∅) g R_s R_t RR true true
        (ITree.bind (exec_s (run_s (Sskip, k_s, e_s,
          set_opttemp_alist id_s vs le_s))) ks)
        (ITree.bind (exec_t (run_t (Sskip, k_t, e_t,
          set_opttemp_alist id_t vt le_t))) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Scall id_s a_s args_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Scall id_t a_t args_t, k_t, e_t, le_t))) kt) := by
  simp only [VariadicStmt.run_call, exec_bind, bind_bind]
  iintro ⟨CALL, CONT⟩
  iapply wsim_bind (QQ := QQ)
  isplitl [CALL]
  · iexact CALL
  · iintro %vs %vt POST
    simp only [exec_tau, bind_tau]
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    iapply CONT $$ POST

end
end ClightPlus.VariadicExampleSupport
