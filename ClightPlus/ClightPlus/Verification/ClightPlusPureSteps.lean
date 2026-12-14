module

public import ClightPlus.Verification.ClightPlusPure
public import ClightPlus.Verification.ClightPlusStmtSim

@[expose] public section
namespace ClightPlus.ClightPureSteps
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
section Evaluation
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

theorem temp genv ce e le mode id ty v (TEMP : alist_find id le = some v) :
    eval_expr_c_mode (eff := eff) genv ce e le mode (Etempvar id ty) = Ret v := by
  simp only [eval_expr_c_mode, TEMP, FailureMode.unwrap]

theorem global genv ce le mode id ty idx (VALID : valid_ident id = true)
    (GLOBAL : (CEnv.load_genvenv genv).id2blk (string_of_ident id) = some idx) :
    eval_expr_c_mode (eff := eff) genv ce [] le mode (Evar id ty) =
      deref_loc_c_mode mode ty (Vptr (Pos.of_succ_nat idx) Ptrofs.zero) := by
  simp only [eval_expr_c_mode, VALID, Bool.not_true, Bool.false_eq_true, if_false,
    alist_find, GLOBAL, bind_ret_l, bind_ret_r, typeof]

theorem cast_pointer mode v t1 t2 (CLASS : classify_cast t1 t2 = cast_case_pointer)
    (CAST : cast_to_ptr_mode (eff := eff) mode v = Ret v) :
    sem_cast_c_mode (eff := eff) mode v t1 t2 = Ret v := by
  simpa only [sem_cast_c_mode, CLASS, sem_cast_c_body_mode] using CAST

theorem not_int mode n :
    unary_op_c_mode (eff := eff) mode Onotbool (Vint n) tint =
      Ret (Val.of_bool (Int.eq n Int.zero)) := ClightPure.int_not _ _
end Evaluation
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

variable [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
variable {R_s R_t : Type} (RR : retr_type.{0,0,0} «Σ» R_s R_t) (ps pt : Bool)
variable (sp_s sp_t : specmap.{0} «Σ») (msk_s msk_t : emask.{0} «Σ»)
variable (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
variable (fn_s fn_t : function) (mode_s mode_t : FailureMode.t)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "run_s" => ClightStmt.run genv ce publics fn_s mode_s
local notation "run_t" => ClightStmt.run genv ce publics fn_t mode_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist


theorem set id_s id_t a_s a_t vs vt k_s k_t e_s e_t ls lt
    (EVAL_S : eval_expr_c_mode (eff := crisE «Σ») genv ce e_s ls mode_s a_s = Ret vs)
    (EVAL_T : eval_expr_c_mode (eff := crisE «Σ») genv ce e_t lt mode_t a_t = Ret vt)
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (Sskip, k_s, e_s, alist_add id_s vs ls))) ks)
      (ITree.bind (exec_t (run_t (Sskip, k_t, e_t, alist_add id_t vt lt))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sset id_s a_s, k_s, e_s, ls))) ks)
      (ITree.bind (exec_t (run_t (Sset id_t a_t, k_t, e_t, lt))) kt) := by
  simp only [ClightStmt.run_set, EVAL_S, EVAL_T, bind_ret_l,
    exec_tau, bind_tau, bind_ret_l]
  iintro CONT
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iexact CONT

theorem branch a_s a_t vs vt bs bt yes_s yes_t no_s no_t k_s k_t e_s e_t ls lt
    (EVAL_S : eval_expr_c_mode (eff := crisE «Σ») genv ce e_s ls mode_s a_s = Ret vs)
    (EVAL_T : eval_expr_c_mode (eff := crisE «Σ») genv ce e_t lt mode_t a_t = Ret vt)
    (BOOL_S : bool_val_c_mode (eff := crisE «Σ») mode_s vs (typeof a_s) = Ret bs)
    (BOOL_T : bool_val_c_mode (eff := crisE «Σ») mode_t vt (typeof a_t) = Ret bt)
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (if bs then yes_s else no_s, k_s, e_s, ls))) ks)
      (ITree.bind (exec_t (run_t (if bt then yes_t else no_t, k_t, e_t, lt))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sifthenelse a_s yes_s no_s, k_s, e_s, ls))) ks)
      (ITree.bind (exec_t (run_t (Sifthenelse a_t yes_t no_t, k_t, e_t, lt))) kt) := by
  simp only [ClightStmt.run_if, EVAL_S, EVAL_T, bind_ret_l,
    BOOL_S, BOOL_T, bind_ret_l, exec_tau, bind_tau, bind_ret_l]
  iintro CONT
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iexact CONT

theorem return_value a_s a_t vs vt ret_s ret_t k_s k_t e_s e_t ls lt
    (EVAL_S : eval_expr_c_mode (eff := crisE «Σ») genv ce e_s ls mode_s a_s = Ret vs)
    (EVAL_T : eval_expr_c_mode (eff := crisE «Σ») genv ce e_t lt mode_t a_t = Ret vt)
    (CAST_S : sem_cast_c_mode (eff := crisE «Σ») mode_s vs (typeof a_s) fn_s.fn_return = Ret ret_s)
    (CAST_T : sem_cast_c_mode (eff := crisE «Σ») mode_t vt (typeof a_t) fn_t.fn_return = Ret ret_t)
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR ps pt (ks (none, ls, ret_s)) (kt (none, lt, ret_t)) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sreturn (some a_s), k_s, e_s, ls))) ks)
      (ITree.bind (exec_t (run_t (Sreturn (some a_t), k_t, e_t, lt))) kt) := by
  simp only [ClightStmt.run_return, EVAL_S, EVAL_T, bind_ret_l,
    CAST_S, CAST_T, bind_ret_l, exec_ret, bind_ret_l]
  iintro H
  iexact H

end
end ClightPlus.ClightPureSteps
