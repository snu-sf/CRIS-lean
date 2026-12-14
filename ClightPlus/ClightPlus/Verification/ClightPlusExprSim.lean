module
public import ClightPlus.Verification.ClightPlusExternalCall
@[expose] public section
namespace ClightPlus.ClightExprSim
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
variable (sp_s sp_t : specmap.{0} «Σ») (msk_s msk_t : emask.{0} «Σ»)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

theorem args_cons genv ce e_s e_t ls lt mode_s mode_t
    a_s a_t args_s args_t ty_s ty_t tys_s tys_t vs vt cast_s cast_t (P : iProp «Σ»)
    (CAST_S : sem_cast_c_mode (eff := crisE «Σ») mode_s vs (typeof a_s) ty_s = Ret cast_s)
    (CAST_T : sem_cast_c_mode (eff := crisE «Σ») mode_t vt (typeof a_t) ty_t = Ret cast_t)
    (RR : retr_type «Σ» (List val) (List val)) ps pt :
    iprop(sim Ep g _ _ (fun v_s v_t => iprop(⌜v_s = vs ∧ v_t = vt⌝ ∗ P)) ps pt
      (exec_s (eval_expr_c_mode genv ce e_s ls mode_s a_s))
      (exec_t (eval_expr_c_mode genv ce e_t lt mode_t a_t)) ∗
      (P -∗ sim (∅, ∅) g _ _ (fun tail_s tail_t => RR (cast_s :: tail_s) (cast_t :: tail_t))
        false false (exec_s (eval_exprlist_c_mode genv ce e_s ls mode_s args_s tys_s))
        (exec_t (eval_exprlist_c_mode genv ce e_t lt mode_t args_t tys_t)))) ⊢
    sim Ep g _ _ RR ps pt
      (exec_s (eval_exprlist_c_mode genv ce e_s ls mode_s (a_s :: args_s) (Tcons ty_s tys_s)))
      (exec_t (eval_exprlist_c_mode genv ce e_t lt mode_t (a_t :: args_t) (Tcons ty_t tys_t))) := by
  simp only [ClightExternalCall.args_cons, exec_bind]
  iintro ⟨HEAD, TAIL⟩
  iapply wsim_bind (QQ := fun v_s v_t => iprop(⌜v_s = vs ∧ v_t = vt⌝ ∗ P))
  isplitl [HEAD]
  · iexact HEAD
  · iintro %v_s %v_t ⟨%EQ, RES⟩
    rcases EQ with ⟨rfl, rfl⟩
    iapply wsim_bind (QQ := fun tail_s tail_t => RR (cast_s :: tail_s) (cast_t :: tail_t))
    isplitl [RES TAIL]
    · iapply TAIL $$ RES
    · iintro %tail_s %tail_t POST
      simp only [CAST_S, CAST_T, exec_ret, bind_ret_l]
      iapply wsim_ret
      iexact POST

end
end ClightPlus.ClightExprSim
