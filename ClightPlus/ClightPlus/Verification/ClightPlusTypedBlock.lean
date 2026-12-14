module
public import ClightPlus.Verification.ClightPlusBlock
@[expose] public section
namespace ClightPlus.ClightTypedBlock
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (g : isim_rel.{0,0,0} «Σ»)
variable (sp_s sp_t : specmap.{0} «Σ») (msk_s msk_t : emask.{0} «Σ»)
variable (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
variable (fn_s fn_t : function) (mode_s mode_t : FailureMode.t) (e_s e_t : cp_env)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "run_s" => ClightStmt.run genv ce publics fn_s mode_s
local notation "run_t" => ClightStmt.run genv ce publics fn_t mode_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist
local notation "Triple" => ClightBlock.triple (Γ := Γ) (β := β) (τ := τ) fl_s fl_t Ist g
  sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t mode_s mode_t e_s e_t

theorem set_with_pre (Valid : cp_tenv → cp_tenv → Prop)
    (P J : ClightBlock.pre «Σ») id_s id_t a_s a_t (value_s value_t : cp_tenv → val)
    (EVAL_S : ∀ ls lt, Valid ls lt → eval_expr_c_mode (eff := crisE «Σ»)
      genv ce e_s ls mode_s a_s = Ret (value_s ls))
    (EVAL_T : ∀ ls lt, Valid ls lt → eval_expr_c_mode (eff := crisE «Σ»)
      genv ce e_t lt mode_t a_t = Ret (value_t lt))
    (POST : ∀ ls lt, Valid ls lt → P ls lt ⊢
      J (alist_add id_s (value_s ls) ls) (alist_add id_t (value_t lt) lt)) :
    Triple (fun ls lt => iprop(⌜Valid ls lt⌝ ∗ P ls lt))
      (Sset id_s a_s) (Sset id_t a_t) (ClightBlock.normal J) := by
  intro Ep ps pt ls lt
  iintro ⟨%VALID, PRE⟩
  simp only [ClightStmt.run_set, EVAL_S ls lt VALID, EVAL_T ls lt VALID,
    bind_ret_l, exec_tau, ClightStmtControl.skip_delim, exec_ret]
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iapply wsim_ret
  iunfold ClightBlock.normal
  isplitl []
  · ipure_intro; exact ⟨rfl, rfl⟩
  · iapply POST ls lt VALID $$ PRE

theorem set_pure (P J : ClightBlock.pre «Σ») id_s id_t a_s a_t
    (value_s value_t : cp_tenv → val)
    (EVAL_S : ∀ le, eval_expr_c_mode (eff := crisE «Σ»)
      genv ce e_s le mode_s a_s = Ret (value_s le))
    (EVAL_T : ∀ le, eval_expr_c_mode (eff := crisE «Σ»)
      genv ce e_t le mode_t a_t = Ret (value_t le))
    (POST : ∀ ls lt, P ls lt ⊢
      J (alist_add id_s (value_s ls) ls) (alist_add id_t (value_t lt) lt)) :
    Triple P (Sset id_s a_s) (Sset id_t a_t) (ClightBlock.normal J) := by
  have SET : Triple (fun ls lt => iprop(⌜True⌝ ∗ P ls lt))
      (Sset id_s a_s) (Sset id_t a_t) (ClightBlock.normal J) := by
    apply set_with_pre (Valid := fun _ _ => True)
      (EVAL_S := fun ls _ _ => EVAL_S ls) (EVAL_T := fun _ lt _ => EVAL_T lt)
      (POST := fun ls lt _ => POST ls lt)
  unfold ClightBlock.triple at SET
  intro Ep ps pt ls lt
  iintro PRE
  iapply SET
  isplitl []
  · ipure_intro; trivial
  · iexact PRE

theorem checked (P J : ClightBlock.pre «Σ») s_s s_t n_s n_t
    (next_s next_t : cp_tenv → cp_tenv)
    (CHECK_S : ∀ le, ClightBlockCheck.check n_s (s_s, Kdelim, e_s, le) =
      some (Sskip, Kdelim, e_s, next_s le))
    (CHECK_T : ∀ le, ClightBlockCheck.check n_t (s_t, Kdelim, e_t, le) =
      some (Sskip, Kdelim, e_t, next_t le))
    (POST : ∀ ls lt, P ls lt ⊢ J (next_s ls) (next_t lt)) :
    Triple P s_s s_t (ClightBlock.normal J) := by
  intro Ep ps pt ls lt
  rw [ClightBlockCheck.sound genv ce publics fn_s mode_s _ _ _ (CHECK_S ls),
    ClightBlockCheck.sound genv ce publics fn_t mode_t _ _ _ (CHECK_T lt)]
  simp only [ClightStmtControl.skip_delim, ClightBlockCheck.exec_taus, exec_ret]
  iintro PRE
  have ZERO (t : itree (crisE «Σ») ClightStmt.result) : ClightBlockCheck.taus 0 t = t := rfl
  cases n_s <;> cases n_t
  all_goals try simp only [ZERO]
  · iapply wsim_ret
    iunfold ClightBlock.normal
    isplitl []
    · ipure_intro; exact ⟨rfl, rfl⟩
    · iapply POST $$ PRE
  · iapply ClightBlockCheck.taus_tgt
    iapply wsim_ret
    iunfold ClightBlock.normal
    isplitl []
    · ipure_intro; exact ⟨rfl, rfl⟩
    · iapply POST $$ PRE
  · iapply ClightBlockCheck.taus_src
    iapply wsim_ret
    iunfold ClightBlock.normal
    isplitl []
    · ipure_intro; exact ⟨rfl, rfl⟩
    · iapply POST $$ PRE
  · iapply ClightBlockCheck.taus_src
    iapply ClightBlockCheck.taus_tgt
    iapply wsim_ret
    iunfold ClightBlock.normal
    isplitl []
    · ipure_intro; exact ⟨rfl, rfl⟩
    · iapply POST $$ PRE

end
end ClightPlus.ClightTypedBlock
