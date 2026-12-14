module

public import ClightPlus.Verification.ClightPlusStmt

@[expose] public section
namespace ClightPlus.ClightStmtSim
open CRIS itreeS Iris BI Iris.Std Clight
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

/-- Ordinary specification translation and sandboxing, kept folded for clients. -/
def exec (sp : specmap.{0} «Σ») (msk : emask.{0} «Σ»)
    {R : Type} (t : itree (crisE.{0} «Σ») R) : itree (crisE.{0} «Σ») R :=
  SB.sandbox msk (SModTr.trans (Γ := Γ) (β := β) sp t)

theorem exec_unfold sp msk {R : Type} (t : itree (crisE «Σ») R) :
    exec (Γ := Γ) (β := β) (τ := τ) sp msk t = SB.sandbox msk (SModTr.trans (Γ := Γ) (β := β) sp t) := rfl

theorem exec_bind sp msk {A B : Type} (t : itree (crisE.{0} «Σ») A)
    (k : A → itree (crisE.{0} «Σ») B) :
    exec (Γ := Γ) (β := β) (τ := τ) sp msk (ITree.bind t k) =
      (x <- exec (Γ := Γ) (β := β) (τ := τ) sp msk t ;;
       exec (Γ := Γ) (β := β) (τ := τ) sp msk (k x)) := by
  simp only [exec, SRed.bind, SBRed.bind]

theorem exec_tau sp msk {R : Type} (t : itree (crisE.{0} «Σ») R) :
    exec (Γ := Γ) (β := β) (τ := τ) sp msk (Tau t) =
      Tau (exec (Γ := Γ) (β := β) (τ := τ) sp msk t) := by
  simp only [exec, SRed.tau, SBRed.tau]

theorem exec_ret sp msk {R : Type} (v : R) :
    exec (Γ := Γ) (β := β) (τ := τ) sp msk (Ret v) = Ret v := by
  simp only [exec, SRed.ret, SBRed.ret]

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

theorem wsim_skip_seq s_s s_t k_s k_t e_s e_t le_s le_t
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (s_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (s_t, k_t, e_t, le_t))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sskip, Kseq s_s k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Sskip, Kseq s_t k_t, e_t, le_t))) kt) := by
  simp only [ClightStmt.run_skip_seq, exec_tau, bind_tau]
  iintro CONT
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iexact CONT

theorem wsim_seq s1_s s1_t s2_s s2_t k_s k_t e_s e_t le_s le_t
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (s1_s, Kseq s2_s k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (s1_t, Kseq s2_t k_t, e_t, le_t))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Ssequence s1_s s2_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Ssequence s1_t s2_t, k_t, e_t, le_t))) kt) := by
  simp only [ClightStmt.run_seq, exec_tau, bind_tau]
  iintro CONT
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iexact CONT

theorem wsim_set (QQ : retr_type «Σ» val val) id_s id_t a_s a_t k_s k_t e_s e_t le_s le_t
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(sim Ep g val val QQ ps pt
      (exec_s (eval_expr_c_mode genv ce e_s le_s mode_s a_s)) (exec_t (eval_expr_c_mode genv ce e_t le_t mode_t a_t)) ∗
      (∀ v_s v_t, QQ v_s v_t -∗
        sim (∅, ∅) g R_s R_t RR true true
          (ITree.bind (exec_s (run_s (Sskip, k_s, e_s, alist_add id_s v_s le_s))) ks)
          (ITree.bind (exec_t (run_t (Sskip, k_t, e_t, alist_add id_t v_t le_t))) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sset id_s a_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Sset id_t a_t, k_t, e_t, le_t))) kt) := by
  simp only [ClightStmt.run_set, exec_bind, bind_bind]
  iintro ⟨EVAL, CONT⟩
  iapply wsim_bind (QQ := QQ)
  isplitl [EVAL]
  · iexact EVAL
  · iintro %v_s %v_t POST
    simp only [exec_tau, bind_tau]
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    iapply CONT $$ POST

theorem wsim_call (QQ : retr_type «Σ» val val) id_s id_t a_s a_t args_s args_t k_s k_t e_s e_t le_s le_t
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(sim Ep g val val QQ ps pt
      (exec_s (scall_c_mode genv ce publics mode_s e_s le_s a_s args_s)) (exec_t (scall_c_mode genv ce publics mode_t e_t le_t a_t args_t)) ∗
      (∀ v_s v_t, QQ v_s v_t -∗
        sim (∅, ∅) g R_s R_t RR true true
          (ITree.bind (exec_s (run_s (Sskip, k_s, e_s, set_opttemp_alist id_s v_s le_s))) ks)
          (ITree.bind (exec_t (run_t (Sskip, k_t, e_t, set_opttemp_alist id_t v_t le_t))) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Scall id_s a_s args_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Scall id_t a_t args_t, k_t, e_t, le_t))) kt) := by
  simp only [ClightStmt.run_call, exec_bind, bind_bind]
  iintro ⟨EVAL, CONT⟩
  iapply wsim_bind (QQ := QQ)
  isplitl [EVAL]
  · iexact EVAL
  · iintro %v_s %v_t POST
    simp only [exec_tau, bind_tau]
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    iapply CONT $$ POST

/-- A raw interpreter step may terminate immediately; its bind resets progress. -/
theorem wsim_step (QQ : retr_type «Σ» (runtime_env ⊕ ClightStmt.result)
    (runtime_env ⊕ ClightStmt.result)) rho_s rho_t
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(sim Ep g _ _ QQ ps pt
      (exec_s (handle_runtime_env_mode genv ce publics fn_s mode_s rho_s))
      (exec_t (handle_runtime_env_mode genv ce publics fn_t mode_t rho_t)) ∗
      (∀ out_s out_t, QQ out_s out_t -∗
        sim (∅, ∅) g R_s R_t RR false false
          (ITree.bind (exec_s (ClightStmt.resume genv ce publics fn_s mode_s out_s)) ks)
          (ITree.bind (exec_t (ClightStmt.resume genv ce publics fn_t mode_t out_t)) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s rho_s)) ks)
      (ITree.bind (exec_t (run_t rho_t)) kt) := by
  simp only [ClightStmt.run_unfold, exec_bind, bind_bind]
  iintro H
  iapply wsim_bind (QQ := QQ)
  iexact H

/-- Branch guards may have effects, and the source/target choices may differ. -/
theorem wsim_if (QQ : retr_type «Σ» Bool Bool)
    a_s a_t yes_s yes_t no_s no_t k_s k_t e_s e_t le_s le_t
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(sim Ep g Bool Bool QQ ps pt
      (exec_s (v <- eval_expr_c_mode genv ce e_s le_s mode_s a_s ;;
        bool_val_c_mode mode_s v (typeof a_s)))
      (exec_t (v <- eval_expr_c_mode genv ce e_t le_t mode_t a_t ;;
        bool_val_c_mode mode_t v (typeof a_t))) ∗
      (∀ bs bt, QQ bs bt -∗ sim (∅, ∅) g R_s R_t RR true true
        (ITree.bind (exec_s (run_s (if bs then yes_s else no_s, k_s, e_s, le_s))) ks)
        (ITree.bind (exec_t (run_t (if bt then yes_t else no_t, k_t, e_t, le_t))) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sifthenelse a_s yes_s no_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Sifthenelse a_t yes_t no_t, k_t, e_t, le_t))) kt) := by
  have expose sp msk fn mode a yes no k e le {R : Type}
      (kont : ClightStmt.result → itree (crisE «Σ») R) :
      ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk
        (ClightStmt.run genv ce publics fn mode (Sifthenelse a yes no, k, e, le))) kont =
      ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk
        (v <- eval_expr_c_mode genv ce e le mode a ;; bool_val_c_mode mode v (typeof a)))
        (fun b => Tau (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk
          (ClightStmt.run genv ce publics fn mode (if b then yes else no, k, e, le))) kont)) := by
    simp only [ClightStmt.run_if, exec_bind, bind_bind, exec_tau, bind_tau]
  rw [expose, expose]
  iintro ⟨GUARD, CONT⟩
  iapply wsim_bind (QQ := QQ)
  isplitl [GUARD]
  · iexact GUARD
  · iintro %bs %bt POST
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    iapply CONT $$ POST

theorem wsim_set_load (QQ : retr_type «Σ» val val)
    id_s id_t ptr_s ptr_t ptr_ty_s ptr_ty_t ty_s ty_t chunk_s chunk_t p_s p_t
    k_s k_t e_s e_t le_s le_t
    (TEMP_S : alist_find ptr_s le_s = some p_s) (TEMP_T : alist_find ptr_t le_t = some p_t)
    (PTR_S : is_ptr_val p_s = true) (PTR_T : is_ptr_val p_t = true)
    (ACCESS_S : Ctypes.access_mode ty_s = Ctypes.By_value chunk_s)
    (ACCESS_T : Ctypes.access_mode ty_t = Ctypes.By_value chunk_t)
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(sim Ep g val val QQ ps pt
      (exec_s (FailureMode.ccall mode_s MemName.load (chunk_s, p_s)))
      (exec_t (FailureMode.ccall mode_t MemName.load (chunk_t, p_t))) ∗
      (∀ vs vt, QQ vs vt -∗ sim (∅, ∅) g R_s R_t RR true true
        (ITree.bind (exec_s (run_s (Sskip, k_s, e_s, alist_add id_s vs le_s))) ks)
        (ITree.bind (exec_t (run_t (Sskip, k_t, e_t, alist_add id_t vt le_t))) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s
        (Sset id_s (Ederef (Etempvar ptr_s ptr_ty_s) ty_s), k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t
        (Sset id_t (Ederef (Etempvar ptr_t ptr_ty_t) ty_t), k_t, e_t, le_t))) kt) := by
  iintro H
  iapply wsim_set (QQ := QQ)
  rw [ClightStmt.eval_load_temp genv ce mode_s ptr_s ptr_ty_s ty_s chunk_s p_s e_s le_s
    TEMP_S PTR_S ACCESS_S,
    ClightStmt.eval_load_temp genv ce mode_t ptr_t ptr_ty_t ty_t chunk_t p_t e_t le_t
    TEMP_T PTR_T ACCESS_T]
  iexact H

end
end ClightPlus.ClightStmtSim
