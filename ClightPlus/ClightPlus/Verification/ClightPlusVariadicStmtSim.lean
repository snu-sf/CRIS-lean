module

public import ClightPlus.Verification.ClightPlusVariadicStmt
public import ClightPlus.Verification.ClightPlusStmtSim

@[expose] public section

/-! Continuation-based statement rules for the actual variadic interpreter.

These rules keep source/target frames, contract translation, sandbox masks,
function maps, IST, progress flags and final continuations explicit. They use
only the existing statement equations and `wsim` rules. In particular, their
composition does not turn interaction-tree bisimilarity into equality.

The effectful assignment rule exposes an arbitrary spatial postcondition QQ:
memory ownership and IST can pass through the evaluation into the continuation.
The pure rules require certificates about the existing expression interpreter;
they do not define a second semantics for C expressions.
-/
namespace ClightPlus.VariadicStmtSim

open CRIS itreeS Iris BI Iris.Std Clight Ctypes ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section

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
variable (frame_s frame_t : Option VarargsRuntime.Frame)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "run_s" => VariadicStmt.run genv ce publics fn_s mode_s frame_s
local notation "run_t" => VariadicStmt.run genv ce publics fn_t mode_t frame_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

theorem wsim_seq s1_s s1_t s2_s s2_t k_s k_t e_s e_t le_s le_t
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (s1_s, Kseq s2_s k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (s1_t, Kseq s2_t k_t, e_t, le_t))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Ssequence s1_s s2_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Ssequence s1_t s2_t, k_t, e_t, le_t))) kt) := by
  simp only [VariadicStmt.run_seq, exec_tau, bind_tau]
  iintro CONT
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iexact CONT

theorem wsim_skip_seq s_s s_t k_s k_t e_s e_t le_s le_t
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (s_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (s_t, k_t, e_t, le_t))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sskip, Kseq s_s k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Sskip, Kseq s_t k_t, e_t, le_t))) kt) := by
  simp only [VariadicStmt.run_skip_seq, exec_tau, bind_tau]
  iintro CONT
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iexact CONT

/-- Effectful C temporary assignment. QQ can carry linear object ownership,
    caller frames and IST; none are made persistent or discarded. -/
theorem wsim_set (QQ : retr_type «Σ» val val)
    id_s id_t a_s a_t k_s k_t e_s e_t le_s le_t
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    iprop(sim Ep g val val QQ ps pt
      (exec_s (eval_expr_c_mode genv ce e_s le_s mode_s a_s))
      (exec_t (eval_expr_c_mode genv ce e_t le_t mode_t a_t)) ∗
      (∀ vs vt, QQ vs vt -∗ sim (∅, ∅) g R_s R_t RR true true
        (ITree.bind (exec_s (run_s (Sskip, k_s, e_s, alist_add id_s vs le_s))) ks)
        (ITree.bind (exec_t (run_t (Sskip, k_t, e_t, alist_add id_t vt le_t))) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sset id_s a_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Sset id_t a_t, k_t, e_t, le_t))) kt) := by
  simp only [VariadicStmt.run_set, exec_bind, bind_bind]
  iintro ⟨EVAL, CONT⟩
  iapply wsim_bind (QQ := QQ)
  isplitl [EVAL]
  · iexact EVAL
  · iintro %vs %vt POST
    simp only [exec_tau, bind_tau]
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    iapply CONT $$ POST

/-- A pure expression certificate avoids an artificial effectful bind boundary. -/
theorem wsim_set_pure id_s id_t a_s a_t k_s k_t e_s e_t le_s le_t vs vt
    (EVAL_S : eval_expr_c_mode (eff := crisE «Σ») genv ce e_s le_s mode_s a_s = Ret vs)
    (EVAL_T : eval_expr_c_mode (eff := crisE «Σ») genv ce e_t le_t mode_t a_t = Ret vt)
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (Sskip, k_s, e_s, alist_add id_s vs le_s))) ks)
      (ITree.bind (exec_t (run_t (Sskip, k_t, e_t, alist_add id_t vt le_t))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sset id_s a_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Sset id_t a_t, k_t, e_t, le_t))) kt) := by
  simp only [VariadicStmt.run_set, EVAL_S, EVAL_T, bind_ret_l, exec_tau, bind_tau]
  iintro CONT
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iexact CONT

/-- Effectful guards are evaluated once; their spatial result chooses the branch. -/
theorem wsim_if (QQ : retr_type «Σ» Bool Bool)
    a_s a_t yes_s yes_t no_s no_t k_s k_t e_s e_t le_s le_t
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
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
  have expose sp msk fn mode frame a yes no k e le {R : Type}
      (kont : VariadicStmt.result → itree (crisE «Σ») R) :
      ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk
        (VariadicStmt.run genv ce publics fn mode frame (Sifthenelse a yes no, k, e, le))) kont =
      ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk
        (v <- eval_expr_c_mode genv ce e le mode a ;; bool_val_c_mode mode v (typeof a)))
        (fun b => Tau (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk
          (VariadicStmt.run genv ce publics fn mode frame (if b then yes else no, k, e, le))) kont)) := by
    simp only [VariadicStmt.run_if, exec_bind, bind_bind, exec_tau, bind_tau]
  rw [expose, expose]
  iintro ⟨GUARD, CONT⟩
  iapply wsim_bind (QQ := QQ)
  isplitl [GUARD]
  · iexact GUARD
  · iintro %bs %bt POST
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    iapply CONT $$ POST

theorem wsim_if_pure a_s a_t yes_s yes_t no_s no_t k_s k_t e_s e_t le_s le_t vs vt bs bt
    (EVAL_S : eval_expr_c_mode (eff := crisE «Σ») genv ce e_s le_s mode_s a_s = Ret vs)
    (EVAL_T : eval_expr_c_mode (eff := crisE «Σ») genv ce e_t le_t mode_t a_t = Ret vt)
    (BOOL_S : bool_val_c_mode (eff := crisE «Σ») mode_s vs (typeof a_s) = Ret bs)
    (BOOL_T : bool_val_c_mode (eff := crisE «Σ») mode_t vt (typeof a_t) = Ret bt)
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (if bs then yes_s else no_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (if bt then yes_t else no_t, k_t, e_t, le_t))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sifthenelse a_s yes_s no_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Sifthenelse a_t yes_t no_t, k_t, e_t, le_t))) kt) := by
  simp only [VariadicStmt.run_if, EVAL_S, EVAL_T, bind_ret_l, BOOL_S, BOOL_T,
    exec_tau, bind_tau]
  iintro CONT
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iexact CONT

/-- A C return bypasses the statement continuation and reaches the supplied
    outer continuation, which is responsible for the genuine runtime cleanup. -/
theorem wsim_return_pure a_s a_t k_s k_t e_s e_t le_s le_t vs vt out_s out_t
    (EVAL_S : eval_expr_c_mode (eff := crisE «Σ») genv ce e_s le_s mode_s a_s = Ret vs)
    (EVAL_T : eval_expr_c_mode (eff := crisE «Σ») genv ce e_t le_t mode_t a_t = Ret vt)
    (CAST_S : sem_cast_c_mode (eff := crisE «Σ») mode_s vs (typeof a_s) fn_s.fn_return = Ret out_s)
    (CAST_T : sem_cast_c_mode (eff := crisE «Σ») mode_t vt (typeof a_t) fn_t.fn_return = Ret out_t)
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR ps pt (ks (none, le_s, out_s)) (kt (none, le_t, out_t)) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sreturn (some a_s), k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Sreturn (some a_t), k_t, e_t, le_t))) kt) := by
  simp only [VariadicStmt.run_return, EVAL_S, EVAL_T, bind_ret_l, CAST_S, CAST_T, exec_ret]
  iintro CONT
  iexact CONT

theorem wsim_return_none k_s k_t e_s e_t le_s le_t
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR ps pt (ks (none, le_s, Vundef)) (kt (none, le_t, Vundef)) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sreturn none, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Sreturn none, k_t, e_t, le_t))) kt) := by
  simp only [VariadicStmt.run_return_none, exec_ret, bind_ret_l]
  iintro CONT
  iexact CONT

end
end ClightPlus.VariadicStmtSim
