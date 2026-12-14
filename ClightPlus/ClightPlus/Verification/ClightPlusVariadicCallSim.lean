module
public import ClightPlus.Verification.ClightPlusVariadicStmtSim
@[expose] public section
/-! CPS rules for Scall in the actual variadic statement interpreter. The
callee return relation is the remaining statement simulation, so callers need
no artificial equality postcondition. All effects, frames, masks and linear
resources remain in the existing semantics. -/
namespace ClightPlus.VariadicStmtSim
open CRIS itreeS Iris BI Iris.Std Clight Ctypes ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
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

/-- A real call statement with its caller continuation and outer cleanup. -/
theorem wsim_call_cps id_s id_t a_s a_t args_s args_t k_s k_t e_s e_t le_s le_t
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g val val (fun vs vt =>
      sim (∅, ∅) g R_s R_t RR true true
        (ITree.bind (exec_s (run_s (Sskip, k_s, e_s, set_opttemp_alist id_s vs le_s))) ks)
        (ITree.bind (exec_t (run_t (Sskip, k_t, e_t, set_opttemp_alist id_t vt le_t))) kt))
      ps pt
      (exec_s (Variadic.scall genv ce publics mode_s frame_s e_s le_s a_s args_s))
      (exec_t (Variadic.scall genv ce publics mode_t frame_t e_t le_t a_t args_t)) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Scall id_s a_s args_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (Scall id_t a_t args_t, k_t, e_t, le_t))) kt) := by
  simp only [VariadicStmt.run_call, exec_bind, bind_bind]
  iintro CALL
  iapply wsim_bind (QQ := fun vs vt =>
    sim (∅, ∅) g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (Sskip, k_s, e_s, set_opttemp_alist id_s vs le_s))) ks)
      (ITree.bind (exec_t (run_t (Sskip, k_t, e_t, set_opttemp_alist id_t vt le_t))) kt))
  isplitl [CALL]
  · iexact CALL
  · iintro %vs %vt CONT
    simp only [exec_tau, bind_tau]
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    iexact CONT

/-- The same rule for a statement proof whose cleanup is in its result relation. -/
theorem wsim_call_at id_s id_t a_s a_t args_s args_t k_s k_t e_s e_t le_s le_t
    (RR : retr_type «Σ» VariadicStmt.result VariadicStmt.result) :
    sim Ep g val val (fun vs vt =>
      sim (∅, ∅) g _ _ RR true true
        (exec_s (run_s (Sskip, k_s, e_s, set_opttemp_alist id_s vs le_s)))
        (exec_t (run_t (Sskip, k_t, e_t, set_opttemp_alist id_t vt le_t))))
      ps pt
      (exec_s (Variadic.scall genv ce publics mode_s frame_s e_s le_s a_s args_s))
      (exec_t (Variadic.scall genv ce publics mode_t frame_t e_t le_t a_t args_t)) ⊢
    sim Ep g _ _ RR ps pt
      (exec_s (run_s (Scall id_s a_s args_s, k_s, e_s, le_s)))
      (exec_t (run_t (Scall id_t a_t args_t, k_t, e_t, le_t))) := by
  simpa only [bind_ret_r] using
    (wsim_call_cps (Γ := Γ) (β := β) (τ := τ) fl_s fl_t Ist Ep g RR ps pt
      sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t mode_s mode_t frame_s frame_t
      id_s id_t a_s a_t args_s args_t k_s k_t e_s e_t le_s le_t Ret Ret)
end
end ClightPlus.VariadicStmtSim
