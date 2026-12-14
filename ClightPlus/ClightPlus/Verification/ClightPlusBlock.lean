module

public import ClightPlus.Verification.ClightPlusStmtControl
public import ClightPlus.Verification.ClightPlusBlockCheck

@[expose] public section
namespace ClightPlus.ClightBlock
open CRIS itreeS Iris BI Iris.Std Clight ClightStmtSim ClightStmtControl
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]


abbrev pre («Σ» : GRA.{1}) := cp_tenv → cp_tenv → iProp «Σ»

def normal (J : pre «Σ») : retr_type «Σ» ClightStmt.result ClightStmt.result :=
  fun xs xt => iprop(⌜xs.1 = some ct_proceed ∧ xt.1 = some ct_proceed⌝ ∗ J xs.2.1 xt.2.1)

variable [stateGS «Σ»]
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

/-- A closed block contract does not mention its caller's continuation. -/
def triple (P : pre «Σ») (s_s s_t : statement)
    (Q : retr_type «Σ» ClightStmt.result ClightStmt.result) : Prop :=
  ∀ Ep ps pt ls lt, P ls lt ⊢ sim Ep g _ _ Q ps pt
    (exec_s (run_s (s_s, Kdelim, e_s, ls)))
    (exec_t (run_t (s_t, Kdelim, e_t, lt)))

local notation "Triple" => triple (Γ := Γ) (β := β) (τ := τ) fl_s fl_t Ist g
  sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t mode_s mode_t e_s e_t

theorem frame P s_s s_t Q F (BLOCK : Triple P s_s s_t Q) :
    Triple (fun ls lt => iprop(F ∗ P ls lt)) s_s s_t (fun xs xt => iprop(F ∗ Q xs xt)) := by
  unfold triple at BLOCK
  intro Ep ps pt ls lt
  iintro ⟨FRAME, PRE⟩
  iapply wsim_frame
  isplitl [FRAME]
  · iexact FRAME
  · iapply BLOCK
    iexact PRE

theorem apply_block P s_s s_t Q (BLOCK : Triple P s_s s_t Q)
    Ep {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt ls lt k_s k_t
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(P ls lt ∗ (∀ out_s out_t, Q out_s out_t -∗
      sim (∅, ∅) g R_s R_t RR false false
        (ITree.bind (exec_s (finish genv ce publics fn_s mode_s e_s out_s k_s)) ks)
        (ITree.bind (exec_t (finish genv ce publics fn_t mode_t e_t out_t k_t)) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (s_s, k_s, e_s, ls))) ks)
      (ITree.bind (exec_t (run_t (s_t, k_t, e_t, lt))) kt) := by
  unfold triple at BLOCK
  iintro ⟨PRE, JOIN⟩
  iapply wsim_block
  isplitl [PRE]
  · iapply BLOCK
    iexact PRE
  · iexact JOIN

theorem sequence P J Q s_s s_t tail_s tail_t
    (FIRST : Triple P s_s s_t (normal J)) (TAIL : Triple J tail_s tail_t Q) :
    Triple P (Ssequence s_s tail_s) (Ssequence s_t tail_t) Q := by
  unfold triple at FIRST TAIL
  unfold normal at FIRST
  intro Ep ps pt ls lt
  simp only [ClightStmt.run_seq, exec_tau]
  iintro PRE
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  rw [← bind_ret_r (exec_s _), ← bind_ret_r (exec_t _)]
  iapply wsim_join (J := J)
  isplitl [PRE]
  · iapply FIRST
    iexact PRE
  · iintro %ls' %lt' POST
    simp only [bind_ret_r]
    iapply TAIL
    iexact POST

end
end ClightPlus.ClightBlock
