module
public import ClightPlus.Verification.ClightPlusBlock
public import ClightPlus.Verification.ClightPlusLoop
@[expose] public section
namespace ClightPlus.ClightLoopBlock
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (sp_s sp_t : specmap.{0} «Σ») (msk_s msk_t : emask.{0} «Σ»)
variable (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
variable (fn_s fn_t : function) (mode_s mode_t : FailureMode.t) (e_s e_t : cp_env)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "run_s" => ClightStmt.run genv ce publics fn_s mode_s
local notation "run_t" => ClightStmt.run genv ce publics fn_t mode_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist
local notation "Triple" => ClightBlock.triple (Γ := Γ) (β := β) (τ := τ) fl_s fl_t Ist
  sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t mode_s mode_t e_s e_t

private theorem finish_control {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]
    genv ce publics fn mode e ct le v k :
    ClightStmtControl.finish (eff := eff) genv ce publics fn mode e (some ct, le, v) k =
      ClightStmt.run genv ce publics fn mode (ct_cmd ct, k, e, le) := rfl

def phase_post (allow_continue : Bool) (Next : ClightBlock.pre «Σ»)
    (Post : retr_type «Σ» ClightStmt.result ClightStmt.result) :
    retr_type «Σ» ClightStmt.result ClightStmt.result := fun xs xt =>
  match xs.1, xt.1 with
  | some ct_proceed, some ct_proceed => Next xs.2.1 xt.2.1
  | some ct_continue, some ct_continue => if allow_continue then Next xs.2.1 xt.2.1 else iprop(False)
  | some ct_break, some ct_break => Post (some ct_proceed, xs.2.1, Vundef) (some ct_proceed, xt.2.1, Vundef)
  | none, none => Post xs xt
  | _, _ => iprop(False)

theorem loop body_s body_t incr_s incr_t (Inv Inc : ClightBlock.pre «Σ»)
    (Post : retr_type «Σ» ClightStmt.result ClightStmt.result)
    (BODY : ∀ g, ClightBlock.triple (Γ := Γ) (β := β) (τ := τ) fl_s fl_t Ist g
      sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t mode_s mode_t e_s e_t
      Inv body_s body_t (phase_post true Inc Post))
    (INCR : ∀ g, ClightBlock.triple (Γ := Γ) (β := β) (τ := τ) fl_s fl_t Ist g
      sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t mode_s mode_t e_s e_t
      Inc incr_s incr_t (phase_post false Inv Post)) g ls lt :
    Inv ls lt ⊢ sim (∅, ∅) g _ _ Post false false
      (exec_s (run_s (Sloop body_s incr_s, Kdelim, e_s, ls)))
      (exec_t (run_t (Sloop body_t incr_t, Kdelim, e_t, lt))) := by
  refine wsim_coind fl_s fl_t Ist (∅, ∅) g (A := cp_tenv × cp_tenv)
    (P := fun ab => Inv ab.1 ab.2)
    (RsA := fun _ => ClightStmt.result) (RtA := fun _ => ClightStmt.result)
    (RRA := fun _ => Post) (psA := fun _ => false) (ptA := fun _ => false)
    (srcA := fun ab => exec_s (run_s (Sloop body_s incr_s, Kdelim, e_s, ab.1)))
    (tgtA := fun ab => exec_t (run_t (Sloop body_t incr_t, Kdelim, e_t, ab.2))) ?_ (ls, lt)
  intro g0 _ CIH ab
  rcases ab with ⟨ls, lt⟩
  dsimp only
  iintro INV
  simp only [ClightStmt.run_loop, exec_tau]
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  rw [← bind_ret_r (exec_s _), ← bind_ret_r (exec_t _)]
  iapply ClightBlock.apply_block (BLOCK := BODY g0)
  isplitl [INV]
  · iexact INV
  · iintro %xs %xt POST
    rcases xs with ⟨cs, ls, vs⟩
    rcases xt with ⟨ct, lt, vt⟩
    -- The same contradiction closes all mismatched control exits.
    cases cs with
    | none =>
      cases ct with
      | none =>
        iunfold phase_post in POST
        simp only [ClightStmtControl.finish, ClightStmtControl.handle_ct, exec_ret, bind_ret_l]
        iapply wsim_ret
        iexact POST
      | some ct => cases ct <;> (iunfold phase_post in POST; icases POST with ⟨⟩)
    | some cs =>
      cases ct with
      | none => cases cs <;> (iunfold phase_post in POST; icases POST with ⟨⟩)
      | some ct =>
        cases cs <;> cases ct <;> try (iunfold phase_post in POST; icases POST with ⟨⟩)
        all_goals iunfold phase_post in POST
        -- Both normal and continue exits execute the increment with the same contract.
        all_goals simp only [finish_control, ct_cmd]
        all_goals first
          | (rw [ClightStmt.run_break_loop1, ClightStmt.run_break_loop1]
             simp only [ exec_tau, bind_tau,
               ClightStmtControl.skip_delim, exec_ret, bind_ret_l]
             iapply wsim_tau_src
             iapply wsim_tau_tgt
             iapply wsim_ret
             iexact POST)
          | (simp only [ClightStmt.run_skip_loop1, ClightStmt.run_continue_loop1, exec_tau, bind_tau]
             iapply wsim_tau_src
             iapply wsim_tau_tgt
             iapply ClightBlock.apply_block (BLOCK := INCR g0)
             isplitl [POST]
             · ieval (change Inc ls lt ⊢ _) in POST
               iexact POST
             · iintro %xs %xt POST
               rcases xs with ⟨cs, ls, vs⟩
               rcases xt with ⟨ct, lt, vt⟩
               cases cs with
               | none =>
                 cases ct with
                 | none =>
                   iunfold phase_post in POST
                   simp only [ClightStmtControl.finish, ClightStmtControl.handle_ct, exec_ret, bind_ret_l]
                   iapply wsim_ret
                   iexact POST
                 | some ct => cases ct <;> (iunfold phase_post in POST; icases POST with ⟨⟩)
               | some cs =>
                 cases ct with
                 | none => cases cs <;> (iunfold phase_post in POST; icases POST with ⟨⟩)
                 | some ct =>
                   cases cs <;> cases ct <;> try (iunfold phase_post in POST; icases POST with ⟨⟩)
                   all_goals iunfold phase_post in POST
                   · simp only [finish_control, ct_cmd]
                     simp only [ClightStmt.run_skip_loop2, exec_tau, bind_ret_r]
                     iapply wsim_tau_src
                     iapply wsim_tau_tgt
                     iapply wsim_progress
                     iintro WINV
                     iapply CIH (ls, lt)
                     iframe
                   · simp only [finish_control, ct_cmd]
                     simp only [ClightStmt.run_break_loop2, exec_tau, bind_tau,
                       ClightStmtControl.skip_delim, exec_ret, bind_ret_l]
                     iapply wsim_tau_src
                     iapply wsim_tau_tgt
                     iapply wsim_ret
                     iexact POST)

end
end ClightPlus.ClightLoopBlock
