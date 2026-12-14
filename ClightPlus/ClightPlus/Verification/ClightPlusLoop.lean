module
public import ClightPlus.Verification.ClightPlusStmtSim
@[expose] public section
namespace ClightPlus.ClightLoop
open CRIS itreeS Clight Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [cris : crisG Γ «Σ» α β τ]


variable [stateGS «Σ»]
variable {A B X Y : Type}

def step_post (Inv : retr_type «Σ» A B) (Post : retr_type «Σ» X Y) :
    retr_type «Σ» (A ⊕ X) (B ⊕ Y)
  | .inl a, .inl b => Inv a b
  | .inr x, .inr y => Post x y
  | _, _ => iprop(False)

variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

theorem iter (body_s : A → itree (crisE «Σ») (A ⊕ X))
    (body_t : B → itree (crisE «Σ») (B ⊕ Y))
    (Inv : retr_type «Σ» A B) (Post : retr_type «Σ» X Y)
    (BODY : ∀ g a b, Inv a b ⊢ sim (∅, ∅) g _ _ (step_post Inv Post) false false
      (body_s a) (body_t b)) g a b :
    Inv a b ⊢ sim (∅, ∅) g _ _ Post false false
      (ITree.iter body_s a) (ITree.iter body_t b) := by
  refine wsim_coind fl_s fl_t Ist (∅, ∅) g (A := A × B) (P := fun ab => Inv ab.1 ab.2)
    (RsA := fun _ => X) (RtA := fun _ => Y) (RRA := fun _ => Post)
    (psA := fun _ => false) (ptA := fun _ => false)
    (srcA := fun ab => ITree.iter body_s ab.1)
    (tgtA := fun ab => ITree.iter body_t ab.2) ?_ (a, b)
  intro g0 _ CIH ab
  rcases ab with ⟨a, b⟩
  iintro INV
  dsimp only
  rw [unfold_iter, unfold_iter]
  iapply wsim_bind (QQ := step_post Inv Post)
  isplitl [INV]
  · iapply BODY $$ INV
  · iintro %xs %xt POST
    cases xs with
    | inl a =>
        cases xt with
        | inl b =>
            iunfold step_post in POST
            simp only [ITree.on_left]
            iapply wsim_tau_src
            iapply wsim_tau_tgt
            iapply wsim_progress
            iintro WINV
            iapply CIH (a, b)
            iframe
        | inr y => iunfold step_post in POST; icases POST with ⟨⟩
    | inr x =>
        cases xt with
        | inl b => iunfold step_post in POST; icases POST with ⟨⟩
        | inr y =>
            iunfold step_post in POST
            simp only [ITree.on_left]
            iapply wsim_ret
            iexact POST

/-- A machine invariant may cover headers, increments and every control exit. -/
theorem run_invariant sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t mode_s mode_t
    (Inv : retr_type «Σ» runtime_env runtime_env)
    (Post : retr_type «Σ» ClightStmt.result ClightStmt.result)
    (BODY : ∀ g rs rt, Inv rs rt ⊢ sim (∅, ∅) g _ _ (step_post Inv Post) false false
      (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
        (handle_runtime_env_mode genv ce publics fn_s mode_s rs))
      (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
        (handle_runtime_env_mode genv ce publics fn_t mode_t rt))) g rs rt :
    Inv rs rt ⊢ sim (∅, ∅) g _ _ Post false false
      (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
        (ClightStmt.run genv ce publics fn_s mode_s rs))
      (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
        (ClightStmt.run genv ce publics fn_t mode_t rt)) := by
  refine wsim_coind fl_s fl_t Ist (∅, ∅) g (A := runtime_env × runtime_env)
    (P := fun ab => Inv ab.1 ab.2)
    (RsA := fun _ => ClightStmt.result) (RtA := fun _ => ClightStmt.result)
    (RRA := fun _ => Post) (psA := fun _ => false) (ptA := fun _ => false)
    (srcA := fun ab => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
      (ClightStmt.run genv ce publics fn_s mode_s ab.1))
    (tgtA := fun ab => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
      (ClightStmt.run genv ce publics fn_t mode_t ab.2)) ?_ (rs, rt)
  intro g0 _ CIH ab
  rcases ab with ⟨rs, rt⟩
  iintro INV
  dsimp only
  simp only [ClightStmt.run_unfold, exec_bind]
  iapply wsim_bind (QQ := step_post Inv Post)
  isplitl [INV]
  · iapply BODY $$ INV
  · iintro %xs %xt POST
    cases xs with
    | inl a =>
        cases xt with
        | inl b =>
            iunfold step_post in POST
            simp only [ClightStmt.resume, exec_tau]
            iapply wsim_tau_src
            iapply wsim_tau_tgt
            iapply wsim_progress
            iintro WINV
            iapply CIH (a, b)
            iframe
        | inr y => iunfold step_post in POST; icases POST with ⟨⟩
    | inr x =>
        cases xt with
        | inl b => iunfold step_post in POST; icases POST with ⟨⟩
        | inr y =>
            iunfold step_post in POST
            simp only [ClightStmt.resume, exec_ret]
            iapply wsim_ret
            iexact POST

end
end ClightPlus.ClightLoop
