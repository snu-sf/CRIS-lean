module

public import ClightPlus.Verification.ClightPlusPure
public import ClightPlus.Verification.ClightPlusStmtSim

@[expose] public section
namespace ClightPlus.ClightBlockCheck
open CRIS itreeS Clight Ctypes Clightdefs Iris BI Iris.Std
open scoped itreeS.ITreeNotations
noncomputable section

/-- A partial checker, not an interpreter: effects and unsupported operations stop it. -/
def step (rho : runtime_env) : Option runtime_env :=
  let (s, k, e, le) := rho
  match s with
  | Ssequence a b => some (a, Kseq b k, e, le)
  | Sloop a b => some (a, Kloop1 a b k, e, le)
  | Slabel _ a => some (a, k, e, le)
  | Sset id a => (ClightPure.expr le a).map fun v => (Sskip, k, e, alist_add id v le)
  | Sifthenelse a yes no =>
      if typeof a = tint then
        match ClightPure.expr le a with
        | some (Vint n) => some (if !(Int.eq n Int.zero) then yes else no, k, e, le)
        | _ => none
      else none
  | Sskip =>
      match k with
      | Kseq a k' => some (a, k', e, le)
      | Kloop1 a b k' => some (b, Kloop2 a b k', e, le)
      | Kloop2 a b k' => some (Sloop a b, k', e, le)
      | Kswitch k' => some (Sskip, k', e, le)
      | _ => none
  | Sbreak =>
      match k with
      | Kseq _ k' => some (Sbreak, k', e, le)
      | Kloop1 _ _ k' | Kloop2 _ _ k' | Kswitch k' => some (Sskip, k', e, le)
      | _ => none
  | Scontinue =>
      match k with
      | Kseq _ k' | Kswitch k' => some (Scontinue, k', e, le)
      | Kloop1 a b k' => some (b, Kloop2 a b k', e, le)
      | _ => none
  | _ => none

def check : Nat → runtime_env → Option runtime_env
  | 0, rho => some rho
  | n + 1, rho => (step rho).bind (check n)

def taus {E : itreeS.iEvent.{u,v}} {R : Type w} : Nat → itree E R → itree E R
  | 0, t => t
  | n + 1, t => Tau (taus n t)

variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]
variable (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
variable (fn : function) (mode : FailureMode.t)

theorem step_sound rho rho' (CHECK : step rho = some rho') :
    handle_runtime_env_mode (eff := eff) genv ce publics fn mode rho =
      Ret (.inl rho') := by
  rcases rho with ⟨s, k, e, le⟩
  cases s with
  | Sskip => cases k <;> simp only [step] at CHECK <;> cases CHECK <;> rfl
  | Sbreak => cases k <;> simp only [step] at CHECK <;> cases CHECK <;> rfl
  | Scontinue => cases k <;> simp only [step] at CHECK <;> cases CHECK <;> rfl
  | Ssequence a b => cases CHECK; rfl
  | Sloop a b => cases CHECK; rfl
  | Slabel lbl a => cases CHECK; rfl
  | Sset id a =>
      cases E : ClightPure.expr le a with
      | none => simp [step, E] at CHECK
      | some v =>
          simp only [step, E, Option.map_some, Option.some.injEq] at CHECK
          subst rho'
          simp only [handle_runtime_env_mode, ClightPure.expr_sound genv ce e le mode a v E,
            bind_ret_l]
  | Sifthenelse a yes no =>
      simp only [step] at CHECK
      split at CHECK
      next TY =>
        cases E : ClightPure.expr le a with
        | none => simp [E] at CHECK
        | some v =>
            cases v <;> simp only [E] at CHECK <;> try contradiction
            next n =>
              cases CHECK
              simp only [handle_runtime_env_mode,
                ClightPure.expr_sound genv ce e le mode a _ E, bind_ret_l, TY,
                ClightPure.bool_int]
      next => simp at CHECK
  | _ => simp [step] at CHECK

theorem sound n rho rho' (CHECK : check n rho = some rho') :
    ClightStmt.run (eff := eff) genv ce publics fn mode rho =
      taus n (ClightStmt.run genv ce publics fn mode rho') := by
  induction n generalizing rho with
  | zero => cases CHECK; rfl
  | succ n ih =>
      cases STEP : step rho with
      | none => simp [check, STEP] at CHECK
      | some next =>
          simp only [check, STEP, Option.bind_some] at CHECK
          rw [ClightStmt.run_unfold, step_sound genv ce publics fn mode rho next STEP,
            bind_ret_l]
          change Tau (ClightStmt.run genv ce publics fn mode next) = _
          rw [ih next CHECK]
          rfl

section Simulation
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
open ClightStmtSim

omit [stateGS «Σ»] in
theorem exec_taus sp msk {R : Type} n (t : itree (crisE «Σ») R) :
    exec (Γ := Γ) (β := β) (τ := τ) sp msk (taus n t) =
      taus n (exec (Γ := Γ) (β := β) (τ := τ) sp msk t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [taus, exec_tau, ih]

theorem bind_taus {E : itreeS.iEvent.{u,v}} {R : Type w} {T : Type z}
    n (t : itree E R) (k : R → itree E T) :
    ITree.bind (taus n t) k = taus n (ITree.bind t k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [taus, bind_tau, ih]

variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
variable {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t)
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR

theorem taus_src n ps pt (is : itree (crisE «Σ») R_s) (it : itree (crisE «Σ») R_t) :
    sim true pt is it ⊢ sim ps pt (taus (n + 1) is) it := by
  induction n generalizing ps with
  | zero =>
      simp only [taus]
      iintro SIM
      iapply wsim_tau_src
      iexact SIM
  | succ n ih =>
      rw [taus]
      iintro SIM
      iapply wsim_tau_src
      iapply ih
      iexact SIM

theorem taus_tgt n ps pt (is : itree (crisE «Σ») R_s) (it : itree (crisE «Σ») R_t) :
    sim ps true is it ⊢ sim ps pt is (taus (n + 1) it) := by
  induction n generalizing pt with
  | zero =>
      simp only [taus]
      iintro SIM
      iapply wsim_tau_tgt
      iexact SIM
  | succ n ih =>
      rw [taus]
      iintro SIM
      iapply wsim_tau_tgt
      iapply ih
      iexact SIM

theorem wsim_checked sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t
    mode_s mode_t n_s n_t rho_s rho_t next_s next_t
    (CHECK_S : check (n_s + 1) rho_s = some next_s)
    (CHECK_T : check (n_t + 1) rho_t = some next_t) ps pt
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    sim true true
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
        (ClightStmt.run genv ce publics fn_s mode_s next_s)) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
        (ClightStmt.run genv ce publics fn_t mode_t next_t)) kt) ⊢
    sim ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
        (ClightStmt.run genv ce publics fn_s mode_s rho_s)) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
        (ClightStmt.run genv ce publics fn_t mode_t rho_t)) kt) := by
  rw [sound genv ce publics fn_s mode_s _ _ _ CHECK_S,
    sound genv ce publics fn_t mode_t _ _ _ CHECK_T]
  simp only [exec_taus, bind_taus]
  iintro SIM
  iapply taus_src
  iapply taus_tgt
  iexact SIM

end Simulation
end
end ClightPlus.ClightBlockCheck
