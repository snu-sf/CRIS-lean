module

public import ClightPlus.ProofMode.ClightDecompose
public import ClightPlus.Verification.ClightPlusStmtSim

@[expose] public section
/-! Mode-generic continuation decomposition. The bisimulation proof follows the
existing Lean decomposition proof, with U/N failure handled uniformly. -/
namespace ClightPlus.ClightStmtControl
open CRIS itreeS Clight Ctypes Iris BI Iris.Std
open ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
set_option linter.unusedVariables false
variable {eff : CRIS.iEvent.{0}}
variable [HasCall : callE.{0} -< eff] [HasEvent : coreE.{0} -< eff]

omit HasCall in
private theorem fail_bind {A B : Type} (mode : FailureMode.t) (k : A → itree eff B) :
    ITree.bind (FailureMode.fail mode) k = FailureMode.fail mode := by
  cases mode <;> simp [FailureMode.fail, triggerUB, triggerNB, unwrapU, unwrapN,
    impossibleU_bind, impossibleN_bind]

theorem no_call_normal (mode : FailureMode.t) (sk : GEnv.t.{0}) (ce : cp_cenv)
    (pb : List String) (fn : Clight.function) (ge : cp_env) (le : cp_tenv)
    (s : Clight.statement) (k : Clight.cont)
    (FIND : kcont_has_call k = false) :
    eqit ct_eq_none
      (ITree.iter (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
        (s, k, ge, le))
      (ITree.iter (handle_runtime_env_mode sk ce pb fn mode) (s, k, ge, le)) := by
  unfold eqit
  apply Paco.gpaco2_init (eqit_ ct_eq_none) id (eqit__mono ct_eq_none)
    (id_wcompat ct_eq_none)
  let lrel :
      itree eff (Option ct_typ × cp_tenv × val) →
        itree eff (Option ct_typ × cp_tenv × val) → Prop :=
    fun t1 t2 => ∃ fn ge le s k,
      kcont_has_call k = false ∧
      t1 = ITree.iter (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
        (s, k, ge, le) ∧
      t2 = ITree.iter (handle_runtime_env_mode sk ce pb fn mode) (s, k, ge, le)
  have Hcofix : lrel <2= Paco.gpaco2 (eqit_ ct_eq_none) id Paco.Bot2 Paco.Bot2 := by
    apply Paco.gpaco2_cofix (eqit_ ct_eq_none) id (eqit__mono ct_eq_none)
      Paco.Bot2 Paco.Bot2 lrel
    intro rr _ CIH t1 t2 Hrel
    have bind_same {U : Type} (tr : itree eff U)
        (k1 k2 : U → itree eff (Option ct_typ × cp_tenv × val))
        (Hk : ∀ u, Paco.gpaco2 (eqit_ ct_eq_none) id Paco.Bot2 rr (k1 u) (k2 u)) :
        Paco.gpaco2 (eqit_ ct_eq_none) id Paco.Bot2 rr
          (x <- tr ;; k1 x) (x <- tr ;; k2 x) := by
      apply Paco.gpaco2_uclo (eqit_ ct_eq_none) (eqit_bind_clo (E := eff)) id
        (eqit__mono ct_eq_none) Paco.Bot2 rr (eqit_clo_bind ct_eq_none)
      exact eqit_bind_clo.pbc_intro_h Eq tr tr k1 k2 (eq_is_bisim rfl)
        (by intro u1 u2 h; subst u2; exact Hk u1)
    have iter_step (fn : Clight.function) (ge : cp_env) (le : cp_tenv)
        (s : Clight.statement) (k : Clight.cont)
        (FIND : kcont_has_call k = false) :
        Paco.gpaco2 (eqit_ ct_eq_none) id Paco.Bot2 rr
          (Tau (ITree.iter (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
            (s, k, ge, le)))
          (Tau (ITree.iter (handle_runtime_env_mode sk ce pb fn mode) (s, k, ge, le))) := by
      apply Paco.gpaco2_step (eqit_ ct_eq_none) id (eqit__mono ct_eq_none)
        Paco.Bot2 rr
      unfold eqit_
      simp [Tau, observe_go]
      constructor
      apply Paco.gpaco2_base (eqit_ ct_eq_none) id rr rr
      exact CIH _ _ ⟨fn, ge, le, s, k, FIND, rfl, rfl⟩
    have ret_step (le : cp_tenv) (ret : val) :
        Paco.gpaco2 (eqit_ ct_eq_none) id Paco.Bot2 rr
          (Ret (none, le, ret)) (Ret (none, le, ret)) := by
      apply Paco.gpaco2_step (eqit_ ct_eq_none) id (eqit__mono ct_eq_none)
        Paco.Bot2 rr
      unfold eqit_
      simp [Ret, observe_go]
      exact eqitF.EqRet _ _ ⟨rfl, rfl, rfl, rfl⟩
    have ub_step :
        Paco.gpaco2 (eqit_ ct_eq_none) id Paco.Bot2 rr
          (FailureMode.fail (E := eff) mode (A := Option ct_typ × cp_tenv × val))
          (FailureMode.fail (E := eff) mode (A := Option ct_typ × cp_tenv × val)) := by
      apply Paco.gpaco2_step (eqit_ ct_eq_none) id (eqit__mono ct_eq_none)
        Paco.Bot2 rr
      cases mode <;>
        (unfold eqit_ FailureMode.fail triggerUB triggerNB unwrapU unwrapN impossibleU
           impossibleN itreeS.trigger ITree.trigger
         rw [bind_vis]
         simp only [bind_ret_l]
         apply eqitF.EqVis
         intro h
         exact False.elim h.down.down)
    rcases Hrel with ⟨fn, ge, le, s, k, FIND, rfl, rfl⟩
    rw [unfold_iter]
    cases s
    case Sskip =>
      cases k with
      | Kstop =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact ret_step le Vundef
      | Kseq s k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le s k FIND
      | Kloop1 s1 s2 k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le s2 (Kloop2 s1 s2 k) FIND
      | Kloop2 s1 s2 k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le (Sloop s1 s2) k FIND
      | Kswitch k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sskip k FIND
      | Kcall dst f ge' le' k =>
          simp [kcont_has_call] at FIND
    case Sassign lhs rhs =>
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro vp
      rw [bind_bind]
      apply bind_same
      intro v
      rw [bind_bind]
      apply bind_same
      intro v'
      rw [bind_bind]
      apply bind_same
      intro _
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge le Sskip k FIND
    case Sset id rhs =>
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge (alist_add id v le) Sskip k FIND
    case Scall dst fexpr args =>
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge (set_opttemp_alist dst v le) Sskip k FIND
    case Sbuiltin dst ef tyargs args =>
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro vargs
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge (set_opttemp_alist dst v le) Sskip k FIND
    case Ssequence s1 s2 =>
      simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge le s1 (Kseq s2 k) FIND
    case Sifthenelse e s1 s2 =>
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      rw [bind_bind]
      apply bind_same
      intro b
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge le (if b then s1 else s2) k FIND
    case Sloop s1 s2 =>
      simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge le s1 (Kloop1 s1 s2 k) FIND
    case Sbreak =>
      cases k with
      | Kstop =>
          simp only [handle_runtime_env_mode, fail_bind]
          repeat rw [fail_bind]
          exact ub_step
      | Kseq s k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sbreak k FIND
      | Kloop1 s1 s2 k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sskip k FIND
      | Kloop2 s1 s2 k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sskip k FIND
      | Kswitch k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sskip k FIND
      | Kcall dst f ge' le' k =>
          simp [kcont_has_call] at FIND
    case Scontinue =>
      cases k with
      | Kstop =>
          simp only [handle_runtime_env_mode, fail_bind]
          repeat rw [fail_bind]
          exact ub_step
      | Kseq s k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Scontinue k FIND
      | Kloop1 s1 s2 k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le s2 (Kloop2 s1 s2 k) FIND
      | Kloop2 s1 s2 k =>
          simp only [handle_runtime_env_mode, fail_bind]
          repeat rw [fail_bind]
          exact ub_step
      | Kswitch k =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Scontinue k FIND
      | Kcall dst f ge' le' k =>
          simp [kcont_has_call] at FIND
    case Sswitch e sl =>
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      rw [bind_bind]
      apply bind_same
      intro n
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge le
        (Clight.seq_of_labeled_statement (Clight.select_switch n sl))
        (Kswitch k) FIND
    case Slabel lbl s =>
      simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge le s k FIND
    case Sgoto lbl =>
      cases hfind : Clight.find_label lbl fn.fn_body Kstop with
      | none =>
          simp only [handle_runtime_env_mode]
          rw [hfind]
          simp only [FailureMode.unwrap, fail_bind]
          repeat rw [fail_bind]
          exact ub_step
      | some sk' =>
          rcases sk' with ⟨s', k'⟩
          simp only [handle_runtime_env_mode]
          rw [hfind]
          simp [FailureMode.unwrap, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          apply iter_step fn ge le s' k'
          exact (clight_find_label_no_call lbl).1 fn.fn_body Kstop s' k'
            rfl hfind
    case Sreturn e =>
      cases e with
      | none =>
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact ret_step le Vundef
      | some a =>
          simp only [handle_runtime_env_mode, bind_bind]
          rw [bind_bind]
          apply bind_same
          intro v
          rw [bind_bind]
          apply bind_same
          intro v'
          simp [bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact ret_step le v'
  exact Hcofix _ _ ⟨fn, ge, le, s, k, FIND, rfl, rfl⟩

theorem find_label_normal (mode : FailureMode.t) (l : Clight.label) (sk : GEnv.t.{0})
    (ce : cp_cenv) (pb : List String) (fn : Clight.function)
    (ge : cp_env) (le : cp_tenv) (s : Clight.statement) (k : Clight.cont)
    (FIND : Clight.find_label l fn.fn_body Kstop = some (s, k)) :
    eqit ct_eq_none
      (ITree.iter (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
        (s, k, ge, le))
      (ITree.iter (handle_runtime_env_mode sk ce pb fn mode) (s, k, ge, le)) := by
  apply no_call_normal mode sk ce pb fn ge le s k
  exact (clight_find_label_no_call l).1 fn.fn_body Kstop s k rfl FIND

def handle_ct (mode : FailureMode.t) (sk : GEnv.t.{0}) (ce : cp_cenv) (pb : List String)
    (fn : Clight.function) (ge : cp_env) (ct : Option ct_typ)
    (le : cp_tenv) (ret : val) (k : Clight.cont) :
    itree eff (Option ct_typ × cp_tenv × val) :=
  match ct with
  | none => Ret (none, le, ret)
  | some ct' =>
      ITree.iter (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
        (ct_cmd ct', k, ge, le)

theorem decompose_gen_iter (mode : FailureMode.t) (sk : GEnv.t.{0}) (ce : cp_cenv)
    (pb : List String) (fn : Clight.function) (ge : cp_env)
    (s : Clight.statement) (k0 k1 k : Clight.cont) (le : cp_tenv)
    (APP : kseq_app k0 k1 k) :
    ITree.iter (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
        (s, k, ge, le) =
      (result <- ITree.iter (handle_runtime_env_mode sk ce pb fn mode)
          (s, k0, ge, le) ;;
        let (ct, le', ret) := result
        handle_ct mode sk ce pb fn ge ct le' ret k1) := by
  symm
  apply bisim_is_eq
  unfold eqit
  apply Paco.gpaco2_init (eqit_ Eq) id (eqit__mono Eq) (id_wcompat Eq)
  let lrel :
      itree eff (Option ct_typ × cp_tenv × val) →
        itree eff (Option ct_typ × cp_tenv × val) → Prop :=
    fun t1 t2 => ∃ fn ge le s k0 k1 k,
      kseq_app k0 k1 k ∧
      t1 = (result <- ITree.iter (handle_runtime_env_mode sk ce pb fn mode)
          (s, k0, ge, le) ;;
        let (ct, le', ret) := result
        handle_ct mode sk ce pb fn ge ct le' ret k1) ∧
      t2 = ITree.iter (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
        (s, k, ge, le)
  have Hcofix : lrel <2= Paco.gpaco2 (eqit_ Eq) id Paco.Bot2 Paco.Bot2 := by
    apply Paco.gpaco2_cofix (eqit_ Eq) id (eqit__mono Eq)
      Paco.Bot2 Paco.Bot2 lrel
    intro rr _ CIH t1 t2 Hrel
    have bind_same {U : Type} (tr : itree eff U)
        (k1 k2 : U → itree eff (Option ct_typ × cp_tenv × val))
        (Hk : ∀ u, Paco.gpaco2 (eqit_ Eq) id Paco.Bot2 rr (k1 u) (k2 u)) :
        Paco.gpaco2 (eqit_ Eq) id Paco.Bot2 rr
          (x <- tr ;; k1 x) (x <- tr ;; k2 x) := by
      apply Paco.gpaco2_uclo (eqit_ Eq) (eqit_bind_clo (E := eff)) id
        (eqit__mono Eq) Paco.Bot2 rr (eqit_clo_bind Eq)
      exact eqit_bind_clo.pbc_intro_h Eq tr tr k1 k2 (eq_is_bisim rfl)
        (by intro u1 u2 h; subst u2; exact Hk u1)
    have iter_step (fn : Clight.function) (ge : cp_env) (le : cp_tenv)
        (s : Clight.statement) (k0 k1 k : Clight.cont)
        (APP : kseq_app k0 k1 k) :
        Paco.gpaco2 (eqit_ Eq) id Paco.Bot2 rr
          (Tau (result <- ITree.iter (handle_runtime_env_mode sk ce pb fn mode)
              (s, k0, ge, le) ;;
            let (ct, le', ret) := result
            handle_ct mode sk ce pb fn ge ct le' ret k1))
          (Tau (ITree.iter
            (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
            (s, k, ge, le))) := by
      apply Paco.gpaco2_step (eqit_ Eq) id (eqit__mono Eq) Paco.Bot2 rr
      unfold eqit_
      simp [Tau, observe_go]
      constructor
      apply Paco.gpaco2_base (eqit_ Eq) id rr rr
      exact CIH _ _ ⟨fn, ge, le, s, k0, k1, k, APP, rfl, rfl⟩
    have ret_step (result : Option ct_typ × cp_tenv × val) :
        Paco.gpaco2 (eqit_ Eq) id Paco.Bot2 rr (Ret result) (Ret result) := by
      apply Paco.gpaco2_step (eqit_ Eq) id (eqit__mono Eq) Paco.Bot2 rr
      unfold eqit_
      simp [Ret, observe_go]
      exact eqitF.EqRet result result rfl
    have ub_step :
        Paco.gpaco2 (eqit_ Eq) id Paco.Bot2 rr
          (FailureMode.fail (E := eff) mode (A := Option ct_typ × cp_tenv × val))
          (FailureMode.fail (E := eff) mode (A := Option ct_typ × cp_tenv × val)) := by
      apply Paco.gpaco2_step (eqit_ Eq) id (eqit__mono Eq) Paco.Bot2 rr
      cases mode <;>
        (unfold eqit_ FailureMode.fail triggerUB triggerNB unwrapU unwrapN impossibleU
           impossibleN itreeS.trigger ITree.trigger
         rw [bind_vis]
         simp only [bind_ret_l]
         apply eqitF.EqVis
         intro h
         exact False.elim h.down.down)
    have final_eq {r0 rg0 :
        Paco.Rel2 (fun _ : itree eff (Option ct_typ × cp_tenv × val) =>
          itree eff (Option ct_typ × cp_tenv × val))}
        (t : itree eff (Option ct_typ × cp_tenv × val)) :
        Paco.gpaco2 (eqit_ Eq) id r0 rg0 t t := by
      apply Paco.gpaco2_final (eqit_ Eq) id (eqit__mono Eq) r0 rg0
      apply Or.inr
      apply Paco.paco2_mon_bot (eq_is_bisim rfl)
      intro rel x y h
      exact h
    rcases Hrel with ⟨fn, ge, le, s, k0, k1, k, APP, rfl, rfl⟩
    rw [unfold_iter (handle_runtime_env_mode sk ce pb fn mode) (s, k0, ge, le)]
    rw [unfold_iter
      (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode) (s, k, ge, le)]
    cases s
    case Sskip =>
      cases APP with
      | kseq_app_stop k1 =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, handle_ct, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          exact ret_step (none, le, Vundef)
      | kseq_app_seq s k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le s k0 k1 k SUB
      | kseq_app_loop1 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le s2 (Kloop2 s1 s2 k0) k1
            (Kloop2 s1 s2 k) (kseq_app_loop2 s1 s2 k0 k1 k SUB)
      | kseq_app_loop2 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le (Sloop s1 s2) k0 k1 k SUB
      | kseq_app_switch k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sskip k0 k1 k SUB
      | kseq_pending dst fbody ge' le' k1 =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, handle_ct, ct_cmd,
            ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          simp
          rw [unfold_iter
            (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
              (Sskip, k1, ge, le)]
          exact final_eq _
    case Sassign lhs rhs =>
      rw [bind_bind]
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro vp
      rw [bind_bind]
      apply bind_same
      intro v
      rw [bind_bind]
      apply bind_same
      intro v'
      rw [bind_bind]
      apply bind_same
      intro _
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge le Sskip k0 k1 k APP
    case Sset id rhs =>
      rw [bind_bind]
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge (alist_add id v le) Sskip k0 k1 k APP
    case Scall dst fexpr args =>
      rw [bind_bind]
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge (set_opttemp_alist dst v le) Sskip k0 k1 k APP
    case Sbuiltin dst ef tyargs args =>
      rw [bind_bind]
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro vargs
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge (set_opttemp_alist dst v le) Sskip k0 k1 k APP
    case Ssequence s1 s2 =>
      rw [bind_bind]
      simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge le s1 (Kseq s2 k0) k1 (Kseq s2 k)
        (kseq_app_seq s2 k0 k1 k APP)
    case Sifthenelse e s1 s2 =>
      rw [bind_bind]
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      rw [bind_bind]
      apply bind_same
      intro b
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge le (if b then s1 else s2) k0 k1 k APP
    case Sloop s1 s2 =>
      rw [bind_bind]
      simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge le s1 (Kloop1 s1 s2 k0) k1
        (Kloop1 s1 s2 k) (kseq_app_loop1 s1 s2 k0 k1 k APP)
    case Sbreak =>
      cases APP with
      | kseq_app_stop k1 =>
          rw [bind_bind]
          simp only [handle_runtime_env_mode, fail_bind]
          repeat rw [fail_bind]
          exact ub_step
      | kseq_app_seq s k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sbreak k0 k1 k SUB
      | kseq_app_loop1 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sskip k0 k1 k SUB
      | kseq_app_loop2 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sskip k0 k1 k SUB
      | kseq_app_switch k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sskip k0 k1 k SUB
      | kseq_pending dst fbody ge' le' k1 =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, handle_ct, ct_cmd,
            ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          simp
          rw [unfold_iter
            (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
              (Sbreak, k1, ge, le)]
          exact final_eq _
    case Scontinue =>
      cases APP with
      | kseq_app_stop k1 =>
          rw [bind_bind]
          simp only [handle_runtime_env_mode, fail_bind]
          repeat rw [fail_bind]
          exact ub_step
      | kseq_app_seq s k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Scontinue k0 k1 k SUB
      | kseq_app_loop1 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le s2 (Kloop2 s1 s2 k0) k1
            (Kloop2 s1 s2 k) (kseq_app_loop2 s1 s2 k0 k1 k SUB)
      | kseq_app_loop2 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp only [handle_runtime_env_mode, fail_bind]
          repeat rw [fail_bind]
          exact ub_step
      | kseq_app_switch k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Scontinue k0 k1 k SUB
      | kseq_pending dst fbody ge' le' k1 =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, handle_ct, ct_cmd,
            ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          simp
          rw [unfold_iter
            (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
              (Scontinue, k1, ge, le)]
          exact final_eq _
    case Sswitch e sl =>
      rw [bind_bind]
      simp only [handle_runtime_env_mode, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      rw [bind_bind]
      apply bind_same
      intro n
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge le
        (Clight.seq_of_labeled_statement (Clight.select_switch n sl))
        (Kswitch k0) k1 (Kswitch k) (kseq_app_switch k0 k1 k APP)
    case Slabel lbl s =>
      rw [bind_bind]
      simp [handle_runtime_env_mode, bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge le s k0 k1 k APP
    case Sreturn e =>
      cases e with
      | none =>
          rw [bind_bind]
          simp [handle_runtime_env_mode, handle_ct, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          exact ret_step (none, le, Vundef)
      | some a =>
          rw [bind_bind]
          simp only [handle_runtime_env_mode, bind_bind]
          rw [bind_bind]
          apply bind_same
          intro v
          rw [bind_bind]
          apply bind_same
          intro v'
          simp [handle_ct, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          exact ret_step (none, le, v')
    case Sgoto lbl =>
      cases hfind : Clight.find_label lbl fn.fn_body Kstop with
      | none =>
          rw [bind_bind]
          simp only [handle_runtime_env_mode]
          rw [hfind]
          simp only [FailureMode.unwrap, fail_bind]
          repeat rw [fail_bind]
          exact ub_step
      | some sk' =>
          rcases sk' with ⟨s', k'⟩
          rw [bind_bind]
          simp only [handle_runtime_env_mode]
          rw [hfind]
          simp [FailureMode.unwrap, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          rw [bind_tau]
          apply Paco.gpaco2_step (eqit_ Eq) id (eqit__mono Eq) Paco.Bot2 rr
          unfold eqit_
          simp [Tau, observe_go]
          constructor
          conv_rhs =>
            rw [← bind_ret_r (ITree.iter
              (@handle_runtime_env_mode eff HasCall HasEvent sk ce pb fn mode)
                (s', k', ge, le))]
          apply Paco.gpaco2_uclo (eqit_ Eq) (eqit_bind_clo (E := eff)) id
            (eqit__mono Eq) rr rr (eqit_clo_bind Eq)
          apply eqit_bind_clo.pbc_intro_h (RU := ct_eq_none)
          · exact @find_label_normal eff HasCall HasEvent mode lbl sk ce pb fn
              ge le s' k' hfind
          · rintro ⟨ct1, le1, ret1⟩ ⟨ct2, le2, ret2⟩ Hct
            simp only [ct_eq_none] at Hct
            rcases Hct with ⟨Hnone, Heqct, Heqle, Heqret⟩
            subst ct1
            subst ct2
            subst le2
            subst ret2
            simp [handle_ct]
            exact final_eq _
  exact Hcofix _ _ ⟨fn, ge, le, s, k0, k1, k, APP, rfl, rfl⟩

def finish (sk : GEnv.t.{0}) (ce : cp_cenv) (pb : List String) (fn : function)
    (mode : FailureMode.t) (ge : cp_env) (out : ClightStmt.result) (k : cont) : itree eff ClightStmt.result :=
  handle_ct mode sk ce pb fn ge out.1 out.2.1 out.2.2 k

theorem decompose_gen mode sk ce pb fn ge s k0 k1 k le (APP : kseq_app k0 k1 k) :
    ClightStmt.run (eff := eff) sk ce pb fn mode (s, k, ge, le) =
      (out <- ClightStmt.run sk ce pb fn mode (s, k0, ge, le) ;;
       finish sk ce pb fn mode ge out k1) :=
  decompose_gen_iter mode sk ce pb fn ge s k0 k1 k le APP

theorem decompose mode sk ce pb fn ge s k le :
    ClightStmt.run (eff := eff) sk ce pb fn mode (s, k, ge, le) =
      (out <- ClightStmt.run sk ce pb fn mode (s, Kdelim, ge, le) ;;
       finish sk ce pb fn mode ge out k) := by
  apply decompose_gen
  exact kseq_pending none Kdelim_fun (PTree.empty _) (PTree.empty _) k

theorem skip_delim mode sk ce pb fn ge le :
    ClightStmt.run (eff := eff) sk ce pb fn mode (Sskip, Kdelim, ge, le) =
      Ret (some ct_proceed, le, Vundef) := by
  rw [ClightStmt.run_unfold]
  simp only [handle_runtime_env_mode, Kdelim, bind_ret_l, ClightStmt.resume]

theorem break_delim mode sk ce pb fn ge le :
    ClightStmt.run (eff := eff) sk ce pb fn mode (Sbreak, Kdelim, ge, le) =
      Ret (some ct_break, le, Vundef) := by
  rw [ClightStmt.run_unfold]
  simp only [handle_runtime_env_mode, Kdelim, bind_ret_l, ClightStmt.resume]

theorem continue_delim mode sk ce pb fn ge le :
    ClightStmt.run (eff := eff) sk ce pb fn mode (Scontinue, Kdelim, ge, le) =
      Ret (some ct_continue, le, Vundef) := by
  rw [ClightStmt.run_unfold]
  simp only [handle_runtime_env_mode, Kdelim, bind_ret_l, ClightStmt.resume]

theorem finish_normal mode sk ce pb fn ge le v k :
    finish (eff := eff) sk ce pb fn mode ge (some ct_proceed, le, v) k =
      ClightStmt.run sk ce pb fn mode (Sskip, k, ge, le) := rfl

theorem finish_return mode sk ce pb fn ge le v k :
    finish (eff := eff) sk ce pb fn mode ge (none, le, v) k = Ret (none, le, v) := rfl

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


/-- Compose a delimited block with its original continuation, including every exit. -/
theorem wsim_block (QQ : retr_type «Σ» ClightStmt.result ClightStmt.result)
    s_s s_t k_s k_t e_s e_t le_s le_t
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(sim Ep g _ _ QQ ps pt
      (exec_s (run_s (s_s, Kdelim, e_s, le_s)))
      (exec_t (run_t (s_t, Kdelim, e_t, le_t))) ∗
      (∀ out_s out_t, QQ out_s out_t -∗
        sim (∅, ∅) g R_s R_t RR false false
          (ITree.bind (exec_s (finish genv ce publics fn_s mode_s e_s out_s k_s)) ks)
          (ITree.bind (exec_t (finish genv ce publics fn_t mode_t e_t out_t k_t)) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (s_s, k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (s_t, k_t, e_t, le_t))) kt) := by
  rw [decompose mode_s genv ce publics fn_s e_s s_s k_s le_s,
    decompose mode_t genv ce publics fn_t e_t s_t k_t le_t]
  simp only [exec_bind, bind_bind]
  iintro H
  iapply wsim_bind (QQ := QQ)
  iexact H

/-- Normal completion shares one tail proof; escaping exits use `wsim_block`. -/
theorem wsim_join (J : cp_tenv → cp_tenv → iProp «Σ»)
    s_s s_t tail_s tail_t k_s k_t e_s e_t le_s le_t
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(sim Ep g _ _ (fun xs xt =>
      iprop(⌜xs.1 = some ct_proceed ∧ xt.1 = some ct_proceed⌝ ∗ J xs.2.1 xt.2.1)) ps pt
      (exec_s (run_s (s_s, Kdelim, e_s, le_s)))
      (exec_t (run_t (s_t, Kdelim, e_t, le_t))) ∗
      (∀ ls lt, J ls lt -∗ sim (∅, ∅) g R_s R_t RR true true
        (ITree.bind (exec_s (run_s (tail_s, k_s, e_s, ls))) ks)
        (ITree.bind (exec_t (run_t (tail_t, k_t, e_t, lt))) kt))) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (s_s, Kseq tail_s k_s, e_s, le_s))) ks)
      (ITree.bind (exec_t (run_t (s_t, Kseq tail_t k_t, e_t, le_t))) kt) := by
  iintro ⟨BLOCK, JOIN⟩
  iapply wsim_block
  isplitl [BLOCK]
  · iexact BLOCK
  · iintro %xs %xt ⟨%EXITS, POST⟩
    rcases xs with ⟨cs, ls, vs⟩
    rcases xt with ⟨ct, lt, vt⟩
    rcases EXITS with ⟨rfl, rfl⟩
    simp only [finish_normal, ClightStmt.run_skip_seq, exec_tau, bind_tau]
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    iapply JOIN $$ POST

end
end ClightPlus.ClightStmtControl
