/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusSkel
public import ClightPlus.Compiler.ClightPlusExprgen
public import ClightPlus.Compiler.ClightPlusFungen
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Decomposition of the Clight interpreter

Lean port of `proofmode/ClightDecompose.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Ctypes Clight Cop
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

@[rocq_alias kseq_app]
inductive kseq_app : Clight.cont → Clight.cont → Clight.cont → Prop where
  | kseq_app_stop (k : Clight.cont) :
      kseq_app Kstop k Kstop
  | kseq_app_seq (s : Clight.statement) (k0 k1 k : Clight.cont)
      (SUB : kseq_app k0 k1 k) :
      kseq_app (Kseq s k0) k1 (Kseq s k)
  | kseq_app_loop1 (s1 s2 : Clight.statement) (k0 k1 k : Clight.cont)
      (SUB : kseq_app k0 k1 k) :
      kseq_app (Kloop1 s1 s2 k0) k1 (Kloop1 s1 s2 k)
  | kseq_app_loop2 (s1 s2 : Clight.statement) (k0 k1 k : Clight.cont)
      (SUB : kseq_app k0 k1 k) :
      kseq_app (Kloop2 s1 s2 k0) k1 (Kloop2 s1 s2 k)
  | kseq_app_switch (k0 k1 k : Clight.cont)
      (SUB : kseq_app k0 k1 k) :
      kseq_app (Kswitch k0) k1 (Kswitch k)
  | kseq_pending (fn : Option ident) (fbody : Clight.function)
      (ge : Clight.env) (le : Clight.temp_env) (k : Clight.cont) :
      kseq_app (Kcall fn fbody ge le Kstop) k k

export kseq_app
  (kseq_app_stop kseq_app_seq kseq_app_loop1 kseq_app_loop2
    kseq_app_switch kseq_pending)

@[rocq_alias ct_eq_none]
def ct_eq_none :
    (Option ct_typ × cp_tenv × val) → (Option ct_typ × cp_tenv × val) → Prop
  | (ns0, le0, ret0), (ns1, le1, ret1) =>
      ns0 = none ∧ ns0 = ns1 ∧ le0 = le1 ∧ ret0 = ret1

@[rocq_alias kcont_has_call]
def kcont_has_call : Clight.cont → Bool
  | Kstop => false
  | Kseq _ k' => kcont_has_call k'
  | Kloop1 _ _ k' => kcont_has_call k'
  | Kloop2 _ _ k' => kcont_has_call k'
  | Kswitch k' => kcont_has_call k'
  | Kcall _ _ _ _ _ => true

/- These three transparent wrappers are the Lean counterparts of Rocq's
`Scheme`/`Combined Scheme` declarations.  Their argument order follows the
generated Rocq constants exactly. -/

@[rocq_alias statement_ind2]
def statement_ind2
    (P : Clight.statement → Prop)
    (P0 : Clight.labeled_statements → Prop)
    (f : P Sskip)
    (f0 : ∀ e e0, P (Sassign e e0))
    (f1 : ∀ i e, P (Sset i e))
    (f2 : ∀ o e l, P (Scall o e l))
    (f3 : ∀ o e t l, P (Sbuiltin o e t l))
    (f4 : ∀ s, P s → ∀ s0, P s0 → P (Ssequence s s0))
    (f5 : ∀ e s, P s → ∀ s0, P s0 → P (Sifthenelse e s s0))
    (f6 : ∀ s, P s → ∀ s0, P s0 → P (Sloop s s0))
    (f7 : P Sbreak)
    (f8 : P Scontinue)
    (f9 : ∀ o, P (Sreturn o))
    (f10 : ∀ e l, P0 l → P (Sswitch e l))
    (f11 : ∀ l s, P s → P (Slabel l s))
    (f12 : ∀ l, P (Sgoto l))
    (f13 : P0 LSnil)
    (f14 : ∀ o s, P s → ∀ l, P0 l → P0 (LScons o s l)) :
    ∀ s, P s :=
  fun s => Clight.statement.rec
    (motive_1 := P) (motive_2 := P0)
    f f0 f1 f2 f3
    (fun s s0 H H0 => f4 s H s0 H0)
    (fun e s s0 H H0 => f5 e s H s0 H0)
    (fun s s0 H H0 => f6 s H s0 H0)
    f7 f8 f9 f10 f11 f12 f13
    (fun o s l H H0 => f14 o s H l H0) s

@[rocq_alias labeled_statements_ind2]
def labeled_statements_ind2
    (P : Clight.statement → Prop)
    (P0 : Clight.labeled_statements → Prop)
    (f : P Sskip)
    (f0 : ∀ e e0, P (Sassign e e0))
    (f1 : ∀ i e, P (Sset i e))
    (f2 : ∀ o e l, P (Scall o e l))
    (f3 : ∀ o e t l, P (Sbuiltin o e t l))
    (f4 : ∀ s, P s → ∀ s0, P s0 → P (Ssequence s s0))
    (f5 : ∀ e s, P s → ∀ s0, P s0 → P (Sifthenelse e s s0))
    (f6 : ∀ s, P s → ∀ s0, P s0 → P (Sloop s s0))
    (f7 : P Sbreak)
    (f8 : P Scontinue)
    (f9 : ∀ o, P (Sreturn o))
    (f10 : ∀ e l, P0 l → P (Sswitch e l))
    (f11 : ∀ l s, P s → P (Slabel l s))
    (f12 : ∀ l, P (Sgoto l))
    (f13 : P0 LSnil)
    (f14 : ∀ o s, P s → ∀ l, P0 l → P0 (LScons o s l)) :
    ∀ l, P0 l :=
  fun l => Clight.labeled_statements.rec
    (motive_1 := P) (motive_2 := P0)
    f f0 f1 f2 f3
    (fun s s0 H H0 => f4 s H s0 H0)
    (fun e s s0 H H0 => f5 e s H s0 H0)
    (fun s s0 H H0 => f6 s H s0 H0)
    f7 f8 f9 f10 f11 f12 f13
    (fun o s l H H0 => f14 o s H l H0) l

@[rocq_alias statement_mut_ind]
def statement_mut_ind
    (P : Clight.statement → Prop)
    (P0 : Clight.labeled_statements → Prop)
    (f : P Sskip)
    (f0 : ∀ e e0, P (Sassign e e0))
    (f1 : ∀ i e, P (Sset i e))
    (f2 : ∀ o e l, P (Scall o e l))
    (f3 : ∀ o e t l, P (Sbuiltin o e t l))
    (f4 : ∀ s, P s → ∀ s0, P s0 → P (Ssequence s s0))
    (f5 : ∀ e s, P s → ∀ s0, P s0 → P (Sifthenelse e s s0))
    (f6 : ∀ s, P s → ∀ s0, P s0 → P (Sloop s s0))
    (f7 : P Sbreak)
    (f8 : P Scontinue)
    (f9 : ∀ o, P (Sreturn o))
    (f10 : ∀ e l, P0 l → P (Sswitch e l))
    (f11 : ∀ l s, P s → P (Slabel l s))
    (f12 : ∀ l, P (Sgoto l))
    (f13 : P0 LSnil)
    (f14 : ∀ o s, P s → ∀ l, P0 l → P0 (LScons o s l)) :
    (∀ s, P s) ∧ ∀ l, P0 l :=
  ⟨statement_ind2 P P0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14,
   labeled_statements_ind2 P P0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14⟩

@[rocq_alias clight_find_label_no_call]
theorem clight_find_label_no_call (l : Clight.label) :
    (∀ s0 k0 s k,
      kcont_has_call k0 = false →
      Clight.find_label l s0 k0 = some (s, k) →
      kcont_has_call k = false) ∧
    (∀ ls0 k0 s k,
      kcont_has_call k0 = false →
      Clight.find_label_ls l ls0 k0 = some (s, k) →
      kcont_has_call k = false) := by
  let P : Clight.statement → Prop := fun s0 => ∀ k0 s k,
    kcont_has_call k0 = false →
    Clight.find_label l s0 k0 = some (s, k) →
    kcont_has_call k = false
  let P0 : Clight.labeled_statements → Prop := fun ls0 => ∀ k0 s k,
    kcont_has_call k0 = false →
    Clight.find_label_ls l ls0 k0 = some (s, k) →
    kcont_has_call k = false
  change (∀ s0, P s0) ∧ ∀ ls0, P0 ls0
  apply statement_mut_ind P P0
  all_goals
    simp_all only [P, P0, Clight.find_label, Clight.find_label_ls]
  all_goals aesop

variable {eff : CRIS.iEvent.{0}}
variable [HasCall : callE.{0} -< eff]
variable [HasEvent : coreE.{0} -< eff]

@[rocq_alias clight_no_call_normal]
theorem clight_no_call_normal (sk : GEnv.t.{0}) (ce : cp_cenv)
    (pb : List String) (fn : Clight.function) (ge : cp_env) (le : cp_tenv)
    (s : Clight.statement) (k : Clight.cont)
    (FIND : kcont_has_call k = false) :
    eqit ct_eq_none
      (ITree.iter (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
        (s, k, ge, le))
      (ITree.iter (handle_runtime_env sk ce pb fn) (s, k, ge, le)) := by
  unfold eqit
  apply Paco.gpaco2_init (eqit_ ct_eq_none) id (eqit__mono ct_eq_none)
    (id_wcompat ct_eq_none)
  let lrel :
      itree eff (Option ct_typ × cp_tenv × val) →
        itree eff (Option ct_typ × cp_tenv × val) → Prop :=
    fun t1 t2 => ∃ fn ge le s k,
      kcont_has_call k = false ∧
      t1 = ITree.iter (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
        (s, k, ge, le) ∧
      t2 = ITree.iter (handle_runtime_env sk ce pb fn) (s, k, ge, le)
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
          (Tau (ITree.iter (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
            (s, k, ge, le)))
          (Tau (ITree.iter (handle_runtime_env sk ce pb fn) (s, k, ge, le))) := by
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
          (triggerUB (E := eff) (A := Option ct_typ × cp_tenv × val))
          (triggerUB (E := eff) (A := Option ct_typ × cp_tenv × val)) := by
      apply Paco.gpaco2_step (eqit_ ct_eq_none) id (eqit__mono ct_eq_none)
        Paco.Bot2 rr
      unfold eqit_ triggerUB unwrapU impossibleU itreeS.trigger ITree.trigger
      rw [bind_vis]
      simp only [bind_ret_l]
      apply eqitF.EqVis
      intro h
      exact False.elim h.down.down
    rcases Hrel with ⟨fn, ge, le, s, k, FIND, rfl, rfl⟩
    rw [unfold_iter]
    cases s
    case Sskip =>
      cases k with
      | Kstop =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact ret_step le Vundef
      | Kseq s k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le s k FIND
      | Kloop1 s1 s2 k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le s2 (Kloop2 s1 s2 k) FIND
      | Kloop2 s1 s2 k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le (Sloop s1 s2) k FIND
      | Kswitch k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sskip k FIND
      | Kcall dst f ge' le' k =>
          simp [kcont_has_call] at FIND
    case Sassign lhs rhs =>
      simp only [handle_runtime_env, bind_bind]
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
      simp only [handle_runtime_env, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge (alist_add id v le) Sskip k FIND
    case Scall dst fexpr args =>
      simp only [handle_runtime_env, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge (set_opttemp_alist dst v le) Sskip k FIND
    case Sbuiltin dst ef tyargs args =>
      simp only [handle_runtime_env, bind_bind]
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
      simp [handle_runtime_env, bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge le s1 (Kseq s2 k) FIND
    case Sifthenelse e s1 s2 =>
      simp only [handle_runtime_env, bind_bind]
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
      simp [handle_runtime_env, bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge le s1 (Kloop1 s1 s2 k) FIND
    case Sbreak =>
      cases k with
      | Kstop =>
          simp [handle_runtime_env, triggerUB, unwrapU, impossibleU_bind]
          rw [impossibleU_bind]
          exact ub_step
      | Kseq s k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sbreak k FIND
      | Kloop1 s1 s2 k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sskip k FIND
      | Kloop2 s1 s2 k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sskip k FIND
      | Kswitch k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Sskip k FIND
      | Kcall dst f ge' le' k =>
          simp [kcont_has_call] at FIND
    case Scontinue =>
      cases k with
      | Kstop =>
          simp [handle_runtime_env, triggerUB, unwrapU, impossibleU_bind]
          rw [impossibleU_bind]
          exact ub_step
      | Kseq s k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Scontinue k FIND
      | Kloop1 s1 s2 k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le s2 (Kloop2 s1 s2 k) FIND
      | Kloop2 s1 s2 k =>
          simp [handle_runtime_env, triggerUB, unwrapU, impossibleU_bind]
          rw [impossibleU_bind]
          exact ub_step
      | Kswitch k =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact iter_step fn ge le Scontinue k FIND
      | Kcall dst f ge' le' k =>
          simp [kcont_has_call] at FIND
    case Sswitch e sl =>
      simp only [handle_runtime_env, bind_bind]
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
      simp [handle_runtime_env, bind_ret_l, ITree.on_left]
      rw [bind_ret_l]
      exact iter_step fn ge le s k FIND
    case Sgoto lbl =>
      cases hfind : Clight.find_label lbl fn.fn_body Kstop with
      | none =>
          simp only [handle_runtime_env]
          rw [hfind]
          simp [unwrapU, impossibleU_bind]
          rw [impossibleU_bind]
          rw [impossibleU_bind]
          exact ub_step
      | some sk' =>
          rcases sk' with ⟨s', k'⟩
          simp only [handle_runtime_env]
          rw [hfind]
          simp [unwrapU, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          apply iter_step fn ge le s' k'
          exact (clight_find_label_no_call lbl).1 fn.fn_body Kstop s' k'
            rfl hfind
    case Sreturn e =>
      cases e with
      | none =>
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          exact ret_step le Vundef
      | some a =>
          simp only [handle_runtime_env, bind_bind]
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

@[rocq_alias clight_find_label_normal]
theorem clight_find_label_normal (l : Clight.label) (sk : GEnv.t.{0})
    (ce : cp_cenv) (pb : List String) (fn : Clight.function)
    (ge : cp_env) (le : cp_tenv) (s : Clight.statement) (k : Clight.cont)
    (FIND : Clight.find_label l fn.fn_body Kstop = some (s, k)) :
    eqit ct_eq_none
      (ITree.iter (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
        (s, k, ge, le))
      (ITree.iter (handle_runtime_env sk ce pb fn) (s, k, ge, le)) := by
  apply clight_no_call_normal sk ce pb fn ge le s k
  exact (clight_find_label_no_call l).1 fn.fn_body Kstop s k rfl FIND

@[rocq_alias ct_cmd]
def ct_cmd : ct_typ → Clight.statement
  | ct_proceed => Sskip
  | ct_break => Sbreak
  | ct_continue => Scontinue

@[rocq_alias handle_ct]
def handle_ct (sk : GEnv.t.{0}) (ce : cp_cenv) (pb : List String)
    (fn : Clight.function) (ge : cp_env) (ct : Option ct_typ)
    (le : cp_tenv) (ret : val) (k : Clight.cont) :
    itree eff (Option ct_typ × cp_tenv × val) :=
  match ct with
  | none => Ret (none, le, ret)
  | some ct' =>
      ITree.iter (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
        (ct_cmd ct', k, ge, le)

@[rocq_alias clight_decompose_gen]
theorem clight_decompose_gen (sk : GEnv.t.{0}) (ce : cp_cenv)
    (pb : List String) (fn : Clight.function) (ge : cp_env)
    (s : Clight.statement) (k0 k1 k : Clight.cont) (le : cp_tenv)
    (APP : kseq_app k0 k1 k) :
    ITree.iter (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
        (s, k, ge, le) =
      (result <- ITree.iter (handle_runtime_env sk ce pb fn)
          (s, k0, ge, le) ;;
        let (ct, le', ret) := result
        handle_ct sk ce pb fn ge ct le' ret k1) := by
  symm
  apply bisim_is_eq
  unfold eqit
  apply Paco.gpaco2_init (eqit_ Eq) id (eqit__mono Eq) (id_wcompat Eq)
  let lrel :
      itree eff (Option ct_typ × cp_tenv × val) →
        itree eff (Option ct_typ × cp_tenv × val) → Prop :=
    fun t1 t2 => ∃ fn ge le s k0 k1 k,
      kseq_app k0 k1 k ∧
      t1 = (result <- ITree.iter (handle_runtime_env sk ce pb fn)
          (s, k0, ge, le) ;;
        let (ct, le', ret) := result
        handle_ct sk ce pb fn ge ct le' ret k1) ∧
      t2 = ITree.iter (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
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
          (Tau (result <- ITree.iter (handle_runtime_env sk ce pb fn)
              (s, k0, ge, le) ;;
            let (ct, le', ret) := result
            handle_ct sk ce pb fn ge ct le' ret k1))
          (Tau (ITree.iter
            (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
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
          (triggerUB (E := eff) (A := Option ct_typ × cp_tenv × val))
          (triggerUB (E := eff) (A := Option ct_typ × cp_tenv × val)) := by
      apply Paco.gpaco2_step (eqit_ Eq) id (eqit__mono Eq) Paco.Bot2 rr
      unfold eqit_ triggerUB unwrapU impossibleU itreeS.trigger ITree.trigger
      rw [bind_vis]
      simp only [bind_ret_l]
      apply eqitF.EqVis
      intro h
      exact False.elim h.down.down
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
    rw [unfold_iter (handle_runtime_env sk ce pb fn) (s, k0, ge, le)]
    rw [unfold_iter
      (@handle_runtime_env eff HasCall HasEvent sk ce pb fn) (s, k, ge, le)]
    cases s
    case Sskip =>
      cases APP with
      | kseq_app_stop k1 =>
          rw [bind_bind]
          simp [handle_runtime_env, handle_ct, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          exact ret_step (none, le, Vundef)
      | kseq_app_seq s k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le s k0 k1 k SUB
      | kseq_app_loop1 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le s2 (Kloop2 s1 s2 k0) k1
            (Kloop2 s1 s2 k) (kseq_app_loop2 s1 s2 k0 k1 k SUB)
      | kseq_app_loop2 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le (Sloop s1 s2) k0 k1 k SUB
      | kseq_app_switch k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sskip k0 k1 k SUB
      | kseq_pending dst fbody ge' le' k1 =>
          rw [bind_bind]
          simp [handle_runtime_env, handle_ct, ct_cmd,
            ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          simp
          rw [unfold_iter
            (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
              (Sskip, k1, ge, le)]
          exact final_eq _
    case Sassign lhs rhs =>
      rw [bind_bind]
      simp only [handle_runtime_env, bind_bind]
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
      simp only [handle_runtime_env, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge (alist_add id v le) Sskip k0 k1 k APP
    case Scall dst fexpr args =>
      rw [bind_bind]
      simp only [handle_runtime_env, bind_bind]
      rw [bind_bind]
      apply bind_same
      intro v
      simp [bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge (set_opttemp_alist dst v le) Sskip k0 k1 k APP
    case Sbuiltin dst ef tyargs args =>
      rw [bind_bind]
      simp only [handle_runtime_env, bind_bind]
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
      simp [handle_runtime_env, bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge le s1 (Kseq s2 k0) k1 (Kseq s2 k)
        (kseq_app_seq s2 k0 k1 k APP)
    case Sifthenelse e s1 s2 =>
      rw [bind_bind]
      simp only [handle_runtime_env, bind_bind]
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
      simp [handle_runtime_env, bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge le s1 (Kloop1 s1 s2 k0) k1
        (Kloop1 s1 s2 k) (kseq_app_loop1 s1 s2 k0 k1 k APP)
    case Sbreak =>
      cases APP with
      | kseq_app_stop k1 =>
          rw [bind_bind]
          simp [handle_runtime_env, triggerUB, unwrapU, impossibleU_bind]
          rw [impossibleU_bind]
          exact ub_step
      | kseq_app_seq s k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sbreak k0 k1 k SUB
      | kseq_app_loop1 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sskip k0 k1 k SUB
      | kseq_app_loop2 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sskip k0 k1 k SUB
      | kseq_app_switch k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Sskip k0 k1 k SUB
      | kseq_pending dst fbody ge' le' k1 =>
          rw [bind_bind]
          simp [handle_runtime_env, handle_ct, ct_cmd,
            ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          simp
          rw [unfold_iter
            (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
              (Sbreak, k1, ge, le)]
          exact final_eq _
    case Scontinue =>
      cases APP with
      | kseq_app_stop k1 =>
          rw [bind_bind]
          simp [handle_runtime_env, triggerUB, unwrapU, impossibleU_bind]
          rw [impossibleU_bind]
          exact ub_step
      | kseq_app_seq s k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Scontinue k0 k1 k SUB
      | kseq_app_loop1 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le s2 (Kloop2 s1 s2 k0) k1
            (Kloop2 s1 s2 k) (kseq_app_loop2 s1 s2 k0 k1 k SUB)
      | kseq_app_loop2 s1 s2 k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, triggerUB, unwrapU, impossibleU_bind]
          rw [impossibleU_bind]
          exact ub_step
      | kseq_app_switch k0 k1 k SUB =>
          rw [bind_bind]
          simp [handle_runtime_env, bind_ret_l, ITree.on_left]
          rw [bind_ret_l, bind_tau]
          exact iter_step fn ge le Scontinue k0 k1 k SUB
      | kseq_pending dst fbody ge' le' k1 =>
          rw [bind_bind]
          simp [handle_runtime_env, handle_ct, ct_cmd,
            ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          simp
          rw [unfold_iter
            (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
              (Scontinue, k1, ge, le)]
          exact final_eq _
    case Sswitch e sl =>
      rw [bind_bind]
      simp only [handle_runtime_env, bind_bind]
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
      simp [handle_runtime_env, bind_ret_l, ITree.on_left]
      rw [bind_ret_l, bind_tau]
      exact iter_step fn ge le s k0 k1 k APP
    case Sreturn e =>
      cases e with
      | none =>
          rw [bind_bind]
          simp [handle_runtime_env, handle_ct, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          exact ret_step (none, le, Vundef)
      | some a =>
          rw [bind_bind]
          simp only [handle_runtime_env, bind_bind]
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
          simp only [handle_runtime_env]
          rw [hfind]
          simp [unwrapU, impossibleU_bind]
          rw [impossibleU_bind]
          rw [impossibleU_bind]
          exact ub_step
      | some sk' =>
          rcases sk' with ⟨s', k'⟩
          rw [bind_bind]
          simp only [handle_runtime_env]
          rw [hfind]
          simp [unwrapU, bind_ret_l, ITree.on_left]
          rw [bind_ret_l]
          rw [bind_ret_l]
          rw [bind_tau]
          apply Paco.gpaco2_step (eqit_ Eq) id (eqit__mono Eq) Paco.Bot2 rr
          unfold eqit_
          simp [Tau, observe_go]
          constructor
          conv_rhs =>
            rw [← bind_ret_r (ITree.iter
              (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
                (s', k', ge, le))]
          apply Paco.gpaco2_uclo (eqit_ Eq) (eqit_bind_clo (E := eff)) id
            (eqit__mono Eq) rr rr (eqit_clo_bind Eq)
          apply eqit_bind_clo.pbc_intro_h (RU := ct_eq_none)
          · exact @clight_find_label_normal eff HasCall HasEvent lbl sk ce pb fn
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

@[rocq_alias Kdelim_fun]
opaque Kdelim_fun : Clight.function := by
  exact {
    fn_return := Ctypes.Tvoid
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_temps := []
    fn_body := Sskip
  }

@[rocq_alias Kdelim]
def Kdelim : Clight.cont :=
  Kcall none Kdelim_fun (PTree.empty _) (PTree.empty _) Kstop

@[rocq_alias clight_decompose]
theorem clight_decompose (sk : GEnv.t.{0}) (ce : cp_cenv)
    (pb : List String) (fn : Clight.function) (ge : cp_env)
    (s : Clight.statement) (k : Clight.cont) (le : cp_tenv) :
    ITree.iter (@handle_runtime_env eff HasCall HasEvent sk ce pb fn)
        (s, k, ge, le) =
      (result <- ITree.iter (handle_runtime_env sk ce pb fn)
          (s, Kdelim, ge, le) ;;
        let (ct, le', ret) := result
        handle_ct sk ce pb fn ge ct le' ret k) := by
  apply clight_decompose_gen sk ce pb fn ge s Kdelim k k le
  exact kseq_pending none Kdelim_fun (PTree.empty _) (PTree.empty _) k

end

end ClightPlus
