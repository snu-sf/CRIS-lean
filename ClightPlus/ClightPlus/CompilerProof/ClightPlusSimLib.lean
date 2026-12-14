/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompilerProof.STS2SmallStep
public import ClightPlus.CompilerProof.ClightPlusMatchEnv
public meta import Lean.Elab.Tactic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus simulation helper lemmas and tactics

Lean port of `compiler_proof/ClightPlusSimLib.v`.
-/

namespace ClightPlus

open CRIS itreeS Paco
open Iris BI Iris.Std
open Smallstep
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace SimLEM

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias SimLEM.get_tau]
theorem get_tau
    (L : semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (ktr : Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state)
    (prog : String → Option
      (Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (NEXT : ∀ thl : List
        (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}),
      thl[0]? = some ktr →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE prog)
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
         Ret x.2)
        tstate)
    (TH : thl[0]? = some (Tau ktr)) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE prog)
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
       Ret x.2)
      tstate := by
  have HCALL :
      LModTr.handle_callE prog
          ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )) =
        itreeV_nvis (Ret (Sum.inl (0, thl.set 0 ktr))) := by
    simp [LModTr.handle_callE, TH, Tau, go, observe]
  rw [unfold_iterV, HCALL]
  rw [itreeV_itree]
  rw [bind_tau, bind_ret_l]
  unfold LModTr.interp_stateE
  rw [interp_state_tau]
  rw [bind_tau]
  apply paco4_fold
  apply _sim._sim_intro
  apply sim_def.sim_tau_src
  apply paco4_unfold (_sim L) (sim_mon L) r
  apply NEXT
  exact List.getElem?_set_self (Iris.Std.List.lookup_lt_Some TH)

private theorem executor_core
    (prog : String → Option
      (Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (st : lstateT.{0} (GRAUR «Σ»)) {X : Type 1} (ev : coreE.{0} X)
    (ktr : X → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (LOOKUP : thl[0]? = some
      (x <- trigger (E := coreE.{0}) (F := lmodE.{0} (GRAUR «Σ»)) X ev ;;
       ktr x)) :
    (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
        (iterV (LModTr.handle_callE prog)
          ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
     Ret x.2) =
      (v <- trigger (E := coreE.{0}) (F := coreE.{0}) X ev ;;
       Tau
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE prog)
              ((0, thl.set 0 (ktr v)) :
                LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
         Ret x.2)) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [bind_vis] at LOOKUP
  simp only [bind_ret_l] at LOOKUP
  change thl[0]? = some
    (Vis (sum1.inr1 (sum1.inr1 ev)) (fun x : X => ktr x)) at LOOKUP
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  dsimp
  rw [bind_trigger]
  unfold LModTr.interp_stateE
  simp [interp_state_vis, case_sum1, LModTr.pure_state,
    bind_vis, bind_ret_l, bind_bind]
  conv_lhs =>
    rw [bind_trigger]
  unfold trigger ITree.trigger
  conv_rhs =>
    rw [bind_vis]
    simp only [bind_ret_l]
  congr 1
  funext v
  rw [bind_tau]
  rfl

private theorem executor_supdate
    (prog : String → Option
      (Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (st : lstateT.{0} (GRAUR «Σ»)) {X : Type 1}
    (run : lstateT.{0} (GRAUR «Σ») → lstateT.{0} (GRAUR «Σ») × X)
    (ktr : X → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (LOOKUP : thl[0]? = some
      (x <- trigger (E := lstateE.{0} (GRAUR «Σ»))
          (F := lmodE.{0} (GRAUR «Σ»)) X (lstateE.SUpdate run) ;;
       ktr x)) :
    (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
        (iterV (LModTr.handle_callE prog)
          ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
     Ret x.2) =
      Tau
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE prog)
              ((0, thl.set 0 (ktr (run st).2)) :
                LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (run st).1 ;;
         Ret x.2) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [bind_vis] at LOOKUP
  simp only [bind_ret_l] at LOOKUP
  change thl[0]? = some
    (Vis (sum1.inr1 (sum1.inl1 (lstateE.SUpdate run)))
      (fun x : X => ktr x)) at LOOKUP
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [bind_trigger]
  unfold LModTr.interp_stateE
  simp [interp_state_vis, case_sum1, LModTr.handle_stateE,
    bind_vis, bind_ret_l]
  rw [bind_tau]
  rfl

private theorem executor_call_some
    (ms : LMod.t.{0} (GRAUR «Σ»))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (st : lstateT.{0} (GRAUR «Σ»)) (fn : String) (args : Any.t.{0})
    (ktr : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (itr : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (LOOKUP : thl[0]? = some
      (x <- trigger (E := callE.{0}) (F := lmodE.{0} (GRAUR «Σ»))
          Any.t.{0} (callE.Call fn args) ;;
       ktr x))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fname.funid fn) = some itr) :
    (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
        (iterV (LModTr.handle_callE (LMod.prog ms))
          ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
     Ret x.2) =
      Tau
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl.set 0
                (x <- itr args ;; Tau (ktr x))) :
                LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
         Ret x.2) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [bind_vis] at LOOKUP
  simp only [bind_ret_l] at LOOKUP
  change thl[0]? = some
    (Vis (sum1.inl1 (callE.Call fn args))
      (fun x : Any.t.{0} => ktr x)) at LOOKUP
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold LMod.prog
  rw [FFIND]
  unfold itreeV_itree
  rw [bind_tau]
  unfold LModTr.interp_stateE
  simp [unwrapU, interp_state_tau, bind_ret_l]
  rw [bind_tau]
  rfl

@[rocq_alias SimLEM.get_take]
theorem get_take
    (L : semantics) {P : Prop} {Y : Type 1}
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (scopes : List String)
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (ktr : P → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state)
    (prog : String → Option
      (Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (NEXT : ∀
      thl : P → List
        (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}),
      ∀ p : P,
      (thl p)[0]? = some
        (x <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr p))) ;;
         ktr' x) →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE prog)
              ((0, thl p) :
                LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
         Ret x.2)
        tstate)
    (TH : thl[0]? = some
      (x <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (p <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                  (EventProp.{0} P) (coreE.Take (EventProp.{0} P)) ;;
               ktr p.down.down))) ;;
       ktr' x)) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE prog)
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
       Ret x.2)
      tstate := by
  have HNORM :
      (x <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (p <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                  (EventProp.{0} P) (coreE.Take (EventProp.{0} P)) ;;
               ktr p.down.down))) ;;
       ktr' x) =
      (p <- trigger (E := coreE.{0})
          (F := lmodE.{0} (GRAUR «Σ»))
          (EventProp.{0} P) (coreE.Take (EventProp.{0} P)) ;;
       x <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (ktr p.down.down))) ;;
       ktr' x) := by
    hnorm_itr
  rw [HNORM] at TH
  rw [executor_core prog thl st (coreE.Take (EventProp.{0} P))
    (fun p =>
      x <- ModTr.trans Y
        (SB.sandbox
          (msk_real (msk_scp scopes msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
            (ktr p.down.down))) ;;
      ktr' x) TH]
  apply paco4_fold
  apply _sim._sim_intro
  apply sim_def.sim_take_src (EventProp.{0} P)
  intro p
  apply _sim._sim_intro
  apply sim_def.sim_tau_src
  apply paco4_unfold (_sim L) (sim_mon L) r
  let thl' : P → List
      (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}) :=
    fun q =>
      thl.set 0
        (x <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr q))) ;;
         ktr' x)
  have HLOOK :
      (thl' p.down.down)[0]? = some
        (x <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                (ktr p.down.down))) ;;
         ktr' x) := by
    unfold thl'
    exact List.getElem?_set_self (Iris.Std.List.lookup_lt_Some TH)
  have HSIM := NEXT thl' p.down.down HLOOK
  unfold thl' at HSIM
  exact HSIM

@[rocq_alias SimLEM.kill_by_ub]
theorem kill_by_ub
    (L : semantics) {X : Type 1}
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (scopes : List String)
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (ktr : False → Citree.{0} (crisE.{0} «Σ») X)
    (ktr' : X → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state)
    (prog : String → Option
      (Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (TH : thl[0]? = some
      (x <- ModTr.trans X
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (p <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                  (EventProp.{0} False)
                  (coreE.Take (EventProp.{0} False)) ;;
               ktr p.down.down))) ;;
       ktr' x)) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE prog)
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
       Ret x.2)
      tstate := by
  apply get_take (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (L := L) (P := False) (Y := X) (r := r) (scopes := scopes)
    (thl := thl) (ktr := ktr) (ktr' := ktr') (tstate := tstate)
    (prog := prog) (b := b) (b' := b') (st := st)
  · intro thl p TH
    exact False.elim p
  · exact TH

@[rocq_alias SimLEM.get_choose]
theorem get_choose
    (L : semantics) {X Y : Type 1}
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (scopes : List String)
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (ktr : X → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state)
    (prog : String → Option
      (Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (NEXT : ∀
      thl : X → List
        (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}),
      (∀ x : X, (thl x)[0]? = some
        (y <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
         ktr' y)) →
      ∃ x : X,
        paco4 (_sim L) r true b
          (z <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
              (iterV (LModTr.handle_callE prog)
                ((0, thl x) :
                  LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
           Ret z.2)
          tstate)
    (TH : thl[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                  X (coreE.Choose X) ;;
               ktr x))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (z <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE prog)
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
       Ret z.2)
      tstate := by
  have HNORM :
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                  X (coreE.Choose X) ;;
               ktr x))) ;;
       ktr' y) =
      (x <- trigger (E := coreE.{0})
          (F := lmodE.{0} (GRAUR «Σ»)) X (coreE.Choose X) ;;
       y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
       ktr' y) := by
    hnorm_itr
  rw [HNORM] at TH
  have HLT : 0 < thl.length := Iris.Std.List.lookup_lt_Some TH
  let thl' : X → List
      (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}) :=
    fun x =>
      thl.set 0
        (y <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
         ktr' y)
  have HLOOK : ∀ x : X, (thl' x)[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
       ktr' y) := by
    intro x
    unfold thl'
    exact List.getElem?_set_self HLT
  obtain ⟨x, HSIM⟩ := NEXT thl' HLOOK
  unfold thl' at HSIM
  rw [executor_core prog thl st (coreE.Choose X)
    (fun x =>
      y <- ModTr.trans Y
        (SB.sandbox
          (msk_real (msk_scp scopes msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
      ktr' y) TH]
  apply paco4_fold
  apply _sim._sim_intro
  apply sim_def.sim_choose_src X
  refine ⟨x, ?_⟩
  apply _sim._sim_intro
  apply sim_def.sim_tau_src
  apply paco4_unfold (_sim L) (sim_mon L) r
  exact HSIM

@[rocq_alias SimLEM.get_ret]
theorem get_ret {X Y : Type 1} (scopes : List String)
    (ktr' : X → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Y) (x : X) :
    (y <- ModTr.trans X
        (SB.sandbox
          (msk_real (msk_scp scopes msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
            (Ret (E := crisE.{0} «Σ») x))) ;;
     ktr' y) = ktr' x := by
  hnorm_itr

@[rocq_alias SimLEM.pull_tau]
theorem pull_tau {X Y : Type 1} (scopes : List String)
    (ktr : Citree.{0} (crisE.{0} «Σ») X)
    (ktr' : X → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Y) :
    (y <- ModTr.trans X
        (SB.sandbox
          (msk_real (msk_scp scopes msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (Tau ktr))) ;;
     ktr' y) =
      Tau
        (y <- ModTr.trans X
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ ktr)) ;;
         ktr' y) := by
  hnorm_itr

@[rocq_alias SimLEM.get_get]
theorem get_get
    (L : semantics) {Y : Type 1} (res : GRAUR «Σ»)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (ktr : Any.t.{0} → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state)
    (prog : String → Option
      (Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (b b' : Bool) (pstate : GMap key (Option Any.t.{0}))
    (k1 k2 : String) (v : Any.t.{0})
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate (k1, k2) = some (some v))
    (NEXT : ∀
      thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}),
      thl[0]? = some
        (y <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp [k1] msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr v))) ;;
         ktr' y) →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE prog)
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (pstate, res) ;;
         Ret x.2)
        tstate)
    (TH : thl[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp [k1] msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := pgE.{0}) (F := crisE.{0} «Σ»)
                  Any.t.{0} (pgE.SGet (k1, k2)) ;;
               ktr x))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE prog)
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  have HMASK :
      msk_real (msk_scp [k1] msk_true) Any.t.{0}
        (subevent (E := pgE.{0}) (F := crisE.{0} «Σ») Any.t.{0}
          (pgE.SGet (k1, k2))) = true := by
    change bool_decide (k1 ∈ [k1]) = true
    exact (bool_decide_eq_true _).mpr (by simp)
  rw [SRed.bind, SRed.pg, SBRed.bind, trigger_vis, SBRed.vis, HMASK] at TH
  simp only [Bool.true_or, cond_true] at TH
  simp only [SBRed.ret] at TH
  simp only [← trigger_vis] at TH
  rw [Red.bind, Red.pg] at TH
  unfold ModTr.handle_pgE ModTr.get_kv at TH
  simp only [itreeV_itree, ITree.trigger, bind_vis, bind_ret_l] at TH
  simp only [← bind_trigger_vis] at TH
  have HSTEP := executor_supdate prog thl (pstate, res)
    (fun x : lstateT.{0} (GRAUR «Σ») => (x, x))
    (fun x =>
      y <- ModTr.trans Y
        (SB.sandbox
          (msk_real (msk_scp [k1] msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
            (ktr
              (match PartialMap.get? x.1 (k1, k2) with
               | some (some v) => v
               | _ => Any.upcast (T := ULift.{0,0} Unit) (ULift.up ()))))) ;;
      ktr' y)
    TH
  rw [HSTEP]
  dsimp only
  rw [PSTATE]
  have HLT : 0 < thl.length := Iris.Std.List.lookup_lt_Some TH
  let thl' := thl.set 0
    (y <- ModTr.trans Y
        (SB.sandbox
          (msk_real (msk_scp [k1] msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr v))) ;;
     ktr' y)
  have HLOOK : thl'[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp [k1] msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr v))) ;;
       ktr' y) := by
    unfold thl'
    exact List.getElem?_set_self HLT
  have HSIM := NEXT thl' HLOOK
  apply paco4_fold
  apply _sim._sim_intro
  apply sim_def.sim_tau_src
  apply paco4_unfold (_sim L) (sim_mon L) r
  unfold thl' at HSIM
  exact HSIM

@[rocq_alias SimLEM.get_put]
theorem get_put
    (L : semantics) {Y : Type 1} (res : GRAUR «Σ»)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (ktr : EventUnit.{0} → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state)
    (prog : String → Option
      (Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (b b' : Bool) (pstate : GMap key (Option Any.t.{0}))
    (k1 k2 : String) (v : Any.t.{0})
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (NEXT : ∀
      thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}),
      thl[0]? = some
        (y <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp [k1] msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                (ktr PUnit.unit))) ;;
         ktr' y) →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE prog)
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (PartialMap.insert pstate (k1, k2) (some v), res) ;;
         Ret x.2)
        tstate)
    (TH : thl[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp [k1] msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := pgE.{0}) (F := crisE.{0} «Σ»)
                  EventUnit.{0} (pgE.SPut (k1, k2) v) ;;
               ktr x))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE prog)
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  have HMASK :
      msk_real (msk_scp [k1] msk_true) EventUnit.{0}
        (subevent (E := pgE.{0}) (F := crisE.{0} «Σ») EventUnit.{0}
          (pgE.SPut (k1, k2) v)) = true := by
    change bool_decide (k1 ∈ [k1]) = true
    exact (bool_decide_eq_true _).mpr (by simp)
  rw [SRed.bind, SRed.pg, SBRed.bind, trigger_vis, SBRed.vis, HMASK] at TH
  simp only [Bool.true_or, cond_true] at TH
  simp only [SBRed.ret] at TH
  simp only [← trigger_vis] at TH
  rw [Red.bind, Red.pg] at TH
  unfold ModTr.handle_pgE ModTr.put_kv at TH
  simp only [itreeV_itree, ITree.trigger, bind_vis, bind_ret_l] at TH
  simp only [← bind_trigger_vis] at TH
  have HSTEP1 := executor_supdate prog thl (pstate, res)
    (fun x : lstateT.{0} (GRAUR «Σ») => (x, x))
    (fun x =>
      z <- trigger (E := lstateE.{0} (GRAUR «Σ»))
        (F := lmodE.{0} (GRAUR «Σ»)) EventUnit.{0}
        (sPut (PartialMap.insert x.1 (k1, k2) (some v), x.2)) ;;
      y <- ModTr.trans Y
        (SB.sandbox
          (msk_real (msk_scp [k1] msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr z))) ;;
      ktr' y)
    TH
  rw [HSTEP1]
  dsimp only
  have HLT : 0 < thl.length := Iris.Std.List.lookup_lt_Some TH
  let putThread : Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
    z <- trigger (E := lstateE.{0} (GRAUR «Σ»))
      (F := lmodE.{0} (GRAUR «Σ»)) EventUnit.{0}
      (sPut (PartialMap.insert pstate (k1, k2) (some v), res)) ;;
    y <- ModTr.trans Y
      (SB.sandbox
        (msk_real (msk_scp [k1] msk_true))
        (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr z))) ;;
    ktr' y
  let thl1 := thl.set 0 putThread
  have HLOOK1 : thl1[0]? = some putThread := by
    unfold thl1
    exact List.getElem?_set_self HLT
  have HSTEP2 := executor_supdate prog thl1 (pstate, res)
    (fun _ : lstateT.{0} (GRAUR «Σ») =>
      ((PartialMap.insert pstate (k1, k2) (some v), res), PUnit.unit))
    (fun z =>
      y <- ModTr.trans Y
        (SB.sandbox
          (msk_real (msk_scp [k1] msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr z))) ;;
      ktr' y)
    HLOOK1
  apply paco4_fold
  apply _sim._sim_intro
  apply sim_def.sim_tau_src
  rw [HSTEP2]
  dsimp only
  let nextThread : Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
    y <- ModTr.trans Y
      (SB.sandbox
        (msk_real (msk_scp [k1] msk_true))
        (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr PUnit.unit))) ;;
    ktr' y
  have HLT1 : 0 < thl1.length := Iris.Std.List.lookup_lt_Some HLOOK1
  let thl2 := thl1.set 0 nextThread
  have HLOOK2 : thl2[0]? = some nextThread := by
    unfold thl2
    exact List.getElem?_set_self HLT1
  have HSIM := NEXT thl2 HLOOK2
  apply _sim._sim_intro
  apply sim_def.sim_tau_src
  apply paco4_unfold (_sim L) (sim_mon L) r
  unfold thl2 nextThread at HSIM
  exact HSIM

@[rocq_alias SimLEM.get_call]
theorem get_call
    (L : semantics) {Y : Type 1}
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (ktr : Any.t.{0} → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (scopes : List String) (fn : String) (args : Any.t.{0})
    (itr : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fname.funid fn) = some itr)
    (NEXT : ∀
      thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}),
      thl[0]? = some
        (x <- itr args ;;
         Tau
           (y <- ModTr.trans Y
              (SB.sandbox
                (msk_real (msk_scp scopes msk_true))
                (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
            ktr' y)) →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
         Ret x.2)
        tstate)
    (TH : thl[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := callE.{0}) (F := crisE.{0} «Σ»)
                  Any.t.{0} (callE.Call fn args) ;;
               ktr x))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
       Ret x.2)
      tstate := by
  rw [SRed.bind, SRed.call, bind_tau, SBRed.tau, Red.tau, bind_tau] at TH
  have HEMPTY :
      PartialMap.get? ((∅ : specmap.{0} «Σ»).1) (fname.funid fn) = none := by
    rfl
  rw [HEMPTY] at TH
  unfold SModTr.HoareCall at TH
  dsimp only at TH
  have HMASK :
      msk_real (msk_scp scopes msk_true) Any.t.{0}
        (subevent (E := callE.{0}) (F := crisE.{0} «Σ») Any.t.{0}
          (callE.Call fn args)) = true := by
    rfl
  unfold SModTr.triggerCall at TH
  rw [SBRed.bind, trigger_vis, SBRed.vis, HMASK] at TH
  simp only [Bool.true_or, cond_true] at TH
  simp only [SBRed.ret] at TH
  simp only [← trigger_vis] at TH
  rw [Red.bind, Red.call] at TH
  rw [bind_bind] at TH
  apply get_tau (L := L) (r := r) (tstate := tstate)
    (prog := LMod.prog ms) (b := b) (b' := b') (st := st) (TH := TH)
  intro thl1 HLOOK1
  have HSTEP := executor_call_some ms thl1 st fn args
    (fun x =>
      y <- ModTr.trans Y
        (SB.sandbox
          (msk_real (msk_scp scopes msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
      ktr' y)
    itr HLOOK1 FFIND
  have HLT1 : 0 < thl1.length := Iris.Std.List.lookup_lt_Some HLOOK1
  let thl2 := thl1.set 0
    (x <- itr args ;;
     Tau
       (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
        ktr' y))
  have HLOOK2 : thl2[0]? = some
      (x <- itr args ;;
       Tau
         (y <- ModTr.trans Y
            (SB.sandbox
              (msk_real (msk_scp scopes msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
          ktr' y)) := by
    unfold thl2
    exact List.getElem?_set_self HLT1
  have HSIM := NEXT thl2 HLOOK2
  rw [HSTEP]
  apply paco4_fold
  apply _sim._sim_intro
  apply sim_def.sim_tau_src
  apply paco4_unfold (_sim L) (sim_mon L) r
  unfold thl2 at HSIM
  exact HSIM

end SimLEM

namespace SimTAC

export SimLEM
  (get_tau get_take kill_by_ub get_choose get_ret pull_tau get_get get_put
    get_call)

/-!
Coq-to-Lean tactic mapping for the `SimTAC` block:

* The nine opaque `SimLEM` results retain their source names (`get_tau`,
  `get_take`, `kill_by_ub`, `get_choose`, `get_ret`, `pull_tau`, `get_get`,
  `get_put`, and `get_call`) and carry matching `rocq_alias` names.  The local
  proof-only Ltac helpers preceding them are expanded at their use sites into
  structured Lean tactic blocks.
* `Global Opaque` becomes Lean's `irreducible` attribute at the same point in
  the file.
* The exported tactics `uiter`, `lth`, `th`, `rth`, `stept`,
  `unfold_wrappers`, `get_call`, `get_fun`, `get_get`, `get_put`, `get_ret`,
  `get_tau`, `use_lemma`, `use_next`, `normalize`, and `removeUB` retain their
  source spellings and argument order.
* Coq's imported `ired` becomes `_sim_ired`: `cbn` becomes the small
  `dsimp only` step, while `hrepeat do 1 ired1` becomes the fuel-bounded
  `simIredCore` recursion over the same ordered rewrite family.
* `rewrite unfold_iter` becomes `rw [itreeS.unfold_iter]`.
* `list_lookup_insert` / `lookup_lt_is_Some_1` become
  `List.getElem?_set_self` / `Iris.Std.List.lookup_lt_Some`.
* `list_insert_insert` becomes `List.set_set`.
* `try pfold; econs; eapply sim_tau_src` becomes `try pfold`,
  `_sim._sim_intro`, then `sim_def.sim_tau_src`.
* Coq `match goal` branches become explicit `Expr` discrimination on the
  lookup hypothesis and, where present, the enclosing `paco4 (_sim L)` goal.
* `eapply`, `eassumption`, and `et` become `eapply`, `assumption`, and
  `solve_by_elim`, respectively.
* `clear ...; intros; rename ...` becomes the corresponding `MVarId`
  clearing, introduction, and renaming operations.
* Coq's local `simpl` calls become `dsimp only` plus the exact named rewrites
  (`Any.upcast_downcast`, `bind_ret_l`, and `SimLEM.get_ret`).
* Coq's comma-separated `unfold compile_funbody, ccallU, LModTr.trans`
  tolerates a head that is absent from the selected lookup hypothesis.  Lean
  mirrors that behavior with three ordered, individually guarded `try unfold`
  steps before rewriting `bind_bind`.
* `des_ifs` after the optionally present `triggerUB` / `unwrapU` wrappers
  becomes structural `split at H` plus contradiction elimination.  Lean's
  factored `impossibleU` representation additionally needs repeated
  `impossibleU_bind` rewrites before applying `kill_by_ub`.
-/

/- Rocq establishes these transparency barriers only after proving `SimLEM`.
Keep the same ordering so the proofs above elaborate with the source file's
pre-barrier transparency. -/
set_option allowUnsafeReducibility true in
attribute [irreducible]
  SModTr.trans itreeS.interp_state SB.sandbox Pos.of_nat Pos.of_succ_nat

public meta section

open Lean Elab Tactic Meta

inductive LookupShape where
  | direct
  | applied

structure LookupHyp where
  hypId : FVarId
  hyp : Ident
  threadId : FVarId
  thread : Ident

inductive LookupMatch where
  | direct (info : LookupHyp)
  | applied (info : LookupHyp)

inductive RuleDischarge where
  | lookupOnly
  | firstAssumption
  | assumptions
  | solveByElim

inductive RulePost where
  | none
  | getCall
  | getGet
  | getPut

def localIdent? (decl : LocalDecl) : Option Ident :=
  if decl.userName.isAnonymous then none else some (mkIdent decl.userName)

def eqSides? (e : Expr) : Option (Expr × Expr) := do
  let some args := e.consumeMData.appM? ``Eq | none
  guard <| 2 ≤ args.size
  pure (args[args.size - 2]!, args[args.size - 1]!)

def lookupZeroContainer? (e : Expr) : MetaM (Option Expr) := do
  let some args := e.consumeMData.appM? ``GetElem?.getElem? | return none
  if args.size < 2 then return none
  unless (← getNatValue? args.back!) == some 0 do return none
  return some args[args.size - 2]!

def lookupContainerFromType? (type : Expr) : MetaM (Option Expr) := do
  let some (lhs, _) := eqSides? type | return none
  lookupZeroContainer? lhs

def lookupThread? (shape : LookupShape) (container : Expr) : Option FVarId :=
  match shape, container.consumeMData with
  | .direct, .fvar threadId => some threadId
  | .applied, .app fn _ =>
      match fn.consumeMData with
      | .fvar threadId => some threadId
      | _ => none
  | _, _ => none

def findLookupHyp? (shape : LookupShape) : TacticM (Option LookupHyp) :=
    withMainContext do
  for hypId in (← getLCtx).getFVarIds.reverse do
    let decl := (← getLCtx).getFVar! (mkFVar hypId)
    unless decl.isImplementationDetail do
      let some hyp := localIdent? decl | continue
      let type ← instantiateMVars decl.type
      let some container ← lookupContainerFromType? type | continue
      let some threadId := lookupThread? shape container | continue
      let threadDecl := (← getLCtx).getFVar! (mkFVar threadId)
      let some thread := localIdent? threadDecl | continue
      return some { hypId, hyp, threadId, thread }
  return none

def findLookupMatch? : TacticM (Option LookupMatch) := do
  if let some info ← findLookupHyp? .direct then
    return some (.direct info)
  if let some info ← findLookupHyp? .applied then
    return some (.applied info)
  return none

def findAnyLookupHyp? : TacticM (Option (FVarId × Ident)) :=
    withMainContext do
  for hypId in (← getLCtx).getFVarIds.reverse do
    let decl := (← getLCtx).getFVar! (mkFVar hypId)
    unless decl.isImplementationDetail do
      let some hyp := localIdent? decl | continue
      let type ← instantiateMVars decl.type
      if (← lookupContainerFromType? type).isSome then
        return some (hypId, hyp)
  return none

def directSimArg? : List Expr → Option Expr
  | [] => none
  | arg :: args =>
      let arg := arg.consumeMData
      if arg.getAppFn.constName? == some ``ClightPlus._sim then
        arg.getAppArgs.back?
      else
        directSimArg? args

partial def findSimSemantics? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.getAppFn.constName? == some ``Paco.paco4 then
    directSimArg? e.getAppArgs.toList
  else
    match e with
    | .app f a => findSimSemantics? f <|> findSimSemantics? a
    | .lam _ d b _ | .forallE _ d b _ =>
        findSimSemantics? d <|> findSimSemantics? b
    | .letE _ t v b _ =>
        findSimSemantics? t <|> findSimSemantics? v <|> findSimSemantics? b
    | .proj _ _ b | .mdata _ b => findSimSemantics? b
    | _ => none

def getSimSemantics : TacticM Expr := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some L := findSimSemantics? target |
    throwError "SimTAC: the goal does not contain `paco4 (_sim L)`"
  return L

partial def containsUpcastDowncast (e : Expr) : Bool :=
  let e := e.consumeMData
  let here :=
    if e.getAppFn.constName? == some ``Any.downcast then
      match e.getAppArgs.back? with
      | some arg => arg.consumeMData.getAppFn.constName? == some ``Any.upcast
      | none => false
    else
      false
  if here then true else
    match e with
    | .app f a => containsUpcastDowncast f || containsUpcastDowncast a
    | .lam _ d b _ | .forallE _ d b _ =>
        containsUpcastDowncast d || containsUpcastDowncast b
    | .letE _ t v b _ =>
        containsUpcastDowncast t || containsUpcastDowncast v ||
          containsUpcastDowncast b
    | .proj _ _ b | .mdata _ b => containsUpcastDowncast b
    | _ => false

partial def containsConst (name : Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.getAppFn.constName? == some name then true else
    match e with
    | .app f a => containsConst name f || containsConst name a
    | .lam _ d b _ | .forallE _ d b _ =>
        containsConst name d || containsConst name b
    | .letE _ t v b _ =>
        containsConst name t || containsConst name v || containsConst name b
    | .proj _ _ b | .mdata _ b => containsConst name b
    | _ => false

def findUpcastDowncastHyp? : TacticM (Option Ident) := withMainContext do
  for hypId in (← getLCtx).getFVarIds.reverse do
    let decl := (← getLCtx).getFVar! (mkFVar hypId)
    unless decl.isImplementationDetail do
      let some hyp := localIdent? decl | continue
      let type ← instantiateMVars decl.type
      if containsUpcastDowncast type then return some hyp
  return none

def tryCloseGoal (goals : List MVarId) (goal : MVarId)
    (tac : TSyntax `tactic) : TacticM Bool := do
  if ← goal.isAssigned then return true
  let saved ← saveState
  try
    -- Keep sibling goals live while running the tactic.  Temporarily dropping
    -- them lets Lean's synthetic-mvar handler discharge them with `sorry`.
    setGoals (goal :: goals.filter (· != goal))
    evalTactic tac
    if ← goal.isAssigned then
      return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

def liveGoals (goals : List MVarId) : TacticM (List MVarId) := do
  let mut result := []
  for goal in goals do
    unless ← goal.isAssigned do
      result := result ++ [goal]
  return result

def closeLookupGoal (goals : List MVarId) (hyp : Ident) : TacticM Bool := do
  for goal in goals.reverse do
    unless ← goal.isAssigned do
      let saved ← saveState
      try
        -- Keep the sibling metavariable goals installed while applying the
        -- lookup.  Rocq's `apply H` can instantiate parameters represented by
        -- those siblings; isolating this goal would make Lean reject the same
        -- application as underconstrained.
        setGoals (goal :: goals.filter (· != goal))
        evalTactic (← `(tactic| exact $hyp:ident))
        if ← goal.isAssigned then return true
        saved.restore
      catch _ =>
        saved.restore
  return false

def dischargeRuleGoals (goals : List MVarId) (hyp : Ident)
    (mode : RuleDischarge) (lookupAlreadyUsed : Bool) : TacticM (List MVarId) := do
  unless lookupAlreadyUsed do
    unless ← closeLookupGoal goals hyp do
      throwError "SimTAC: the selected lookup hypothesis did not discharge a rule premise"
  let goals ← liveGoals goals
  match mode with
  | .lookupOnly => return goals
  | .firstAssumption =>
      let goal :: _ := goals |
        throwError "SimTAC: expected the rule's first side condition"
      unless ← tryCloseGoal goals goal (← `(tactic| assumption)) do
        throwError "SimTAC: could not discharge the rule's first side condition"
      liveGoals goals
  | .assumptions =>
      for goal in goals do
        let _ ← tryCloseGoal goals goal (← `(tactic| assumption))
      liveGoals goals
  | .solveByElim =>
      for goal in goals do
        let _ ← tryCloseGoal goals goal (← `(tactic| solve_by_elim))
      liveGoals goals

def clearOldLookup (goal : MVarId) (info : LookupHyp) : TacticM MVarId := do
  setGoals [goal]
  evalTactic (← `(tactic| clear $info.thread:ident $info.hyp:ident))
  let [goal] ← getUnsolvedGoals |
    throwError "SimTAC: clearing the old lookup changed the number of goals"
  return goal

def postprocessRule (goal : MVarId) (post : RulePost) : TacticM (List MVarId) := do
  setGoals [goal]
  let H := mkIdent `H
  match post with
  | .none => pure ()
  | .getCall =>
      -- Rocq's `simpl in H` succeeds even when it makes no progress.
      evalTactic (← `(tactic| try dsimp only at $H:ident))
  | .getGet =>
      evalTactic (← `(tactic|
        (try dsimp only at $H:ident
         rw [Any.upcast_downcast] at $H:ident
         dsimp only [CRIS.unwrapU] at $H:ident
         rw [itreeS.bind_ret_l] at $H:ident)))
  | .getPut =>
      evalTactic (← `(tactic|
        (try dsimp only at $H:ident
         rw [SimLEM.get_ret] at $H:ident)))
  getUnsolvedGoals

def prepareTwoIntroGoal (goal : MVarId) (info : LookupHyp)
    (post : RulePost) : TacticM (List MVarId) := do
  let goal ← clearOldLookup goal info
  let (introduced, goal) ← goal.withContext <| goal.introN 2 [`th, `H]
  unless introduced.size == 2 do
    throwError "SimTAC: expected the continuation to introduce `th` and `H`"
  postprocessRule goal post

def renameFreshLookup : TacticM Unit := do
  match ← findLookupMatch? with
  -- Coq: | H0 : ?th0 !! 0 = _ |- _ => rename H0 into H, th0 into th
  | some (.direct info) =>
      let goal ← getMainGoal
      let goal ← goal.rename info.hypId `H
      let goal ← goal.rename info.threadId `th
      replaceMainGoal [goal]
  -- Coq: | H0 : (?th0 _) !! 0 = _ |- _ => rename H0 into H, th0 into th
  | some (.applied info) =>
      let goal ← getMainGoal
      let goal ← goal.rename info.hypId `H
      let goal ← goal.rename info.threadId `th
      replaceMainGoal [goal]
  | none =>
      throwError "SimTAC: no freshly introduced lookup hypothesis was found"

def prepareAllIntroGoal (goal : MVarId) (info : LookupHyp) : TacticM (List MVarId) := do
  let goal ← clearOldLookup goal info
  let (_, goal) ← goal.withContext goal.intros
  setGoals [goal]
  renameFreshLookup
  getUnsolvedGoals

def applyLookupRule (applyTac : TSyntax `tactic) (info : LookupHyp)
    (mode : RuleDischarge) (allIntros : Bool) (post : RulePost)
    (lookupAlreadyUsed : Bool := false) : TacticM Unit := do
  let current ← getUnsolvedGoals
  let main :: rest := current | throwError "SimTAC: no goals"
  setGoals [main]
  evalTactic applyTac
  let generated ← getUnsolvedGoals
  let generated ←
    dischargeRuleGoals generated info.hyp mode lookupAlreadyUsed
  let mut prepared := []
  for goal in generated do
    let goals ←
      if allIntros then prepareAllIntroGoal goal info
      else prepareTwoIntroGoal goal info post
    prepared := prepared ++ goals
  setGoals (prepared ++ rest)

/- `rw [subst_bind]` can match Lean's `ITree.bind` merely by delta reduction,
whereas Rocq tries that branch only for a syntactic `ITree.subst`.  Guard the
rewrite by the source head so the ordered `first` below has the same commit
point as Rocq. -/
elab "_sim_rewrite_subst" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  unless containsConst ``ITree.subst target do
    throwError "no syntactic `ITree.subst` occurrence"
  evalTactic (← `(tactic| rw [CRIS.subst_bind]))

/- Coq's `ired1` is an ordered `first`; retaining that order is important
because several of these equalities overlap after beta/iota reduction. -/
macro "_sim_ired_once" : tactic =>
  `(tactic|
    first
    -- Coq: [ rewrite subst_bind
    | _sim_rewrite_subst
    -- Coq: | rewrite bind_bind
    | rw [itreeS.bind_bind]
    -- Coq: | rewrite bind_ret_l
    | rw [itreeS.bind_ret_l]
    -- Coq: | rewrite bind_ret_r
    | rw [itreeS.bind_ret_r]
    -- Coq: | rewrite bind_tau
    | rw [itreeS.bind_tau]
    -- Coq: | rewrite interp_vis
    | rw [itreeS.interp_vis]
    -- Coq: | rewrite interp_ret
    | rw [itreeS.interp_ret]
    -- Coq: | rewrite interp_tau
    | rw [itreeS.interp_tau]
    -- Coq: | rewrite interp_trigger
    | rw [CRIS.interp_trigger]
    -- Coq: | rewrite interp_bind
    | rw [itreeS.interp_bind]
    -- Coq: | rewrite interp_state_trigger
    | rw [itreeS.interp_state_trigger]
    -- Coq: | rewrite interp_state_bind
    | rw [itreeS.interp_state_bind]
    -- Coq: | rewrite interp_state_tau
    | rw [itreeS.interp_state_tau]
    -- Coq: | rewrite interp_state_ret
    | rw [itreeS.interp_state_ret])

partial def simIredCore : Nat → TacticM Unit
  | 0 => throwError "SimTAC: ITree reduction recursion limit reached"
  | fuel + 1 => do
      evalTactic (← `(tactic|
        all_goals try dsimp only [ITree.on_left, CRIS.impossibleU]))
      if (← getUnsolvedGoals).isEmpty then return
      let saved ← saveState
      try
        evalTactic (← `(tactic| _sim_ired_once))
        simIredCore fuel
      catch _ =>
        -- `hrepeat do 1 ired1` commits the preceding `cbn`, but stops when
        -- no branch of `ired1` applies.
        saved.restore

elab "_sim_ired" : tactic =>
  simIredCore 256

/-- Lean counterpart of `SimTAC.uiter`. -/
macro "uiter" : tactic =>
  `(tactic| (rw [itreeS.unfold_iter]; _sim_ired))

/-- Lean counterpart of `SimTAC.lth`. -/
elab "lth" : tactic => do
  let saved ← saveState
  try
    evalTactic (← `(tactic|
      (rw [List.getElem?_set_self (by
        apply Iris.Std.List.lookup_lt_Some
        assumption)]
       _sim_ired)))
  catch _ =>
    saved.restore
    throwError "NO FORMER RESOLVED CLUES"

/-- Lean counterpart of `SimTAC.th`. -/
macro "th" : tactic =>
  `(tactic| (uiter; lth))

/-- Lean counterpart of `SimTAC.rth`. -/
macro "rth" : tactic =>
  `(tactic| rw [List.set_set])

/-- Lean counterpart of `SimTAC.stept`. -/
macro "stept" : tactic =>
  `(tactic|
    (try pfold
     apply _sim._sim_intro
     apply sim_def.sim_tau_src))

/-- Lean counterpart of `SimTAC.unfold_wrappers`. -/
elab "unfold_wrappers" : tactic => do
  match ← findAnyLookupHyp? with
  -- Coq: | H : _ !! 0 = _ |- _ => unfold ... in H; try rewrite bind_bind in H
  | some (_, H) =>
      evalTactic (← `(tactic|
        (try unfold compile_funbody at $H:ident
         try unfold CRIS.ccallU at $H:ident
         try unfold LModTr.trans at $H:ident
         try rw [itreeS.bind_bind] at $H:ident)))
  | none => throwError "unfold_wrappers: no thread-zero lookup hypothesis"

/-- Lean counterpart of `SimTAC.get_call`. -/
elab "get_call" : tactic => do
  let L ← getSimSemantics
  let L ← Term.exprToSyntax L
  let lookup ← findLookupMatch?
  match lookup with
  -- Coq: | H : ?th !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.direct info) =>
      let H := info.hyp
      let tac ← `(tactic| eapply SimLEM.get_call
          (L := $L:term) (TH := $H:ident))
      applyLookupRule tac info .firstAssumption false .getCall true
  -- Coq: | H : (?th _) !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.applied info) =>
      let H := info.hyp
      let tac ← `(tactic| eapply SimLEM.get_call
          (L := $L:term) (TH := $H:ident))
      applyLookupRule tac info .firstAssumption false .getCall true
  | none => throwError "get_call: no thread-zero lookup hypothesis"

/-- Lean counterpart of `SimTAC.get_fun`. -/
elab "get_fun " f:ident : tactic => do
  match ← findLookupHyp? .direct with
  -- Coq: | H : ?th !! 0 = _ |- _ => rewrite /f /cfunU ... in H
  | some info =>
      let H := info.hyp
      evalTactic (← `(tactic|
        (unfold $f:ident CRIS.cfunU SB.sandbox_body ModTr.trans_fnsem at $H:ident
         dsimp only [SModTr.trans_fnsem, SModTr.HoareFun] at $H:ident
         rw [Any.upcast_downcast] at $H:ident
         dsimp only [CRIS.unwrapU] at $H:ident
         rw [itreeS.bind_ret_l] at $H:ident
         try unfold $f:ident at $H:ident)))
  | none => throwError "get_fun: no thread-zero lookup hypothesis"

/-- Lean counterpart of `SimTAC.get_get`. -/
elab "get_get" : tactic => do
  let L ← getSimSemantics
  let L ← Term.exprToSyntax L
  match ← findLookupMatch? with
  -- Coq: | H : ?th !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.direct info) =>
      let H := info.hyp
      applyLookupRule
        (← `(tactic| eapply SimLEM.get_get
          (L := $L:term) (TH := $H:ident))) info
        .assumptions false .getGet true
  -- Coq: | H : (?th _) !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.applied info) =>
      let H := info.hyp
      applyLookupRule
        (← `(tactic| eapply SimLEM.get_get
          (L := $L:term) (TH := $H:ident))) info
        .assumptions false .getGet true
  | none => throwError "get_get: no thread-zero lookup hypothesis"

/-- Lean counterpart of `SimTAC.get_put`. -/
elab "get_put" : tactic => do
  let L ← getSimSemantics
  let L ← Term.exprToSyntax L
  match ← findLookupMatch? with
  -- Coq: | H : ?th !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.direct info) =>
      let H := info.hyp
      applyLookupRule
        (← `(tactic| eapply SimLEM.get_put
          (L := $L:term) (TH := $H:ident))) info
        .assumptions false .getPut true
  -- Coq: | H : (?th _) !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.applied info) =>
      let H := info.hyp
      applyLookupRule
        (← `(tactic| eapply SimLEM.get_put
          (L := $L:term) (TH := $H:ident))) info
        .assumptions false .getPut true
  | none => throwError "get_put: no thread-zero lookup hypothesis"

/-- Lean counterpart of `SimTAC.get_ret`. -/
elab "get_ret" : tactic => do
  match ← findLookupHyp? .direct with
  -- Coq: | H : ?th !! 0 = _ |- _ => rewrite get_ret in H
  | some info =>
      let H := info.hyp
      evalTactic (← `(tactic| rw [SimLEM.get_ret] at $H:ident))
  | none => throwError "get_ret: no thread-zero lookup hypothesis"

/-- Lean counterpart of `SimTAC.get_tau`. -/
elab "get_tau" : tactic => do
  let L ← getSimSemantics
  let L ← Term.exprToSyntax L
  match ← findLookupMatch? with
  -- Coq: | H : ?th !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.direct info) =>
      applyLookupRule
        (← `(tactic| eapply SimLEM.get_tau (L := $L:term))) info
        .lookupOnly false .none
  -- Coq: | H : (?th _) !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some (.applied info) =>
      applyLookupRule
        (← `(tactic| eapply SimLEM.get_tau (L := $L:term))) info
        .lookupOnly false .none
  | none => throwError "get_tau: no thread-zero lookup hypothesis"

syntax (name := useLemmaSyntax) "use_lemma " term : tactic

/-- Lean counterpart of `SimTAC.use_lemma`. -/
elab_rules : tactic
  | `(tactic| use_lemma $LEM:term) => do
      let L ← getSimSemantics
      let L ← Term.exprToSyntax L
      match ← findLookupMatch? with
      -- Coq: | H : ?th !! 0 = _ |- context [paco4 (_sim ?L')] => ...
      | some (.direct info) =>
          applyLookupRule
            (← `(tactic| eapply ($LEM:term) (L := $L:term))) info
            .solveByElim true .none
      -- Coq: | H : (?th _) !! 0 = _ |- context [paco4 (_sim ?L')] => ...
      | some (.applied info) =>
          applyLookupRule
            (← `(tactic| eapply ($LEM:term) (L := $L:term))) info
            .solveByElim true .none
      | none => throwError "use_lemma: no thread-zero lookup hypothesis"

syntax (name := useNextSyntax) "use_next " term : tactic

/-- Lean counterpart of `SimTAC.use_next`. -/
elab_rules : tactic
  | `(tactic| use_next $LEM:term) => do
      match ← findLookupMatch? with
      -- Coq: | H : ?th !! 0 = _ |- _ => ...
      | some (.direct info) =>
          applyLookupRule (← `(tactic| eapply ($LEM:term))) info
            .solveByElim true .none
      -- Coq: | H : (?th _) !! 0 = _ |- _ => ...
      | some (.applied info) =>
          applyLookupRule (← `(tactic| eapply ($LEM:term))) info
            .solveByElim true .none
      | none => throwError "use_next: no thread-zero lookup hypothesis"

/-- Lean counterpart of `SimTAC.normalize`. -/
elab "normalize" : tactic => do
  match ← findUpcastDowncastHyp? with
  -- Coq: | H : context [(?x↑)↓] |- _ => rewrite Any.upcast_downcast in H
  | some H =>
      evalTactic (← `(tactic| rw [Any.upcast_downcast] at $H:ident))
  | none =>
      match ← findLookupHyp? .direct with
      -- Coq: | H : ?th !! 0 = _ |- _ => revert H; ired; intro H
      | some info =>
          let H := info.hyp
          evalTactic (← `(tactic|
            (revert $H:ident
             _sim_ired
             intro $H:ident)))
      | none => throwError "normalize: no matching hypothesis"

/-- Lean counterpart of `SimTAC.removeUB`. -/
elab "removeUB" : tactic => do
  let L ← getSimSemantics
  let L ← Term.exprToSyntax L
  match ← findLookupHyp? .direct with
  -- Coq: | H : ?th !! 0 = _ |- context [paco4 (_sim ?L')] => ...
  | some info =>
      let H := info.hyp
      evalTactic (← `(tactic|
        (try unfold triggerUB at $H:ident
         try unfold unwrapU at $H:ident
         repeat split at $H:ident
         all_goals try contradiction
         all_goals repeat rw [CRIS.impossibleU_bind] at $H:ident
         all_goals normalize
         all_goals
           try (apply SimLEM.kill_by_ub (L := $L:term) (TH := $H:ident)))))
  | none => throwError "removeUB: no thread-zero lookup hypothesis"

end

end SimTAC

end

end ClightPlus
