/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.LSim.LSim
public import CRIS.Simulations.GSim.GSimAdequacy

@[expose] public section

/-!
# Local simulation adequacy

Lean port of `theories/simulations/lsim/LSimAdequacy.v`.
-/

namespace CRIS

open itreeS
open Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

/- Adequacy - Part 1. (Divided to resolve the dependency issue.) -/

@[rocq_alias b2smj]
def b2smj (b : Bool) : smj :=
  if b then smj_mid else smj_bot

section lemmas

universe g w

variable {«Σ» : Type (g+1)}

private abbrev lsimGSchedRetTy  : Type (g+1) :=
  lstateT.{g} «Σ» × Any.t.{g}

private abbrev lsimGSchedRetRel :
    lsimGSchedRetTy ( «Σ» := «Σ» ) → lsimGSchedRetTy ( «Σ» := «Σ» ) → Prop :=
  fun ret_src ret_tgt => ret_src.2 = ret_tgt.2

private abbrev lsimGSchedTree (ms : LMod.t.{g} «Σ»)
    (my_tid : Nat) (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») :
    Citree.{g} coreE.{g} (lsimGSchedRetTy ( «Σ» := «Σ» )) :=
  LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
    (iterV (LModTr.handle_callE (LMod.prog ms)) (my_tid, itrs))
    st

private theorem handle_callE_ret
    (prog : String → Option (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (tid : Nat) (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (rv : Any.t.{g})
    (LOOKUP : itrs[tid]? = some (Ret rv)) :
    LModTr.handle_callE prog (tid, itrs) =
      itreeV_nvis
        (if tid = 0 then
          Ret (E := lstateE.{g} «Σ» +' coreE.{g}) (R := LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g})
            (Sum.inr rv)
        else
          triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
            (A := LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g})) := by
  unfold LModTr.handle_callE
  simp only [LOOKUP]
  rw [show observe (Ret (E := lmodE.{g} «Σ») (R := Any.t.{g}) rv) =
      itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]

private theorem handle_callE_tau
    (prog : String → Option (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (tid : Nat) (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (itr : Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some (Tau itr)) :
    LModTr.handle_callE prog (tid, itrs) =
      itreeV_nvis
        (Ret (E := lstateE.{g} «Σ» +' coreE.{g})
          (R := LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g})
          (Sum.inl (tid, itrs.set tid itr))) := by
  unfold LModTr.handle_callE
  simp only [LOOKUP]
  rw [show observe (Tau (E := lmodE.{g} «Σ») itr) = itreeF.TauF itr by
    unfold Tau
    rw [observe_go]]

private theorem lsimGSchedTree_ret_zero
    (ms : LMod.t.{g} «Σ») (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») (rv : Any.t.{g})
    (LOOKUP : itrs[0]? = some (Ret rv)) :
    lsimGSchedTree ms 0 itrs st =
      Tau (Ret (E := coreE.{g}) (R := lsimGSchedRetTy ( «Σ» := «Σ» ))
        (st, rv)) := by
  unfold lsimGSchedTree LModTr.interp_stateE
  rw [unfold_iterV (LModTr.handle_callE (LMod.prog ms)) (0, itrs)]
  rw [handle_callE_ret (LMod.prog ms) 0 itrs rv LOOKUP]
  simp [itreeV_itree, itreeS.bind_tau, itreeS.bind_ret_l,
    itreeS.interp_state_tau, itreeS.interp_state_ret]

private theorem lsimGSchedTree_triggerUB_tail
    (k : (LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g}) →
      Citree.{g} (lstateE.{g} «Σ» +' coreE.{g}) (Any.t.{g}))
    (st : lstateT.{g} «Σ») :
    LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
      (ITree.bind
        (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
          (A := LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g})) k)
      st =
    triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» )) := by
  unfold LModTr.interp_stateE
  unfold triggerUB unwrapU impossibleU
  simp only
  have Hraw :
      ITree.bind
        (ITree.bind
          (trigger (E := coreE.{g}) (F := lstateE.{g} «Σ» +' coreE.{g})
            (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
          (fun h => False.elim h.down.down))
        k =
      ITree.bind
        (trigger (E := coreE.{g}) (F := lstateE.{g} «Σ» +' coreE.{g})
          (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
        (fun h => False.elim h.down.down) := by
    rw [itreeS.bind_bind]
    apply congrArg (fun f =>
      ITree.bind
        (trigger (E := coreE.{g}) (F := lstateE.{g} «Σ» +' coreE.{g})
          (EventProp.{g} False) (coreE.Take (EventProp.{g} False))) f)
    funext h
    cases h.down.down
  rw [Hraw]
  unfold trigger
  rw [itreeS.bind_trigger]
  rw [itreeS.interp_state_vis]
  unfold itreeS.case_sum1 LModTr.pure_state
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1
  simp only
  rw [itreeS.bind_bind]
  simp only [itreeS.bind_ret_l]
  unfold ITree.trigger
  rw [itreeS.bind_vis]
  conv_rhs => rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]
  congr
  funext h
  cases h.down.down

private theorem lsimGSchedTree_interp_stateE_triggerUB_tail
    (k : (LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g}) →
      Citree.{g} (lstateE.{g} «Σ» +' coreE.{g}) (Any.t.{g}))
    (st : lstateT.{g} «Σ») :
    LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
      (ITree.bind
        (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
          (A := LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g})) k)
      st =
    triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» )) := by
  exact lsimGSchedTree_triggerUB_tail k st

private theorem lsimGSchedTree_interp_stateE_tau_triggerUB_tail
    (k : (LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g}) →
      Citree.{g} (lstateE.{g} «Σ» +' coreE.{g}) (Any.t.{g}))
    (st : lstateT.{g} «Σ») :
    LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
      (Tau
        (ITree.bind
          (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
            (A := LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g})) k))
      st =
    Tau (triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» ))) := by
  rw [show LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
      (Tau
        (ITree.bind
          (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
            (A := LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g})) k))
      st =
        Tau (LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
          (ITree.bind
            (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
              (A := LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g})) k)
          st) by
    unfold LModTr.interp_stateE
    rw [itreeS.interp_state_tau]]
  rw [lsimGSchedTree_triggerUB_tail]

private theorem lsimGSchedTree_triggerUB_direct
    (st : lstateT.{g} «Σ») :
    LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
      (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
        (A := Any.t.{g}))
      st =
    triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» )) := by
  have H := lsimGSchedTree_triggerUB_tail
    (k := fun _ : LModTr.ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g} =>
      triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
        (A := Any.t.{g})) st
  simpa [triggerUB, unwrapU, impossibleU_bind] using H

private theorem lsimGSchedTree_interp_stateE_tau_triggerUB_direct
    (st : lstateT.{g} «Σ») :
    LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
      (Tau (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
        (A := Any.t.{g})))
      st =
    Tau (triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» ))) := by
  rw [show LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
      (Tau (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
        (A := Any.t.{g})))
      st =
        Tau (LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
          (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
            (A := Any.t.{g}))
          st) by
    unfold LModTr.interp_stateE
    rw [itreeS.interp_state_tau]]
  rw [lsimGSchedTree_triggerUB_direct]

private theorem lsimGSchedTree_ret_succ
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») (rv : Any.t.{g})
    (LOOKUP : itrs[tid.succ]? = some (Ret rv)) :
    lsimGSchedTree ms tid.succ itrs st =
      Tau (triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» ))) := by
  unfold lsimGSchedTree
  rw [unfold_iterV (LModTr.handle_callE (LMod.prog ms)) (tid.succ, itrs)]
  rw [handle_callE_ret (LMod.prog ms) tid.succ itrs rv LOOKUP]
  simp only [Nat.succ_ne_zero, reduceIte, itreeV_itree]
  rw [itreeS.bind_tau]
  rw [lsimGSchedTree_interp_stateE_tau_triggerUB_tail]

private theorem lsimGSchedTree_lookup_none
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ»)
    (LOOKUP : itrs[tid]? = none) :
    lsimGSchedTree ms tid itrs st =
      Tau (triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» ))) := by
  unfold lsimGSchedTree
  rw [unfold_iterV (LModTr.handle_callE (LMod.prog ms)) (tid, itrs)]
  unfold LModTr.handle_callE
  simp only [LOOKUP, itreeV_itree]
  rw [itreeS.bind_tau]
  rw [lsimGSchedTree_interp_stateE_tau_triggerUB_tail]

private theorem lsimGSchedTree_tau
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») (itr : Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some (Tau itr)) :
    lsimGSchedTree ms tid itrs st =
      Tau (lsimGSchedTree ms tid (itrs.set tid itr) st) := by
  unfold lsimGSchedTree
  rw [unfold_iterV (LModTr.handle_callE (LMod.prog ms)) (tid, itrs)]
  rw [handle_callE_tau (LMod.prog ms) tid itrs itr LOOKUP]
  simp only [itreeV_itree, itreeS.bind_tau, itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]

private theorem lsimGSchedTree_core
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») {X : Type (g+1)} (ev : coreE.{g} X)
    (ktr : X → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some
      (ITree.bind
        (trigger (E := coreE.{g}) (F := lmodE.{g} «Σ») X ev) ktr)) :
    lsimGSchedTree ms tid itrs st =
      ITree.bind
        (trigger (E := coreE.{g}) (F := coreE.{g}) X ev)
        (fun x : X =>
          Tau (lsimGSchedTree ms tid (itrs.set tid (ktr x)) st)) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change itrs[tid]? = some (Vis (sum1.inr1 (sum1.inr1 ev))
    (fun x : X => ktr x)) at LOOKUP
  unfold lsimGSchedTree
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  dsimp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.pure_state,
    itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind]
  conv_lhs =>
    rw [itreeS.bind_trigger]
  unfold trigger ITree.trigger
  conv_rhs =>
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]
  rfl

private theorem lsimGSchedTree_supdate
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») {X : Type (g+1)}
    (run : lstateT.{g} «Σ» → lstateT.{g} «Σ» × X)
    (ktr : X → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some
      (ITree.bind
        (trigger (E := lstateE.{g} «Σ») (F := lmodE.{g} «Σ») X
          (lstateE.SUpdate run)) ktr)) :
    lsimGSchedTree ms tid itrs st =
      Tau (lsimGSchedTree ms tid
        (itrs.set tid (ktr (run st).2)) (run st).1) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change itrs[tid]? = some (Vis (sum1.inr1 (sum1.inl1 (lstateE.SUpdate run)))
    (fun x : X => ktr x)) at LOOKUP
  unfold lsimGSchedTree
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.handle_stateE,
    itreeS.bind_vis, itreeS.bind_ret_l]
  rfl

private theorem lsimGSchedTree_call_some
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») (fn : String) (arg : Any.t.{g})
    (k : Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (bd : Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some (lsim_call_src (fn := fn) (varg := arg) k))
    (FIND : PartialMap.get? (LMod.fnsems ms) (fname.funid fn) = some bd) :
    lsimGSchedTree ms tid itrs st =
      Tau (lsimGSchedTree ms tid
        (itrs.set tid (ITree.bind (bd arg) (fun x => Tau (k x)))) st) := by
  unfold lsim_call_src trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change itrs[tid]? = some (Vis (sum1.inl1 (callE.Call fn arg))
    (fun x : Any.t.{g} => k x)) at LOOKUP
  unfold lsimGSchedTree
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold LMod.prog
  rw [FIND]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [unwrapU, itreeS.interp_state_tau, itreeS.bind_ret_l]
  rfl

private theorem lsimGSchedTree_call_none
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») (fn : String) (arg : Any.t.{g})
    (k : Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some (lsim_call_src (fn := fn) (varg := arg) k))
    (FIND : PartialMap.get? (LMod.fnsems ms) (fname.funid fn) = none) :
    lsimGSchedTree ms tid itrs st =
      Tau (triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» ))) := by
  unfold lsim_call_src trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change itrs[tid]? = some (Vis (sum1.inl1 (callE.Call fn arg))
    (fun x : Any.t.{g} => k x)) at LOOKUP
  unfold lsimGSchedTree
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold LMod.prog
  rw [FIND]
  simp [itreeV_itree, unwrapU, itreeS.bind_tau, impossibleU_bind]
  change LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
      (Tau (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
        (A := Any.t.{g}))) st =
    Tau (triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» )))
  rw [lsimGSchedTree_interp_stateE_tau_triggerUB_direct]

private theorem lsimGSchedTree_spawn_some
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») (fn : String) (arg : Any.t.{g})
    (k : Nat → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (bd : Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some (lsim_spawn_src (fn := fn) (varg := arg) k))
    (FIND : PartialMap.get? (LMod.fnsems ms) (fname.funid fn) = some bd) :
    lsimGSchedTree ms tid itrs st =
      Tau (lsimGSchedTree ms tid ((itrs.set tid (k itrs.length)) ++ [bd arg]) st) := by
  unfold lsim_spawn_src trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change itrs[tid]? = some (Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g} => k x.down)) at LOOKUP
  unfold lsimGSchedTree
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold LMod.prog
  rw [FIND]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [unwrapU, itreeS.interp_state_tau, itreeS.bind_ret_l]
  rfl

private theorem lsimGSchedTree_spawn_none
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») (fn : String) (arg : Any.t.{g})
    (k : Nat → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some (lsim_spawn_src (fn := fn) (varg := arg) k))
    (FIND : PartialMap.get? (LMod.fnsems ms) (fname.funid fn) = none) :
    lsimGSchedTree ms tid itrs st =
      Tau (triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» ))) := by
  unfold lsim_spawn_src trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change itrs[tid]? = some (Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g} => k x.down)) at LOOKUP
  unfold lsimGSchedTree
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold LMod.prog
  rw [FIND]
  simp [itreeV_itree, unwrapU, itreeS.bind_tau, impossibleU_bind]
  change LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
      (Tau (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g})
        (A := Any.t.{g}))) st =
    Tau (triggerUB (E := coreE.{g}) (A := lsimGSchedRetTy ( «Σ» := «Σ» )))
  rw [lsimGSchedTree_interp_stateE_tau_triggerUB_direct]

private theorem lsimGSchedTree_yield
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ») (tid' : Nat)
    (k : Unit → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some (lsim_yield_src (tid := tid') k)) :
    lsimGSchedTree ms tid itrs st =
      Tau (lsimGSchedTree ms tid' (itrs.set tid (k ())) st) := by
  unfold lsim_yield_src trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change itrs[tid]? = some (Vis (sum1.inl1 (callE.Yield tid'))
    (fun _ : EventUnit.{g} => k ())) at LOOKUP
  unfold lsimGSchedTree
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rfl

private theorem lsimGSchedTree_gettid
    (ms : LMod.t.{g} «Σ») (tid : Nat)
    (itrs : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st : lstateT.{g} «Σ»)
    (k : Nat → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (LOOKUP : itrs[tid]? = some (lsim_gettid_src k)) :
    lsimGSchedTree ms tid itrs st =
      Tau (lsimGSchedTree ms tid (itrs.set tid (k tid)) st) := by
  unfold lsim_gettid_src trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change itrs[tid]? = some (Vis (sum1.inl1 callE.GetTid)
    (fun x : EventNat.{g} => k x.down)) at LOOKUP
  unfold lsimGSchedTree
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rfl

universe r s rs rt ss st


private theorem gsim_triggerUB_src_any
    {R_src : Type (g+1)} {R_tgt : Type (g+1)} (RR : R_src → R_tgt → Prop)
    (ps pt : smj) (itr_tgt : Citree.{g} coreE.{g} R_tgt) :
    @gsim.{g} R_src R_tgt RR ps pt
      (triggerUB (E := coreE.{g}) (A := R_src)) itr_tgt := by
  ginit
  gstep
  unfold triggerUB unwrapU impossibleU
  apply _gsim.gsim_takeL (ps0 := ps)
  intro x
  cases x.down.down

private theorem itree_map_lsim_call_src
    {R : Type r} {S : Type s} (f : R → S) (fn : String) (varg : Any.t.{g})
    (k : Any.t.{g} → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_call_src (fn := fn) (varg := varg) k) =
      lsim_call_src (fn := fn) (varg := varg)
        (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_call_src, itreeS.bind_bind]

private theorem itree_map_lsim_call_tgt
    {R : Type r} {S : Type s} (f : R → S) (fn : String) (varg : Any.t.{g})
    (k : Any.t.{g} → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_call_tgt (fn := fn) (varg := varg) k) =
      lsim_call_tgt (fn := fn) (varg := varg)
        (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_call_tgt, itreeS.bind_bind]

private theorem itree_map_lsim_io_src
    {R : Type r} {S : Type s} (f : R → S) (O I : Type (g+1))
    (fn : String) (varg : O) (k : I → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_io_src (O := O) (I := I) (fn := fn)
        (varg := varg) k) =
      lsim_io_src (O := O) (I := I) (fn := fn) (varg := varg)
        (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_io_src, itreeS.bind_bind]

private theorem itree_map_lsim_io_tgt
    {R : Type r} {S : Type s} (f : R → S) (O I : Type (g+1))
    (fn : String) (varg : O) (k : I → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_io_tgt (O := O) (I := I) (fn := fn)
        (varg := varg) k) =
      lsim_io_tgt (O := O) (I := I) (fn := fn) (varg := varg)
        (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_io_tgt, itreeS.bind_bind]

private theorem itree_map_lsim_choose_src
    {R : Type r} {S : Type s} (f : R → S) {X : Type (g+1)}
    (k : X → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_choose_src (X := X) k) =
      lsim_choose_src (X := X) (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_choose_src, itreeS.bind_bind]

private theorem itree_map_lsim_choose_tgt
    {R : Type r} {S : Type s} (f : R → S) {X : Type (g+1)}
    (k : X → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_choose_tgt (X := X) k) =
      lsim_choose_tgt (X := X) (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_choose_tgt, itreeS.bind_bind]

private theorem itree_map_lsim_take_src
    {R : Type r} {S : Type s} (f : R → S) {X : Type (g+1)}
    (k : X → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_take_src (X := X) k) =
      lsim_take_src (X := X) (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_take_src, itreeS.bind_bind]

private theorem itree_map_lsim_take_tgt
    {R : Type r} {S : Type s} (f : R → S) {X : Type (g+1)}
    (k : X → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_take_tgt (X := X) k) =
      lsim_take_tgt (X := X) (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_take_tgt, itreeS.bind_bind]

private theorem itree_map_lsim_supdate_src
    {R : Type r} {S : Type s} (f : R → S) {X : Type (g+1)}
    (run : lstateT.{g} «Σ» → lstateT.{g} «Σ» × X)
    (k : X → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_supdate_src (X := X) run k) =
      lsim_supdate_src (X := X) run (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_supdate_src, itreeS.bind_bind]

private theorem itree_map_lsim_supdate_tgt
    {R : Type r} {S : Type s} (f : R → S) {X : Type (g+1)}
    (run : lstateT.{g} «Σ» → lstateT.{g} «Σ» × X)
    (k : X → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_supdate_tgt (X := X) run k) =
      lsim_supdate_tgt (X := X) run (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_supdate_tgt, itreeS.bind_bind]

private theorem itree_map_lsim_spawn_src
    {R : Type r} {S : Type s} (f : R → S) (fn : String) (varg : Any.t.{g})
    (k : Nat → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_spawn_src (fn := fn) (varg := varg) k) =
      lsim_spawn_src (fn := fn) (varg := varg)
        (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_spawn_src, itreeS.bind_bind]

private theorem itree_map_lsim_spawn_tgt
    {R : Type r} {S : Type s} (f : R → S) (fn : String) (varg : Any.t.{g})
    (k : Nat → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_spawn_tgt (fn := fn) (varg := varg) k) =
      lsim_spawn_tgt (fn := fn) (varg := varg)
        (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_spawn_tgt, itreeS.bind_bind]

private theorem itree_map_lsim_yield_src
    {R : Type r} {S : Type s} (f : R → S) (tid : Nat)
    (k : Unit → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_yield_src (tid := tid) k) =
      lsim_yield_src (tid := tid) (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_yield_src, itreeS.bind_bind]

private theorem itree_map_lsim_yield_tgt
    {R : Type r} {S : Type s} (f : R → S) (tid : Nat)
    (k : Unit → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_yield_tgt (tid := tid) k) =
      lsim_yield_tgt (tid := tid) (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_yield_tgt, itreeS.bind_bind]

private theorem itree_map_lsim_gettid_src
    {R : Type r} {S : Type s} (f : R → S)
    (k : Nat → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_gettid_src k) =
      lsim_gettid_src (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_gettid_src, itreeS.bind_bind]

private theorem itree_map_lsim_gettid_tgt
    {R : Type r} {S : Type s} (f : R → S)
    (k : Nat → itree (lmodE.{g} «Σ») R) :
    ITree.map f (lsim_gettid_tgt k) =
      lsim_gettid_tgt (fun x => ITree.map f (k x)) := by
  simp [ITree.map, lsim_gettid_tgt, itreeS.bind_bind]

private theorem itree_map_lsim_body_bind
    {R : Type r} {S : Type s} (fmap : R → S) (bd : (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
    (varg : Any.t.{g}) (k : Any.t.{g} → itree (lmodE.{g} «Σ») R) :
    ITree.map fmap (ITree.bind (bd varg) (fun x => Tau (k x))) =
      ITree.bind (bd varg) (fun x => Tau (ITree.map fmap (k x))) := by
  simp [ITree.map, itreeS.bind_bind, itreeS.bind_tau]

private theorem lsim_map_ret
    (fl_src : GMap fname ((Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g})))
    (fl_tgt : GMap fname ((Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g})))
    (lw : LWorld.{g,w} «Σ») (my_tid : Nat)
    {R_src : Type rs} {R_tgt : Type rt} {S_src : Type ss} {S_tgt : Type st}
    (map_src : R_src → S_src) (map_tgt : R_tgt → S_tgt)
    (RR : List lw.world → lstateT.{g} «Σ» → lstateT.{g} «Σ» → R_src → R_tgt → Prop)
    (SS : List lw.world → lstateT.{g} «Σ» → lstateT.{g} «Σ» → S_src → S_tgt → Prop)
    (HSS : ∀ w st_src st_tgt x y, RR w st_src st_tgt x y →
      SS w st_src st_tgt (map_src x) (map_tgt y))
    (ps pt : Bool) (w0 : List lw.world)
    (st_src st_tgt : lstateT.{g} «Σ»)
    (i_src : itree (lmodE.{g} «Σ») R_src)
    (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
    (H : paco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      Bot8 R_src R_tgt RR ps pt w0 (st_src, i_src) (st_tgt, i_tgt)) :
    paco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      Bot8 S_src S_tgt SS ps pt w0
      (st_src, ITree.map map_src i_src) (st_tgt, ITree.map map_tgt i_tgt) := by
  let gf_old : lsim_rel.{g,w,rs,rt} «Σ» lw.world →
      lsim_rel.{g,w,rs,rt} «Σ» lw.world :=
    fun r R_src R_tgt RR => _lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid) r RR
  let gf_new : lsim_rel.{g,w,ss,st} «Σ» lw.world →
      lsim_rel.{g,w,ss,st} «Σ» lw.world :=
    fun r S_src S_tgt SS => _lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid) r SS
  let lift_src (sti : lsim_state.{g} «Σ» R_src) :
      lsim_state.{g} «Σ» S_src :=
    (sti.1, ITree.map map_src sti.2)
  let lift_tgt (sti : lsim_state.{g} «Σ» R_tgt) :
      lsim_state.{g} «Σ» S_tgt :=
    (sti.1, ITree.map map_tgt sti.2)
  let seed : lsim_rel.{g,w,ss,st} «Σ» lw.world :=
    fun S_src0 S_tgt0 SS0 ps0 pt0 wcur src_up tgt_up =>
      ∃ hS : HEq S_src0 S_src,
      ∃ hT : HEq S_tgt0 S_tgt,
      ∃ hSS : HEq SS0 SS,
      ∃ src0 : lsim_state.{g} «Σ» R_src,
      ∃ tgt0 : lsim_state.{g} «Σ» R_tgt,
        HEq src_up (lift_src src0) ∧ HEq tgt_up (lift_tgt tgt0) ∧
          paco8 gf_old Bot8 R_src R_tgt RR ps0 pt0 wcur src0 tgt0
  refine paco8_acc gf_new seed Bot8 ?_ S_src S_tgt SS ps pt w0
    (lift_src (st_src, i_src)) (lift_tgt (st_tgt, i_tgt)) ?_
  · intro rr _ CIH S_src0 S_tgt0 SS0 ps0 pt0 wcur src_up tgt_up hseed
    rcases hseed with ⟨hS, hT, hSS, src0, tgt0, hsrc, htgt, hpaco⟩
    cases hS
    cases hT
    cases hSS
    cases hsrc
    cases htgt
    have hstep_old : gf_old (upaco8 gf_old Bot8) R_src R_tgt RR ps0 pt0 wcur src0 tgt0 :=
      paco8_unfold gf_old
        (lsim_mon (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid))
        Bot8 R_src R_tgt RR ps0 pt0 wcur src0 tgt0 hpaco
    apply paco8_fold
    let P : lsim_rel5.{g} «Σ» lw.world R_src R_tgt :=
      fun ps1 pt1 w1 src1 tgt1 =>
        _lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
          (lw := lw) (my_tid := my_tid)
          (upaco8 gf_new rr) SS ps1 pt1 w1 (lift_src src1) (lift_tgt tgt1)
    refine lsim_tarski (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid)
      (lsim := upaco8 gf_old Bot8) RR P ?_ ps0 pt0 wcur src0 tgt0 hstep_old
    intro ps1 pt1 w1 src1 tgt1 hdef
    cases hdef with
    | lsim_ret ps1 pt1 w1 w2 st_src1 st_tgt1 v_src v_tgt WLE «RET» =>
        dsimp [P, lift_src, lift_tgt]
        rw [itreeS.map_ret, itreeS.map_ret]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_ret (w0 := w2)
        · exact WLE
        · exact HSS w2 st_src1 st_tgt1 v_src v_tgt «RET»
    | lsim_call ps1 pt1 w1 w2 st_src1 st_tgt1 fn varg k_src k_tgt WLE WF K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_call_src, itree_map_lsim_call_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_call (w0 := w2)
        · exact WLE
        · exact WF
        · intro w3 vret st_src2 st_tgt2 hmine hwf
          exact K w3 vret st_src2 st_tgt2 hmine hwf
    | lsim_io ps1 pt1 w1 st_src1 st_tgt1 O I fn varg k_src k_tgt K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_io_src, itree_map_lsim_io_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_io
        intro vret
        exact K vret
    | lsim_inline_src ps1 pt1 w1 st_src1 st_tgt1 f fn varg k_src i_tgt FUN K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_call_src]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_inline_src (f := f)
        · exact FUN
        · simpa [P, lift_src, lift_tgt, itree_map_lsim_body_bind] using K
    | lsim_inline_tgt ps1 pt1 w1 st_src1 st_tgt1 f fn varg i_src k_tgt FUN K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_call_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_inline_tgt (f := f)
        · exact FUN
        · simpa [P, lift_src, lift_tgt, itree_map_lsim_body_bind] using K
    | lsim_tau_src ps1 pt1 w1 st_src1 st_tgt1 i_src i_tgt K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itreeS.map_tau]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_tau_src
        exact K
    | lsim_tau_tgt ps1 pt1 w1 st_src1 st_tgt1 i_src i_tgt K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itreeS.map_tau]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_tau_tgt
        exact K
    | lsim_choose_src ps1 pt1 w1 st_src1 st_tgt1 X x k_src i_tgt K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_choose_src]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_choose_src (x := x)
        exact K
    | lsim_choose_tgt ps1 pt1 w1 st_src1 st_tgt1 X i_src k_tgt K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_choose_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_choose_tgt
        intro x
        exact K x
    | lsim_take_src ps1 pt1 w1 st_src1 st_tgt1 X k_src i_tgt K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_take_src]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_take_src
        intro x
        exact K x
    | lsim_take_tgt ps1 pt1 w1 st_src1 st_tgt1 X x i_src k_tgt K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_take_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_take_tgt (x := x)
        exact K
    | lsim_supdate_src ps1 pt1 w1 st_src1 st_tgt1 X k_src i_tgt run K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_supdate_src]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_supdate_src (run := run)
        exact K
    | lsim_supdate_tgt ps1 pt1 w1 st_src1 st_tgt1 X i_src k_tgt run K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_supdate_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_supdate_tgt (run := run)
        exact K
    | lsim_spawn ps1 pt1 w1 st_src1 st_tgt1 fn varg k_src k_tgt K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_spawn_src, itree_map_lsim_spawn_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_spawn
        intro tid
        exact K tid
    | lsim_yield ps1 pt1 w1 w2 st_src1 st_tgt1 tid k_src k_tgt WLE WF K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_yield_src, itree_map_lsim_yield_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_yield (w0 := w2)
        · exact WLE
        · exact WF
        · intro w3 st_src2 st_tgt2 hmine hwf
          exact K w3 st_src2 st_tgt2 hmine hwf
    | lsim_gettid ps1 pt1 w1 st_src1 st_tgt1 k_src k_tgt K =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_gettid_src, itree_map_lsim_gettid_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_gettid
        intro tid
        exact K tid
    | lsim_call_none ps1 pt1 w1 st_src1 st_tgt1 fn varg k_src i_tgt FUN =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_call_src]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_call_none
        exact FUN
    | lsim_spawn_none ps1 pt1 w1 st_src1 st_tgt1 fn varg k_src i_tgt FUN =>
        dsimp [P, lift_src, lift_tgt]
        rw [itree_map_lsim_spawn_src]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_spawn_none
        exact FUN
    | lsim_progress w1 w2 st_src1 st_tgt1 i_src i_tgt WLE SIM0 =>
        dsimp [P, lift_src, lift_tgt]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_progress (w0 := w2)
        · exact WLE
        · cases SIM0 with
          | inl hp =>
              exact Or.inr (CIH S_src S_tgt SS false false w2
                (lift_src (st_src1, i_src)) (lift_tgt (st_tgt1, i_tgt))
                ⟨HEq.rfl, HEq.rfl, HEq.rfl, (st_src1, i_src), (st_tgt1, i_tgt),
                  HEq.rfl, HEq.rfl, hp⟩)
          | inr hbot =>
              exact False.elim hbot
  · exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, (st_src, i_src), (st_tgt, i_tgt),
      HEq.rfl, HEq.rfl, H⟩

private abbrev lsimRawFinalRel (lw : LWorld.{g,w} «Σ») (my_tid : Nat)
    (RR : List lw.world → lstateT.{g} «Σ» × lstateT.{g} «Σ» → Prop)
    (w0 : List lw.world) :
    List lw.world → lstateT.{g} «Σ» → lstateT.{g} «Σ» →
      Any.t.{g} → Any.t.{g} → Prop :=
  fun w1 st_src st_tgt ret_src ret_tgt =>
    final_rel (lw := lw) (my_tid := my_tid)
      RR w0 w1 st_src st_tgt ret_src ret_tgt

private theorem lsim_to_raw_paco
    (fl_src : GMap fname ((Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g})))
    (fl_tgt : GMap fname ((Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g})))
    (lw : LWorld.{g,w} «Σ») (my_tid : Nat)
    (RR : List lw.world → lstateT.{g} «Σ» × lstateT.{g} «Σ» → Prop)
    (wany : List lw.world) (ps pt : Bool) (wcur : List lw.world)
    (st_src st_tgt : lstateT.{g} «Σ»)
    (itr_src : Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (itr_tgt : Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))
    (SIM : lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
      (lw := lw) (my_tid := my_tid)
      RR wany ps pt wcur
      (st_src, itr_src)
      (st_tgt, itr_tgt)) :
    paco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (lw := lw) (my_tid := my_tid))
      Bot8 (Any.t.{g}) (Any.t.{g})
      (lsimRawFinalRel lw my_tid RR wany)
      ps pt wcur (st_src, itr_src) (st_tgt, itr_tgt) := by
  simpa [lsim, lsimRawFinalRel] using SIM

private theorem lsim_body_bind_direct
    (bd : (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
    (arg : Any.t.{g}) (k : Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})) :
    ITree.bind ((bd) arg)
        (fun x : Any.t.{g} => Tau (k x)) =
      ITree.bind (bd arg) (fun x => Tau (k x)) := by
  rfl

private def lsimGSchedRel
    (ms_src : LMod.t.{g} «Σ») (ms_tgt : LMod.t.{g} «Σ»)
    (lw : LWorld.{g,w} «Σ»)
    (MSIM : lsim_lmod ms_src ms_tgt lw) : GSimRel.{g} :=
  fun R_src R_tgt RR psG ptG itr_src itr_tgt =>
    ∃ hRsrc : R_src = lsimGSchedRetTy ( «Σ» := «Σ» ),
    ∃ hRtgt : R_tgt = lsimGSchedRetTy ( «Σ» := «Σ» ),
    HEq RR (lsimGSchedRetRel ( «Σ» := «Σ» )) ∧
    ∃ (w : List lw.world) (ps pt : Bool) (my_tid : Nat)
      (itrs_src : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
      (itrs_tgt : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
      (st_src st_tgt : lstateT.{g} «Σ»),
      psG = b2smj ps ∧ ptG = b2smj pt ∧
      HEq itr_src (lsimGSchedTree ms_src my_tid itrs_src st_src) ∧
      HEq itr_tgt (lsimGSchedTree ms_tgt my_tid itrs_tgt st_tgt) ∧
      w.length = itrs_src.length ∧ w.length = itrs_tgt.length ∧ my_tid < w.length ∧
      (∀ tid ps0 pt0 itr_src itr_tgt w0 st_src0 st_tgt0,
        itrs_src[tid]? = some itr_src →
        itrs_tgt[tid]? = some itr_tgt →
        tid < w0.length →
        (if tid = my_tid then ps0 = ps ∧ pt0 = pt else ps0 = true ∧ pt0 = true) →
        (if tid = my_tid then w0 = w else le_mine lw tid w w0) →
        (if tid = my_tid then st_src0 = st_src ∧ st_tgt0 = st_tgt
          else lw.wf w0 (st_src0, st_tgt0)) →
        ∃ wany,
          paco8 (_lsim
              (fl_src := LMod.fnsems ms_src)
              (fl_tgt := LMod.fnsems ms_tgt)
              (lw := lw) (my_tid := tid))
            Bot8 (Any.t.{g}) (Any.t.{g})
            (lsimRawFinalRel lw tid top2 wany)
            ps0 pt0 w0 (st_src0, itr_src) (st_tgt0, itr_tgt))

set_option maxHeartbeats 4000000 in
@[rocq_alias lsim_gsim]
theorem lsim_gsim
    (ms_src : LMod.t.{g} «Σ») (ms_tgt : LMod.t.{g} «Σ»)
    (lw : LWorld.{g,w} «Σ»)
    (MSIM : lsim_lmod ms_src ms_tgt lw)
    (w : List lw.world) (ps pt : Bool) (my_tid : Nat)
    (itrs_src : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (itrs_tgt : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
    (st_src st_tgt : lstateT.{g} «Σ»)
    (EQS : w.length = itrs_src.length)
    (EQT : w.length = itrs_tgt.length)
    (WLEN : my_tid < w.length)
    (SIM : ∀ tid ps0 pt0 itr_src itr_tgt w0 st_src0 st_tgt0,
      itrs_src[tid]? = some itr_src →
      itrs_tgt[tid]? = some itr_tgt →
      tid < w0.length →
      (if tid = my_tid then ps0 = ps ∧ pt0 = pt else ps0 = true ∧ pt0 = true) →
      (if tid = my_tid then w0 = w else le_mine lw tid w w0) →
      (if tid = my_tid then st_src0 = st_src ∧ st_tgt0 = st_tgt
        else lw.wf w0 (st_src0, st_tgt0)) →
      ∃ wany,
        lsim (fl_src := LMod.fnsems ms_src)
          (fl_tgt := LMod.fnsems ms_tgt)
          (lw := lw) (my_tid := tid)
          top2 wany ps0 pt0 w0
          (st_src0, itr_src)
          (st_tgt0, itr_tgt)) :
    @gsim.{g}
      (lstateT.{g} «Σ» × Any.t.{g})
      (lstateT.{g} «Σ» × Any.t.{g})
      (fun ret_src ret_tgt => ret_src.2 = ret_tgt.2)
      (b2smj ps) (b2smj pt)
      (LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
        (iterV (LModTr.handle_callE (LMod.prog ms_src)) (my_tid, itrs_src))
        st_src)
      (LModTr.interp_stateE (E := coreE.{g}) (Any.t.{g})
        (iterV (LModTr.handle_callE (LMod.prog ms_tgt)) (my_tid, itrs_tgt))
        st_tgt) := by
  ginit
  gcofix CIH with rr
  case a.l =>
    exact lsimGSchedRel ms_src ms_tgt lw MSIM
  case a.a =>
    refine ⟨rfl, rfl, HEq.rfl, w, ps, pt, my_tid, itrs_src, itrs_tgt, st_src, st_tgt,
      rfl, rfl, HEq.rfl, HEq.rfl, EQS, EQT, WLEN, ?_⟩
    intro tid ps0 pt0 itr_src itr_tgt w0 st_src0 st_tgt0 LKS LKT hlt hflag hwle hwf
    rcases SIM tid ps0 pt0 itr_src itr_tgt w0 st_src0 st_tgt0
        LKS LKT hlt hflag hwle hwf with ⟨wany, Hsim⟩
    exact ⟨wany, lsim_to_raw_paco
      (fl_src := LMod.fnsems ms_src)
      (fl_tgt := LMod.fnsems ms_tgt)
      (lw := lw)
      (my_tid := tid) (RR := top2) (wany := wany)
      (ps := ps0) (pt := pt0) (wcur := w0)
      (st_src := st_src0) (st_tgt := st_tgt0)
      (itr_src := itr_src) (itr_tgt := itr_tgt) Hsim⟩
  case a.obg =>
    intro R_src R_tgt RR psG ptG itr_src0 itr_tgt0 Hrel
    rcases Hrel with ⟨hRsrc, hRtgt, hRR, w, ps, pt, my_tid, itrs_src, itrs_tgt,
      st_src, st_tgt, hps, hpt, hitr_src, hitr_tgt, EQS, EQT, WLEN, SIM⟩
    cases hRsrc
    cases hRtgt
    cases hRR
    subst hps
    subst hpt
    cases hitr_src
    cases hitr_tgt
    cases LKS : itrs_src[my_tid]? with
    | none =>
        exfalso
        have Hge := Iris.Std.List.lookup_ge_None_1 LKS
        omega
    | some itr_src_cur =>
        cases LKT : itrs_tgt[my_tid]? with
        | none =>
            exfalso
            have Hge := Iris.Std.List.lookup_ge_None_1 LKT
            omega
        | some itr_tgt_cur =>
            rcases SIM my_tid ps pt itr_src_cur itr_tgt_cur w st_src st_tgt
                LKS LKT WLEN (by simp) (by simp) (by simp) with ⟨wany, Hlsim⟩
            let RR :
                List lw.world → lstateT.{g} «Σ» → lstateT.{g} «Σ» →
                  Any.t.{g} → Any.t.{g} → Prop :=
              lsimRawFinalRel lw my_tid
                (top2 : List lw.world → lstateT.{g} «Σ» × lstateT.{g} «Σ» → Prop)
                wany
            let P : lsim_rel5.{g} «Σ» lw.world
                (Any.t.{g}) (Any.t.{g}) :=
              fun ps0 pt0 w0 src tgt =>
                ∀ (itrs_src0 : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g})))
                  (itrs_tgt0 : List (Citree.{g} (lmodE.{g} «Σ») (Any.t.{g}))),
                  itrs_src0[my_tid]? = some src.2 →
                  itrs_tgt0[my_tid]? = some tgt.2 →
                  w0.length = itrs_src0.length →
                  w0.length = itrs_tgt0.length →
                  my_tid < w0.length →
                  (∀ tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1,
                    itrs_src0[tid]? = some itr_src →
                    itrs_tgt0[tid]? = some itr_tgt →
                    tid < w1.length →
                    (if tid = my_tid then ps1 = ps0 ∧ pt1 = pt0
                      else ps1 = true ∧ pt1 = true) →
                    (if tid = my_tid then w1 = w0 else le_mine lw tid w0 w1) →
                    (if tid = my_tid then st_src1 = src.1 ∧ st_tgt1 = tgt.1
                      else lw.wf w1 (st_src1, st_tgt1)) →
                    ∃ wany',
                      paco8 (_lsim
                          (fl_src := LMod.fnsems ms_src)
                          (fl_tgt := LMod.fnsems ms_tgt)
                          (lw := lw) (my_tid := tid))
                        Bot8 (Any.t.{g}) (Any.t.{g})
                        (lsimRawFinalRel lw tid top2 wany')
                        ps1 pt1 w1 (st_src1, itr_src) (st_tgt1, itr_tgt)) →
                  gpaco7 _gsim (cpn7 _gsim) Bot7 rr
                    (lsimGSchedRetTy ( «Σ» := «Σ» )) (lsimGSchedRetTy ( «Σ» := «Σ» ))
                    (lsimGSchedRetRel ( «Σ» := «Σ» )) (b2smj ps0) (b2smj pt0)
                    (lsimGSchedTree ms_src my_tid itrs_src0 src.1)
                    (lsimGSchedTree ms_tgt my_tid itrs_tgt0 tgt.1)
            have Hind :
                paco8 (_lsim
                    (fl_src := LMod.fnsems ms_src)
                    (fl_tgt := LMod.fnsems ms_tgt)
                    (lw := lw) (my_tid := my_tid))
                  Bot8 (Any.t.{g}) (Any.t.{g}) RR <5= P := by
              refine lsim_ind
                (fl_src := LMod.fnsems ms_src)
                (fl_tgt := LMod.fnsems ms_tgt)
                (lw := lw) (my_tid := my_tid)
                RR P ?_
              intro ps0 pt0 w0 src tgt PR itrs_src0 itrs_tgt0 LKS0 LKT0 EQS0 EQT0 WLEN0 SIM0
              cases PR with
              | lsim_ret ps0 pt0 w0 w1 st_src0 st_tgt0 v_src v_tgt WLE «RET» =>
                  simp at LKS0 LKT0
                  cases my_tid with
                  | zero =>
                      rw [lsimGSchedTree_ret_zero ms_src itrs_src0 st_src0 v_src LKS0]
                      rw [lsimGSchedTree_ret_zero ms_tgt itrs_tgt0 st_tgt0 v_tgt LKT0]
                      gstep
                      apply _gsim.gsim_tauL (ps0 := b2smj ps0)
                      apply _gsim.gsim_tauR (pt0 := b2smj pt0)
                      apply _gsim.gsim_ret
                      rcases «RET» with ⟨_, _, Hret⟩
                      exact Hret
                  | succ tid =>
                      rw [lsimGSchedTree_ret_succ ms_src tid itrs_src0 st_src0 v_src LKS0]
                      gstep
                      apply _gsim.gsim_tauL (ps0 := b2smj ps0)
                      unfold triggerUB unwrapU impossibleU
                      apply _gsim.gsim_takeL (ps0 := b2smj ps0)
                      intro x
                      cases x.down.down
              | lsim_call ps0 pt0 w0 w1 st_src0 st_tgt0 fn varg k_src k_tgt WLE WF K =>
                  simp at LKS0 LKT0
                  cases hfind_src : PartialMap.get? (LMod.fnsems ms_src) (fname.funid fn) with
                  | none =>
                      rw [lsimGSchedTree_call_none ms_src my_tid itrs_src0 st_src0
                        fn varg k_src LKS0 hfind_src]
                      guclo gsim_indC_spec
                      apply gsim_def.gsim_tauL (ps0 := smj_top)
                      gstep
                      unfold triggerUB unwrapU impossibleU
                      apply _gsim.gsim_takeL (ps0 := smj_top)
                      intro x
                      exfalso
                      exact False.elim x.down.down
                  | some f_src =>
                      rcases MSIM.sim_fnsems (fname.funid fn) f_src hfind_src with
                        ⟨f_tgt, hfind_tgt, Hfsem⟩
                      rw [lsimGSchedTree_call_some ms_src my_tid itrs_src0 st_src0
                        fn varg k_src f_src LKS0 hfind_src]
                      rw [lsimGSchedTree_call_some ms_tgt my_tid itrs_tgt0 st_tgt0
                        fn varg k_tgt f_tgt LKT0 hfind_tgt]
                      guclo gsim_indC_spec
                      apply gsim_def.gsim_tauL (ps0 := smj_top)
                      guclo gsim_indC_spec
                      apply gsim_def.gsim_tauR (pt0 := smj_top)
                      gstep
                      apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                      · gbase
                        apply CIH
                        refine ⟨rfl, rfl, HEq.rfl, w1, true, true, my_tid,
                          itrs_src0.set my_tid
                            (ITree.bind (f_src varg) (fun x => Tau (k_src x))),
                          itrs_tgt0.set my_tid
                            (ITree.bind (f_tgt varg) (fun x => Tau (k_tgt x))),
                          st_src0, st_tgt0, rfl, rfl, HEq.rfl, HEq.rfl,
                          ?_, ?_, ?_, ?_⟩
                        · simp [List.length_set]
                          rcases WLE with ⟨hlen, _⟩
                          omega
                        · simp [List.length_set]
                          rcases WLE with ⟨hlen, _⟩
                          omega
                        · rcases WLE with ⟨hlen, _⟩
                          omega
                        · intro tid0 ps1 pt1 itr_src itr_tgt w2 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                          by_cases htid : tid0 = my_tid
                          · subst tid0
                            have INS_eq :
                                itr_src =
                                  ITree.bind (f_src varg) (fun x => Tau (k_src x)) := by
                              have hset := List.getElem?_set_self
                                ((List.getElem?_eq_some_iff.mp LKS0).1)
                                (a := ITree.bind (f_src varg)
                                  (fun x => Tau (k_src x)))
                              rw [hset] at INS
                              cases INS
                              rfl
                            have INT_eq :
                                itr_tgt =
                                  ITree.bind (f_tgt varg) (fun x => Tau (k_tgt x)) := by
                              have hset := List.getElem?_set_self
                                ((List.getElem?_eq_some_iff.mp LKT0).1)
                                (a := ITree.bind (f_tgt varg)
                                  (fun x => Tau (k_tgt x)))
                              rw [hset] at INT
                              cases INT
                              rfl
                            subst itr_src
                            subst itr_tgt
                            simp at flg wle_cur wf_cur
                            rcases flg with ⟨rfl, rfl⟩
                            subst w2
                            rcases wf_cur with ⟨hst_src, hst_tgt⟩
                            cases hst_src
                            cases hst_tgt
                            have hwl1 : my_tid < w1.length := by
                              rcases WLE with ⟨hlen, _⟩
                              omega
                            refine ⟨wany, ?_⟩
                            ginit
                            guclo (lbindC_spec
                              (fl_src := LMod.fnsems ms_src)
                              (fl_tgt := LMod.fnsems ms_tgt)
                              (lw := lw)
                              (my_tid := my_tid))
                            apply lbindR.lbindR_intro
                              (RR := lsimRawFinalRel lw my_tid lw.wf w1)
                            · apply lsim_flag_down
                                (fl_src := LMod.fnsems ms_src)
                                (fl_tgt := LMod.fnsems ms_tgt)
                                (lw := lw) (my_tid := my_tid)
                                (lsimRawFinalRel lw my_tid lw.wf w1)
                                Bot8 Bot8 w1 (st_src0, f_src varg)
                                (st_tgt0, f_tgt varg) true true
                              gfinal
                              right
                              exact lsim_to_raw_paco
                                (fl_src := LMod.fnsems ms_src)
                                (fl_tgt := LMod.fnsems ms_tgt)
                                (lw := lw) (my_tid := my_tid)
                                (RR := lw.wf) (wany := w1)
                                (ps := false) (pt := false) (wcur := w1)
                                (st_src := st_src0) (st_tgt := st_tgt0)
                                (itr_src := f_src varg) (itr_tgt := f_tgt varg)
                                (Hfsem my_tid w1 st_src0 st_tgt0 varg hwl1 WF)
                            · intro wret st_src_ret st_tgt_ret vret_src vret_tgt Hret
                              rcases Hret with ⟨hmine, hwf, hret⟩
                              guclo (lsim_indC_spec
                                (fl_src := LMod.fnsems ms_src)
                                (fl_tgt := LMod.fnsems ms_tgt)
                                (lw := lw) (my_tid := my_tid))
                              apply lsim_def.lsim_tau_src
                              guclo (lsim_indC_spec
                                (fl_src := LMod.fnsems ms_src)
                                (fl_tgt := LMod.fnsems ms_tgt)
                                (lw := lw) (my_tid := my_tid))
                              apply lsim_def.lsim_tau_tgt
                              rw [← hret]
                              gfinal
                              right
                              exact (K wret vret_src st_src_ret st_tgt_ret
                                hmine hwf).1
                          · have INS0 : itrs_src0[tid0]? = some itr_src := by
                              have hne' : my_tid ≠ tid0 := by omega
                              simpa [List.getElem?_set, hne'] using INS
                            have INT0 : itrs_tgt0[tid0]? = some itr_tgt := by
                              have hne' : my_tid ≠ tid0 := by omega
                              simpa [List.getElem?_set, hne'] using INT
                            have hmine01 : le_mine lw tid0 w0 w1 := by
                              rcases WLE with ⟨hlen, hlookup⟩
                              constructor
                              · omega
                              · intro wi hwi
                                refine ⟨wi, ?_, lw.wle_refl wi⟩
                                rw [← hlookup tid0 htid]
                                exact hwi
                            have hmine12 : le_mine lw tid0 w1 w2 := by
                              simpa [htid] using wle_cur
                            have hmine02 : le_mine lw tid0 w0 w2 :=
                              (le_mine_trans lw tid0) hmine01 hmine12
                            exact SIM0 tid0 ps1 pt1 itr_src itr_tgt w2
                              st_src1 st_tgt1 INS0 INT0 tid_lt
                              (by simpa [htid] using flg)
                              (by simpa [htid] using hmine02)
                              (by simpa [htid] using wf_cur)
                      · rfl
                      · rfl
              | lsim_io ps0 pt0 w0 st_src0 st_tgt0 O I fn varg k_src k_tgt K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_core ms_src my_tid itrs_src0 st_src0
                    (coreE.IO (O := O) (I := I) fn varg)
                    (fun vret : I => k_src vret)
                    LKS0]
                  rw [lsimGSchedTree_core ms_tgt my_tid itrs_tgt0 st_tgt0
                    (coreE.IO (O := O) (I := I) fn varg)
                    (fun vret : I => k_tgt vret)
                    LKT0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_io (ps0 := b2smj true) (pt0 := b2smj true)
                  intro x x_tgt hx
                  subst x_tgt
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauL (ps0 := b2smj true)
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauR (pt0 := b2smj true)
                  apply (K x).2
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src x)
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt x)
                  · simp [EQS0]
                  · simp [EQT0]
                  · simpa [EQS0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = k_src x := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src x)
                        rw [hset] at INS
                        cases INS
                        rfl
                      have INT_eq : itr_tgt = k_tgt x := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt x)
                        rw [hset] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, (K x).1⟩
                    · have INS0 : itrs_src0[tid]? = some itr_src := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INS
                      have INT0 : itrs_tgt0[tid]? = some itr_tgt := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INT
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS0 INT0 tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_inline_src ps0 pt0 w0 st_src0 st_tgt0 f fn varg k_src i_tgt FUN K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_call_some ms_src my_tid itrs_src0 st_src0
                    fn varg k_src f LKS0 FUN]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauL (ps0 := b2smj true)
                  have Kraw : P true pt0 w0
                      (st_src0, ITree.bind (f varg) (fun x => Tau (k_src x)))
                      (st_tgt0, i_tgt) := by
                    simpa [lsim_body_bind_direct] using K.2
                  apply Kraw
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKS0).1)
                      (a := ITree.bind (f varg) (fun x => Tau (k_src x)))
                  · exact LKT0
                  · simp [EQS0]
                  · exact EQT0
                  · simpa [EQS0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq :
                          itr_src = ITree.bind (f varg) (fun x => Tau (k_src x)) := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKS0).1)
                          (a := ITree.bind (f varg) (fun x => Tau (k_src x)))
                        rw [hset] at INS
                        cases INS
                        rfl
                      have INT_eq : itr_tgt = i_tgt := by
                        rw [LKT0] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      have Kp := K.1
                      rw [lsim_body_bind_direct (bd := f) (arg := varg)
                        (k := k_src)] at Kp
                      exact ⟨wany, by simpa [RR] using Kp⟩
                    · have INS0 : itrs_src0[tid]? = some itr_src := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INS
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS0 INT tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_inline_tgt ps0 pt0 w0 st_src0 st_tgt0 f fn varg i_src k_tgt FUN K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_call_some ms_tgt my_tid itrs_tgt0 st_tgt0
                    fn varg k_tgt f LKT0 FUN]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauR (pt0 := b2smj true)
                  have Kraw : P ps0 true w0
                      (st_src0, i_src)
                      (st_tgt0, ITree.bind (f varg) (fun x => Tau (k_tgt x))) := by
                    simpa [lsim_body_bind_direct] using K.2
                  apply Kraw
                  · exact LKS0
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKT0).1)
                      (a := ITree.bind (f varg) (fun x => Tau (k_tgt x)))
                  · exact EQS0
                  · simp [EQT0]
                  · simpa [EQT0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = i_src := by
                        rw [LKS0] at INS
                        cases INS
                        rfl
                      have INT_eq :
                          itr_tgt = ITree.bind (f varg) (fun x => Tau (k_tgt x)) := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKT0).1)
                          (a := ITree.bind (f varg) (fun x => Tau (k_tgt x)))
                        rw [hset] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      have Kp := K.1
                      rw [lsim_body_bind_direct (bd := f) (arg := varg)
                        (k := k_tgt)] at Kp
                      exact ⟨wany, by simpa [RR] using Kp⟩
                    · have INT0 : itrs_tgt0[tid]? = some itr_tgt := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INT
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS INT0 tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_tau_src ps0 pt0 w0 st_src0 st_tgt0 i_src i_tgt K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_tau ms_src my_tid itrs_src0 st_src0 i_src LKS0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauL (ps0 := b2smj true)
                  apply K.2
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKS0).1) (a := i_src)
                  · exact LKT0
                  · simp [EQS0]
                  · exact EQT0
                  · simpa [EQS0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = i_src := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKS0).1) (a := i_src)
                        rw [hset] at INS
                        cases INS
                        rfl
                      subst itr_src
                      have INT_eq : itr_tgt = i_tgt := by
                        rw [LKT0] at INT
                        cases INT
                        rfl
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, K.1⟩
                    · have INS0 : itrs_src0[tid]? = some itr_src := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INS
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS0 INT tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_tau_tgt ps0 pt0 w0 st_src0 st_tgt0 i_src i_tgt K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_tau ms_tgt my_tid itrs_tgt0 st_tgt0 i_tgt LKT0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauR (pt0 := b2smj true)
                  apply K.2
                  · exact LKS0
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKT0).1) (a := i_tgt)
                  · exact EQS0
                  · simp [EQT0]
                  · simpa [EQT0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = i_src := by
                        rw [LKS0] at INS
                        cases INS
                        rfl
                      subst itr_src
                      have INT_eq : itr_tgt = i_tgt := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKT0).1) (a := i_tgt)
                        rw [hset] at INT
                        cases INT
                        rfl
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, K.1⟩
                    · have INT0 : itrs_tgt0[tid]? = some itr_tgt := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INT
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS INT0 tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_choose_src ps0 pt0 w0 st_src0 st_tgt0 X x k_src i_tgt K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_core ms_src my_tid itrs_src0 st_src0
                    (coreE.Choose X) (fun v : X => k_src v) LKS0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_chooseL (ps0 := b2smj true) (x := x)
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauL (ps0 := b2smj true)
                  apply K.2
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src x)
                  · exact LKT0
                  · simp [EQS0]
                  · exact EQT0
                  · simpa [EQS0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = k_src x := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src x)
                        rw [hset] at INS
                        cases INS
                        rfl
                      have INT_eq : itr_tgt = i_tgt := by
                        rw [LKT0] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, K.1⟩
                    · have INS0 : itrs_src0[tid]? = some itr_src := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INS
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS0 INT tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_choose_tgt ps0 pt0 w0 st_src0 st_tgt0 X i_src k_tgt K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_core ms_tgt my_tid itrs_tgt0 st_tgt0
                    (coreE.Choose X) (fun v : X => k_tgt v) LKT0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_chooseR (pt0 := b2smj true)
                  intro x
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauR (pt0 := b2smj true)
                  apply (K x).2
                  · exact LKS0
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt x)
                  · exact EQS0
                  · simp [EQT0]
                  · simpa [EQT0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = i_src := by
                        rw [LKS0] at INS
                        cases INS
                        rfl
                      have INT_eq : itr_tgt = k_tgt x := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt x)
                        rw [hset] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, (K x).1⟩
                    · have INT0 : itrs_tgt0[tid]? = some itr_tgt := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INT
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS INT0 tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_take_src ps0 pt0 w0 st_src0 st_tgt0 X k_src i_tgt K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_core ms_src my_tid itrs_src0 st_src0
                    (coreE.Take X) (fun v : X => k_src v) LKS0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_takeL (ps0 := b2smj true)
                  intro x
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauL (ps0 := b2smj true)
                  apply (K x).2
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src x)
                  · exact LKT0
                  · simp [EQS0]
                  · exact EQT0
                  · simpa [EQS0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = k_src x := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src x)
                        rw [hset] at INS
                        cases INS
                        rfl
                      have INT_eq : itr_tgt = i_tgt := by
                        rw [LKT0] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, (K x).1⟩
                    · have INS0 : itrs_src0[tid]? = some itr_src := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INS
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS0 INT tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_take_tgt ps0 pt0 w0 st_src0 st_tgt0 X x i_src k_tgt K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_core ms_tgt my_tid itrs_tgt0 st_tgt0
                    (coreE.Take X) (fun v : X => k_tgt v) LKT0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_takeR (pt0 := b2smj true) (x := x)
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauR (pt0 := b2smj true)
                  apply K.2
                  · exact LKS0
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt x)
                  · exact EQS0
                  · simp [EQT0]
                  · simpa [EQT0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = i_src := by
                        rw [LKS0] at INS
                        cases INS
                        rfl
                      have INT_eq : itr_tgt = k_tgt x := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt x)
                        rw [hset] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, K.1⟩
                    · have INT0 : itrs_tgt0[tid]? = some itr_tgt := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INT
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS INT0 tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_supdate_src ps0 pt0 w0 st_src0 st_tgt0 X k_src i_tgt run K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_supdate ms_src my_tid itrs_src0 st_src0 run
                    (fun v : X => k_src v) LKS0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauL (ps0 := b2smj true)
                  apply K.2
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src (run st_src0).2)
                  · exact LKT0
                  · simp [EQS0]
                  · exact EQT0
                  · simpa [EQS0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = k_src (run st_src0).2 := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src (run st_src0).2)
                        rw [hset] at INS
                        cases INS
                        rfl
                      have INT_eq : itr_tgt = i_tgt := by
                        rw [LKT0] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, K.1⟩
                    · have INS0 : itrs_src0[tid]? = some itr_src := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INS
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS0 INT tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_supdate_tgt ps0 pt0 w0 st_src0 st_tgt0 X i_src k_tgt run K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_supdate ms_tgt my_tid itrs_tgt0 st_tgt0 run
                    (fun v : X => k_tgt v) LKT0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauR (pt0 := b2smj true)
                  apply K.2
                  · exact LKS0
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt (run st_tgt0).2)
                  · exact EQS0
                  · simp [EQT0]
                  · simpa [EQT0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = i_src := by
                        rw [LKS0] at INS
                        cases INS
                        rfl
                      have INT_eq : itr_tgt = k_tgt (run st_tgt0).2 := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt (run st_tgt0).2)
                        rw [hset] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, K.1⟩
                    · have INT0 : itrs_tgt0[tid]? = some itr_tgt := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INT
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS INT0 tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_spawn ps0 pt0 w0 st_src0 st_tgt0 fn varg k_src k_tgt K =>
                  simp at LKS0 LKT0
                  cases hfind_src : PartialMap.get? (LMod.fnsems ms_src) (fname.funid fn) with
                  | none =>
                      rw [lsimGSchedTree_spawn_none ms_src my_tid itrs_src0 st_src0 fn varg k_src
                        LKS0 hfind_src]
                      guclo gsim_indC_spec
                      apply gsim_def.gsim_tauL (ps0 := smj_top)
                      gstep
                      unfold triggerUB unwrapU impossibleU
                      apply _gsim.gsim_takeL (ps0 := smj_top)
                      intro x
                      exfalso
                      exact False.elim x.down.down
                  | some f_src =>
                      rcases MSIM.sim_fnsems (fname.funid fn) f_src hfind_src with
                        ⟨f_tgt, hfind_tgt, Hfsem⟩
                      rw [lsimGSchedTree_spawn_some ms_src my_tid itrs_src0 st_src0 fn varg
                        k_src f_src LKS0 hfind_src]
                      rw [lsimGSchedTree_spawn_some ms_tgt my_tid itrs_tgt0 st_tgt0 fn varg
                        k_tgt f_tgt LKT0 hfind_tgt]
                      guclo gsim_indC_spec
                      apply gsim_def.gsim_tauL (ps0 := smj_top)
                      guclo gsim_indC_spec
                      apply gsim_def.gsim_tauR (pt0 := smj_top)
                      gstep
                      apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                      · gbase
                        apply CIH
                        refine ⟨rfl, rfl, HEq.rfl, w0 ++ [lw.winit], true, true, my_tid,
                          (itrs_src0.set my_tid (k_src itrs_src0.length)) ++ [f_src varg],
                          (itrs_tgt0.set my_tid (k_tgt itrs_tgt0.length)) ++ [f_tgt varg],
                          st_src0, st_tgt0, rfl, rfl, HEq.rfl, HEq.rfl, ?_, ?_, ?_, ?_⟩
                        · simp [List.length_set, EQS0]
                        · simp [List.length_set, EQT0]
                        · simp
                          exact Nat.lt_succ_of_lt WLEN0
                        · intro tid0 ps1 pt1 itr_src itr_tgt w2 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                          have hlen_st : itrs_src0.length = itrs_tgt0.length := by omega
                          by_cases hcur : tid0 = my_tid
                          · subst tid0
                            have hlt_src_set :
                                my_tid < (itrs_src0.set my_tid
                                  (k_src itrs_src0.length)).length := by
                              simp [List.length_set]
                              omega
                            have hlt_tgt_set :
                                my_tid < (itrs_tgt0.set my_tid
                                  (k_tgt itrs_tgt0.length)).length := by
                              simp [List.length_set]
                              omega
                            rw [Iris.Std.List.lookup_app_l (l2 := [f_src varg]) hlt_src_set] at INS
                            rw [Iris.Std.List.lookup_app_l (l2 := [f_tgt varg]) hlt_tgt_set] at INT
                            have INS_eq : itr_src = k_src itrs_src0.length := by
                              have hset := List.getElem?_set_self
                                ((List.getElem?_eq_some_iff.mp LKS0).1)
                                (a := k_src itrs_src0.length)
                              rw [hset] at INS
                              cases INS
                              rfl
                            have INT_eq : itr_tgt = k_tgt itrs_tgt0.length := by
                              have hset := List.getElem?_set_self
                                ((List.getElem?_eq_some_iff.mp LKT0).1)
                                (a := k_tgt itrs_tgt0.length)
                              rw [hset] at INT
                              cases INT
                              rfl
                            subst itr_src
                            subst itr_tgt
                            rw [← hlen_st]
                            simp at flg wle_cur wf_cur
                            rcases flg with ⟨rfl, rfl⟩
                            subst w2
                            rcases wf_cur with ⟨hst_src, hst_tgt⟩
                            cases hst_src
                            cases hst_tgt
                            exact ⟨wany, (K itrs_src0.length).1⟩
                          · by_cases hlt_old : tid0 < itrs_src0.length
                            · have hlt_src_set :
                                  tid0 < (itrs_src0.set my_tid
                                    (k_src itrs_src0.length)).length := by
                                simpa [List.length_set] using hlt_old
                              have hlt_tgt_set :
                                  tid0 < (itrs_tgt0.set my_tid
                                    (k_tgt itrs_tgt0.length)).length := by
                                simp [List.length_set]
                                omega
                              rw [Iris.Std.List.lookup_app_l
                                (l2 := [f_src varg]) hlt_src_set] at INS
                              rw [Iris.Std.List.lookup_app_l
                                (l2 := [f_tgt varg]) hlt_tgt_set] at INT
                              have INS0 : itrs_src0[tid0]? = some itr_src := by
                                have hne' : my_tid ≠ tid0 := by omega
                                simpa [List.getElem?_set, hne'] using INS
                              have INT0 : itrs_tgt0[tid0]? = some itr_tgt := by
                                have hne' : my_tid ≠ tid0 := by omega
                                simpa [List.getElem?_set, hne'] using INT
                              have hmine0app :
                                  le_mine lw tid0 w0 (w0 ++ [lw.winit]) := by
                                constructor
                                · simp
                                · intro wi hwi
                                  refine ⟨wi, ?_, lw.wle_refl wi⟩
                                  rw [Iris.Std.List.lookup_app_l (l2 := [lw.winit])]
                                  · exact hwi
                                  · have hwlen : w0.length = itrs_src0.length := EQS0
                                    omega
                              have hmineapp2 : le_mine lw tid0 (w0 ++ [lw.winit]) w2 := by
                                simpa [hcur] using wle_cur
                              have hmine02 : le_mine lw tid0 w0 w2 :=
                                (le_mine_trans lw tid0) hmine0app hmineapp2
                              exact SIM0 tid0 ps1 pt1 itr_src itr_tgt w2 st_src1 st_tgt1
                                INS0 INT0 tid_lt (by simpa [hcur] using flg)
                                (by simpa [hcur] using hmine02)
                                (by simpa [hcur] using wf_cur)
                            · have hlt_app := (List.getElem?_eq_some_iff.mp INS).1
                              have htid_new : tid0 = itrs_src0.length := by
                                have hge : itrs_src0.length ≤ tid0 := Nat.le_of_not_gt hlt_old
                                simp [List.length_set] at hlt_app
                                omega
                              subst tid0
                              have hge_src :
                                  (itrs_src0.set my_tid
                                    (k_src itrs_src0.length)).length ≤ itrs_src0.length := by
                                simp [List.length_set]
                              rw [Iris.Std.List.lookup_app_r (l2 := [f_src varg]) hge_src] at INS
                              simp [List.length_set] at INS
                              cases INS
                              have hge_tgt :
                                  (itrs_tgt0.set my_tid
                                    (k_tgt itrs_tgt0.length)).length ≤ itrs_src0.length := by
                                simp [List.length_set]
                                omega
                              rw [Iris.Std.List.lookup_app_r (l2 := [f_tgt varg]) hge_tgt] at INT
                              simp [List.length_set, hlen_st] at INT
                              cases INT
                              have wf_fun : lw.wf w2 (st_src1, st_tgt1) := by
                                simpa [hcur] using wf_cur
                              have Hfun :=
                                Hfsem itrs_src0.length w2 st_src1 st_tgt1 varg tid_lt wf_fun
                              have HfunTopLift :
                                  lsim
                                    (fl_src := LMod.fnsems ms_src)
                                    (fl_tgt := LMod.fnsems ms_tgt)
                                    (lw := lw)
                                    (my_tid := itrs_src0.length) top2 w2 false false w2
                                    (st_src1, f_src varg)
                                    (st_tgt1, f_tgt varg) := by
                                apply lsim_mon_rr
                                  (fl_src := LMod.fnsems ms_src)
                                  (fl_tgt := LMod.fnsems ms_tgt)
                                  (lw := lw)
                                  (my_tid := itrs_src0.length)
                                · intro w st h
                                  trivial
                                · exact Hfun
                              have HfunTopRaw :
                                  paco8 (_lsim
                                      (fl_src := LMod.fnsems ms_src)
                                      (fl_tgt := LMod.fnsems ms_tgt)
                                      (lw := lw) (my_tid := itrs_src0.length))
                                    Bot8 (Any.t.{g})
                                      (Any.t.{g})
                                    (lsimRawFinalRel lw itrs_src0.length
                                      (top2 : List lw.world →
                                        lstateT.{g} «Σ» × lstateT.{g} «Σ» → Prop) w2)
                                    false false w2
                                    (st_src1, f_src varg) (st_tgt1, f_tgt varg) :=
                                lsim_to_raw_paco
                                  (fl_src := LMod.fnsems ms_src)
                                  (fl_tgt := LMod.fnsems ms_tgt)
                                  (lw := lw) (my_tid := itrs_src0.length)
                                  (RR := (top2 : List lw.world →
                                    lstateT.{g} «Σ» × lstateT.{g} «Σ» → Prop))
                                  (wany := w2) (ps := false) (pt := false) (wcur := w2)
                                  (st_src := st_src1) (st_tgt := st_tgt1)
                                  (itr_src := f_src varg) (itr_tgt := f_tgt varg)
                                  HfunTopLift
                              have hflg : ps1 = true ∧ pt1 = true := by
                                simpa [hcur] using flg
                              rcases hflg with ⟨rfl, rfl⟩
                              exact ⟨w2, by
                                ginit
                                apply lsim_flag_down
                                  (fl_src := LMod.fnsems ms_src)
                                  (fl_tgt := LMod.fnsems ms_tgt)
                                  (lw := lw)
                                  (my_tid := itrs_src0.length)
                                  (lsimRawFinalRel lw itrs_src0.length
                                    (top2 : List lw.world →
                                      lstateT.{g} «Σ» × lstateT.{g} «Σ» → Prop) w2)
                                  Bot8 Bot8 w2 (st_src1, f_src varg) (st_tgt1, f_tgt varg)
                                  true true
                                gfinal
                                right
                                exact HfunTopRaw⟩
                      · rfl
                      · rfl
              | lsim_yield ps0 pt0 w0 w1 st_src0 st_tgt0 tid k_src k_tgt WLE WF K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_yield ms_src my_tid itrs_src0 st_src0 tid k_src LKS0]
                  rw [lsimGSchedTree_yield ms_tgt my_tid itrs_tgt0 st_tgt0 tid k_tgt LKT0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauL (ps0 := smj_top)
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauR (pt0 := smj_top)
                  by_cases htid_lt : tid < itrs_src0.length
                  · gstep
                    apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                    · gbase
                      apply CIH
                      refine ⟨rfl, rfl, HEq.rfl, w1, true, true, tid,
                        itrs_src0.set my_tid (k_src ()),
                        itrs_tgt0.set my_tid (k_tgt ()),
                        st_src0, st_tgt0, rfl, rfl, HEq.rfl, HEq.rfl,
                        ?_, ?_, ?_, ?_⟩
                      · simp [List.length_set]
                        rcases WLE with ⟨hlen, _⟩
                        omega
                      · simp [List.length_set]
                        rcases WLE with ⟨hlen, _⟩
                        omega
                      · rcases WLE with ⟨hlen, _⟩
                        omega
                      · intro tid0 ps1 pt1 itr_src itr_tgt w2 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                        by_cases hold : tid0 = my_tid
                        · subst tid0
                          have INS_eq : itr_src = k_src () := by
                            have hset := List.getElem?_set_self
                              ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src ())
                            rw [hset] at INS
                            cases INS
                            rfl
                          have INT_eq : itr_tgt = k_tgt () := by
                            have hset := List.getElem?_set_self
                              ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt ())
                            rw [hset] at INT
                            cases INT
                            rfl
                          subst itr_src
                          subst itr_tgt
                          by_cases hcur : my_tid = tid
                          · subst tid
                            simp at flg wle_cur wf_cur
                            rcases flg with ⟨rfl, rfl⟩
                            subst w2
                            rcases wf_cur with ⟨hst_src, hst_tgt⟩
                            cases hst_src
                            cases hst_tgt
                            exact ⟨wany, (K w1 st_src0 st_tgt0
                              ((le_mine_refl lw my_tid) w1)
                              WF).1⟩
                          · simp [hcur] at flg wle_cur wf_cur
                            rcases flg with ⟨rfl, rfl⟩
                            exact ⟨wany, (K w2 st_src1 st_tgt1 wle_cur wf_cur).1⟩
                        · have INS0 : itrs_src0[tid0]? = some itr_src := by
                            have hne' : my_tid ≠ tid0 := by omega
                            simpa [List.getElem?_set, hne'] using INS
                          have INT0 : itrs_tgt0[tid0]? = some itr_tgt := by
                            have hne' : my_tid ≠ tid0 := by omega
                            simpa [List.getElem?_set, hne'] using INT
                          have hmine01 : le_mine lw tid0 w0 w1 := by
                            rcases WLE with ⟨hlen, hlookup⟩
                            constructor
                            · omega
                            · intro wi hwi
                              refine ⟨wi, ?_, lw.wle_refl wi⟩
                              rw [← hlookup tid0 hold]
                              exact hwi
                          by_cases hnew : tid0 = tid
                          · subst tid0
                            simp at flg wle_cur wf_cur
                            rcases flg with ⟨rfl, rfl⟩
                            subst w2
                            rcases wf_cur with ⟨hst_src, hst_tgt⟩
                            cases hst_src
                            cases hst_tgt
                            exact SIM0 tid true true itr_src itr_tgt w1 st_src0 st_tgt0
                              INS0 INT0 (by omega) (by simp [hold])
                              (by simpa [hold] using hmine01) (by simpa [hold] using WF)
                          · have hmine12 : le_mine lw tid0 w1 w2 := by
                              simpa [hnew] using wle_cur
                            have hmine02 : le_mine lw tid0 w0 w2 :=
                              (le_mine_trans lw tid0) hmine01 hmine12
                            exact SIM0 tid0 ps1 pt1 itr_src itr_tgt w2 st_src1 st_tgt1
                              INS0 INT0 tid_lt (by simpa [hold, hnew] using flg)
                              (by simpa [hold] using hmine02)
                              (by simpa [hold, hnew] using wf_cur)
                    · rfl
                    · rfl
                  · have hnone : (itrs_src0.set my_tid (k_src ()))[tid]? = none := by
                      apply Iris.Std.List.lookup_ge_None_2
                      simp [List.length_set]
                      exact Nat.le_of_not_gt htid_lt
                    rw [lsimGSchedTree_lookup_none ms_src tid
                      (itrs_src0.set my_tid (k_src ())) st_src0 hnone]
                    guclo gsim_indC_spec
                    apply gsim_def.gsim_tauL (ps0 := smj_top)
                    gstep
                    unfold triggerUB unwrapU impossibleU
                    apply _gsim.gsim_takeL (ps0 := smj_top)
                    intro x
                    exfalso
                    exact False.elim x.down.down
              | lsim_gettid ps0 pt0 w0 st_src0 st_tgt0 k_src k_tgt K =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_gettid ms_src my_tid itrs_src0 st_src0 k_src LKS0]
                  rw [lsimGSchedTree_gettid ms_tgt my_tid itrs_tgt0 st_tgt0 k_tgt LKT0]
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauL (ps0 := b2smj true)
                  guclo gsim_indC_spec
                  apply gsim_def.gsim_tauR (pt0 := b2smj true)
                  apply (K my_tid).2
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src my_tid)
                  · simpa using List.getElem?_set_self
                      ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt my_tid)
                  · simp [EQS0]
                  · simp [EQT0]
                  · simpa [EQS0] using WLEN0
                  · intro tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                    by_cases htid : tid = my_tid
                    · subst tid
                      have INS_eq : itr_src = k_src my_tid := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKS0).1) (a := k_src my_tid)
                        rw [hset] at INS
                        cases INS
                        rfl
                      have INT_eq : itr_tgt = k_tgt my_tid := by
                        have hset := List.getElem?_set_self
                          ((List.getElem?_eq_some_iff.mp LKT0).1) (a := k_tgt my_tid)
                        rw [hset] at INT
                        cases INT
                        rfl
                      subst itr_src
                      subst itr_tgt
                      simp at flg wle_cur wf_cur
                      rcases flg with ⟨rfl, rfl⟩
                      subst w1
                      rcases wf_cur with ⟨rfl, rfl⟩
                      exact ⟨wany, (K my_tid).1⟩
                    · have INS0 : itrs_src0[tid]? = some itr_src := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INS
                      have INT0 : itrs_tgt0[tid]? = some itr_tgt := by
                        have hne' : my_tid ≠ tid := by omega
                        simpa [List.getElem?_set, hne'] using INT
                      exact SIM0 tid ps1 pt1 itr_src itr_tgt w1 st_src1 st_tgt1
                        INS0 INT0 tid_lt (by simpa [htid] using flg)
                        (by simpa [htid] using wle_cur) (by simpa [htid] using wf_cur)
              | lsim_call_none ps0 pt0 w0 st_src0 st_tgt0 fn varg k_src i_tgt FUN =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_call_none ms_src my_tid itrs_src0 st_src0
                    fn varg k_src LKS0 FUN]
                  gstep
                  apply _gsim.gsim_tauL (ps0 := b2smj ps0)
                  unfold triggerUB unwrapU impossibleU
                  apply _gsim.gsim_takeL (ps0 := b2smj ps0)
                  intro x
                  cases x.down.down
              | lsim_spawn_none ps0 pt0 w0 st_src0 st_tgt0 fn varg k_src i_tgt FUN =>
                  simp at LKS0 LKT0
                  rw [lsimGSchedTree_spawn_none ms_src my_tid itrs_src0 st_src0
                    fn varg k_src LKS0 FUN]
                  gstep
                  apply _gsim.gsim_tauL (ps0 := b2smj ps0)
                  unfold triggerUB unwrapU impossibleU
                  apply _gsim.gsim_takeL (ps0 := b2smj ps0)
                  intro x
                  cases x.down.down
              | lsim_progress w0 w1 st_src0 st_tgt0 i_src i_tgt WLE SIMp =>
                  simp at LKS0 LKT0
                  gstep
                  apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
                  · gbase
                    apply CIH
                    refine ⟨rfl, rfl, HEq.rfl, w1, false, false, my_tid,
                      itrs_src0, itrs_tgt0, st_src0, st_tgt0,
                      rfl, rfl, HEq.rfl, HEq.rfl, ?_, ?_, ?_, ?_⟩
                    · rcases WLE with ⟨hlen, _⟩
                      omega
                    · rcases WLE with ⟨hlen, _⟩
                      omega
                    · rcases WLE with ⟨hlen, _⟩
                      omega
                    · intro tid ps1 pt1 itr_src itr_tgt w2 st_src1 st_tgt1 INS INT tid_lt flg wle_cur wf_cur
                      by_cases htid : tid = my_tid
                      · subst tid
                        rw [LKS0] at INS
                        cases INS
                        rw [LKT0] at INT
                        cases INT
                        simp at flg wle_cur wf_cur
                        rcases flg with ⟨rfl, rfl⟩
                        subst w2
                        rcases wf_cur with ⟨hst_src, hst_tgt⟩
                        cases hst_src
                        cases hst_tgt
                        exact ⟨wany, by
                          ginit
                          apply lsim_flag_down
                            (fl_src := LMod.fnsems ms_src)
                            (fl_tgt := LMod.fnsems ms_tgt)
                            (lw := lw) (my_tid := my_tid)
                            (lsimRawFinalRel lw my_tid top2 wany)
                            Bot8 Bot8 w1 (st_src0, i_src) (st_tgt0, i_tgt)
                            false false
                          gfinal
                          right
                          simpa [RR] using SIMp⟩
                      · have hmine01 : le_mine lw tid w0 w1 := by
                          rcases WLE with ⟨hlen, hlookup⟩
                          constructor
                          · omega
                          · intro wi hwi
                            refine ⟨wi, ?_, lw.wle_refl wi⟩
                            rw [← hlookup tid htid]
                            exact hwi
                        have hmine12 : le_mine lw tid w1 w2 := by
                          simpa [htid] using wle_cur
                        have hmine02 : le_mine lw tid w0 w2 :=
                          (le_mine_trans lw tid) hmine01 hmine12
                        exact SIM0 tid ps1 pt1 itr_src itr_tgt w2 st_src1 st_tgt1
                          INS INT tid_lt (by simpa [htid] using flg)
                          (by simpa [htid] using hmine02)
                          (by simpa [htid] using wf_cur)
                  · rfl
                  · rfl
            exact Hind ps pt w (st_src, itr_src_cur) (st_tgt, itr_tgt_cur) Hlsim
              itrs_src itrs_tgt LKS LKT EQS EQT WLEN SIM

private theorem compile_some_eq_lsim_sched
    (ms : LMod.t.{g} «Σ») (it : (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
    (arg : Any.t.{g})
    (ENTRY : PartialMap.get? (LMod.fnsems ms) fname.entry = some it) :
    LMod.compile.{g} ms arg =
      ITree.bind
        (lsimGSchedTree ms 0 [it arg] (LMod.initial_st ms))
        (fun ret : lsimGSchedRetTy ( «Σ» := «Σ» ) =>
          Ret (E := coreE.{g}) (R := Any.t.{g})
            (ret.2)) := by
  unfold LMod.compile LModTr.trans LModTr.interp_callE lsimGSchedTree
  rw [ENTRY]
  simp [unwrapU, itreeS.bind_ret_l]

private theorem compile_none_eq_triggerUB
    (ms : LMod.t.{g} «Σ») (arg : Any.t.{g})
    (ENTRY : PartialMap.get? (LMod.fnsems ms) fname.entry = none) :
    LMod.compile.{g} ms arg =
      triggerUB (E := coreE.{g}) (A := Any.t.{g}) := by
  unfold LMod.compile
  rw [ENTRY]
  simp [unwrapU, impossibleU_bind]
  rfl

private theorem gsim_triggerUB_src
    (ps pt : smj) (itr_tgt : Beh.L.{g}) :
    @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt
      (triggerUB (E := coreE.{g}) (A := Any.t.{g})) itr_tgt := by
  ginit
  gstep
  unfold triggerUB unwrapU impossibleU
  apply _gsim.gsim_takeL (ps0 := ps)
  intro x
  cases x.down.down

/- ADEQUACY -/

@[rocq_alias lsim_adequacy]
theorem lsim_adequacy
    (ms_src : LMod.t.{g} «Σ») (ms_tgt : LMod.t.{g} «Σ»)
    (arg : Any.t.{g}) (lw : LWorld.{g,w} «Σ»)
    (SIM : lsim_lmod ms_src ms_tgt lw) :
    @gsim.{g} (Any.t.{g}) (Any.t.{g}) (@retEq.{g}) smj_bot smj_bot
      (LMod.compile.{g} ms_src arg) (LMod.compile.{g} ms_tgt arg) := by
  cases E : PartialMap.get? (LMod.fnsems ms_src) fname.entry with
  | none =>
      rw [compile_none_eq_triggerUB ms_src arg E]
      apply gsim_triggerUB_src
  | some fs =>
      rcases SIM.sim_fnsems fname.entry fs E with ⟨ft, FIND, SIMF⟩
      have WF : lw.wf [lw.winit]
          (LMod.initial_st ms_src, LMod.initial_st ms_tgt) := by
        change lw.wf ([] ++ [lw.winit])
          (LMod.initial_st ms_src, LMod.initial_st ms_tgt)
        apply SIM.wf_winit
        exact SIM.wf_nil
      have SIM0 := SIMF 0 [lw.winit]
        (LMod.initial_st ms_src) (LMod.initial_st ms_tgt) arg (by simp) WF
      rw [compile_some_eq_lsim_sched ms_src fs arg E]
      rw [compile_some_eq_lsim_sched ms_tgt ft arg FIND]
      ginit
      guclo bindC_spec
      unfold bindC
      apply bindR.bindR_intro
        (RR := lsimGSchedRetRel.{g} ( «Σ» := «Σ» ))
      · gfinal
        right
        apply lsim_gsim ms_src ms_tgt lw SIM
          (w := [lw.winit]) (ps := false) (pt := false) (my_tid := 0)
        · simp
        · simp
        · simp
        · intro tid ps0 pt0 itr_src itr_tgt w0 st_src0 st_tgt0 INS INT «TID» FLG WLE WF0
          cases tid with
          | zero =>
              simp at INS INT
              subst itr_src
              subst itr_tgt
              simp at FLG WLE WF0
              rcases FLG with ⟨rfl, rfl⟩
              subst w0
              rcases WF0 with ⟨rfl, rfl⟩
              refine ⟨[lw.winit], ?_⟩
              apply lsim_mon_rr
                (fl_src := LMod.fnsems ms_src)
                (fl_tgt := LMod.fnsems ms_tgt)
                (lw := lw) (my_tid := 0)
              · intro _ _ _
                trivial
              · exact SIM0
          | succ _ =>
              simp at INS
      · intro _ _ _
        gstep

end lemmas

end CRIS
