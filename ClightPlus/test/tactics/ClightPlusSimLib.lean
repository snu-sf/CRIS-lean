/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ClightPlus.CompilerProof.ClightPlusSimLib

/-! Branch-covering tests for the Lean port of `compiler_proof/ClightPlusSimLib.v`. -/

namespace ClightPlus.SimTACTest

open CRIS itreeS Paco
open Iris BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

noncomputable section

-- Pins `uiter`: unfold one iterator layer, then run the ordered ITree reducer.
example {E : itreeS.iEvent.{0}} {A B : Type} (x : A) (b : B) :
    ITree.iter (fun _ : A => Ret (E := E) (Sum.inr b)) x = Ret b := by
  uiter

-- Pins `lth`, including reconstruction of the list-bound fact from `H`.
example {A : Type} (l : List A) (a b : A) (H : l[0]? = some a) :
    (l.set 0 b)[0]? = some b := by
  lth

-- Pins the sequencing of `uiter` and `lth` in `th`.
example {E : itreeS.iEvent.{0}} {A : Type} (l : List A) (a b : A)
    (H : l[0]? = some a) :
    ITree.iter
        (fun _ : Unit => Ret (E := E) (Sum.inr ((l.set 0 b)[0]?))) () =
      Ret (some b) := by
  th

-- Pins `rth` to the same-index `List.set` rewrite.
example {A : Type} (l : List A) (a b : A) :
    (l.set 0 a).set 0 b = l.set 0 b := by
  rth

-- Pins the successful `pfold` path of `stept` before the source-tau constructor.
example (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (b b' : Bool) (src : Beh.L.{0}) (tgt : L.state)
    (NEXT : _sim L (upaco4 (_sim L) r) true b src tgt) :
    paco4 (_sim L) r b' b (Tau src) tgt := by
  stept
  exact NEXT

-- Pins the `try pfold` failure path: `stept` also accepts an already-unfolded `_sim` goal.
example (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (b b' : Bool) (src : Beh.L.{0}) (tgt : L.state)
    (NEXT : _sim L r true b src tgt) :
    _sim L r b' b (Tau src) tgt := by
  stept
  exact NEXT

-- Pins `normalize`, Coq's first branch; the upcast round trip takes priority over lookup reduction.
example {T : Type} (a b : T) (l : List Nat)
    (Hup : Any.downcast (Any.upcast a) = some b)
    (_Hlookup : l[0]? = some 0) : a = b := by
  normalize
  exact Option.some.inj Hup

-- Pins `normalize`, Coq's second branch and its revert/reduce/re-introduce control flow.
example {E : itreeS.iEvent.{0}} {A B : Type} (l : List (itree E B))
    (a : A) (k : A → itree E B)
    (H : l[0]? = some (x <- Ret a ;; k x)) :
    l[0]? = some (k a) := by
  normalize
  exact H

section SimulationRules

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

abbrev Thread :=
  Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}

abbrev runThreads
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (thl : List (Thread («Σ» := «Σ»)))
    (st : lstateT.{0} (GRAUR «Σ»)) : Beh.L.{0} :=
  x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
      (iterV (LModTr.handle_callE prog)
        ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» ))) st ;;
  Ret x.2

-- Pins the sole `unfold_wrappers` branch, including all three wrapper heads.
example
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (st : lstateT.{0} (GRAUR «Σ»)) (fs : fnsig_t Unit Unit)
    (arg : Unit)
    (thread : Citree.{0} coreE.{0} (lstateT.{0} (GRAUR «Σ») × Any.t.{0}))
    (H : [LModTr.trans prog
        (compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (x <- ccallU (E := crisE.{0} «Σ») fs arg ;;
           Ret (Any.upcast x))) st][0]? = some thread) : True := by
  unfold_wrappers
  trivial

-- Pins the source `stepSoad` shape, where `LModTr.trans` is absent and the
-- baseline multi-name `unfold` still unfolds `compile_funbody` and `ccallU`.
example (fs : fnsig_t Unit Unit) (arg : Unit)
    (thread : Thread («Σ» := «Σ»))
    (H : [compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (x <- ccallU (E := crisE.{0} «Σ») fs arg ;;
         Ret ((x : Unit)↑ : Any.t.{0}))][0]? = some thread) : True := by
  unfold_wrappers
  trivial

def wrappedFun
    (msk : emask.{0} «Σ») (sp : specmap.{0} «Σ»)
    (ft : fntyp_t Unit Unit)
    (body : Unit → itree (crisE.{0} «Σ») Unit) :
    Any.t.{0} → Thread («Σ» := «Σ») :=
  ModTr.trans_fnsem
    (SB.sandbox_body
      (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (none, cfunU (E := crisE.{0} «Σ») ft body)))

-- Pins the sole `get_fun f` branch and its explicit post-unfold rewrites.
example
    (msk : emask.{0} «Σ») (sp : specmap.{0} «Σ»)
    (ft : fntyp_t Unit Unit)
    (body : Unit → itree (crisE.{0} «Σ») Unit)
    (thl : List (Thread («Σ» := «Σ»))) (arg : Unit)
    (H : thl[0]? = some
      (wrappedFun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        msk sp ft body (Any.upcast arg))) : True := by
  get_fun wrappedFun
  trivial

-- Pins the sole `get_ret` branch.
example {X : Type 1} (scopes : List String)
    (ktr' : X → Thread («Σ» := «Σ»)) (x : X)
    (thl : List (Thread («Σ» := «Σ»)))
    (H : thl[0]? = some
      (y <- ModTr.trans X
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (Ret (E := crisE.{0} «Σ») x))) ;;
       ktr' y)) :
    thl[0]? = some (ktr' x) := by
  get_ret
  exact H

-- Pins `get_tau`, Coq's first/direct-thread branch.
example
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : List (Thread («Σ» := «Σ»)))
    (ktr : Thread («Σ» := «Σ»)) (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (NEXT : ∀ thl : List (Thread («Σ» := «Σ»)),
      thl[0]? = some ktr →
      paco4 (_sim L) r true b (runThreads prog thl st) tstate)
    (H : thl[0]? = some (Tau ktr)) :
    paco4 (_sim L) r b' b (runThreads prog thl st) tstate := by
  get_tau
  exact NEXT th H

-- Pins `get_tau`, Coq's second/applied-thread branch and head-variable clearing.
example
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl0 : Unit → List (Thread («Σ» := «Σ»)))
    (ktr : Thread («Σ» := «Σ»)) (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (NEXT : ∀ thl : List (Thread («Σ» := «Σ»)),
      thl[0]? = some ktr →
      paco4 (_sim L) r true b (runThreads prog thl st) tstate)
    (H : (thl0 ())[0]? = some (Tau ktr)) :
    paco4 (_sim L) r b' b (runThreads prog (thl0 ()) st) tstate := by
  get_tau
  exact NEXT th H

-- Pins `get_call`, Coq's first/direct-thread branch.
theorem getCallDirectTest {Y : Type 1}
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : List (Thread («Σ» := «Σ»)))
    (ktr : Any.t.{0} → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Thread («Σ» := «Σ»))
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (scopes : List String) (fn : String) (args : Any.t.{0})
    (itr : Any.t.{0} → Thread («Σ» := «Σ»))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fname.funid fn) = some itr)
    (FINISH : True → ∀ thl : List (Thread («Σ» := «Σ»)),
      thl[0]? = some
        (x <- itr args ;;
         Tau
           (y <- ModTr.trans Y
              (SB.sandbox
                (msk_real (msk_scp scopes msk_true))
                (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
            ktr' y)) →
      paco4 (_sim L) r true b
        (runThreads (LMod.prog ms) thl st) tstate)
    (H : thl[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := callE.{0}) (F := crisE.{0} «Σ»)
                  Any.t.{0} (callE.Call fn args) ;;
               ktr x))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (runThreads (LMod.prog ms) thl st) tstate := by
  get_call
  exact FINISH True.intro th H

-- Pins `get_call`, Coq's second/applied-thread branch.
theorem getCallAppliedTest {Y : Type 1}
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl0 : Unit → List (Thread («Σ» := «Σ»)))
    (ktr : Any.t.{0} → Citree.{0} (crisE.{0} «Σ») Y)
    (ktr' : Y → Thread («Σ» := «Σ»))
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (scopes : List String) (fn : String) (args : Any.t.{0})
    (itr : Any.t.{0} → Thread («Σ» := «Σ»))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fname.funid fn) = some itr)
    (FINISH : True → ∀ thl : List (Thread («Σ» := «Σ»)),
      thl[0]? = some
        (x <- itr args ;;
         Tau
           (y <- ModTr.trans Y
              (SB.sandbox
                (msk_real (msk_scp scopes msk_true))
                (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (ktr x))) ;;
            ktr' y)) →
      paco4 (_sim L) r true b
        (runThreads (LMod.prog ms) thl st) tstate)
    (H : (thl0 ())[0]? = some
      (y <- ModTr.trans Y
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := callE.{0}) (F := crisE.{0} «Σ»)
                  Any.t.{0} (callE.Call fn args) ;;
               ktr x))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (runThreads (LMod.prog ms) (thl0 ()) st) tstate := by
  get_call
  exact FINISH True.intro th H

-- Pins `get_get`, Coq's first/direct-thread branch and typed downcast cleanup.
theorem getGetDirectTest
    (L : Smallstep.semantics)
    (res : GRAUR «Σ»)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : List (Thread («Σ» := «Σ»)))
    (body : Nat → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (pstate : GMap key (Option Any.t.{0}))
    (k1 k2 : String) (n : Nat)
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate (k1, k2) =
      some (some (Any.upcast n)))
    (FINISH : True → ∀ thl : List (Thread («Σ» := «Σ»)),
      thl[0]? = some
        (y <- ModTr.trans Any.t.{0}
            (SB.sandbox
              (msk_real (msk_scp [k1] msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (body n))) ;;
         ktr' y) →
      paco4 (_sim L) r true b
        (runThreads prog thl (pstate, res)) tstate)
    (H : thl[0]? = some
      (y <- ModTr.trans Any.t.{0}
          (SB.sandbox
            (msk_real (msk_scp [k1] msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := pgE.{0}) (F := crisE.{0} «Σ»)
                  Any.t.{0} (pgE.SGet (k1, k2)) ;;
               z <- unwrapU (E := crisE.{0} «Σ»)
                  (Any.downcast (T := Nat) x) ;;
               body z))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (runThreads prog thl (pstate, res)) tstate := by
  get_get
  exact FINISH True.intro th H

-- Pins `get_get`, Coq's second/applied-thread branch.
theorem getGetAppliedTest
    (L : Smallstep.semantics)
    (res : GRAUR «Σ»)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl0 : Unit → List (Thread («Σ» := «Σ»)))
    (body : Nat → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (pstate : GMap key (Option Any.t.{0}))
    (k1 k2 : String) (n : Nat)
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate (k1, k2) =
      some (some (Any.upcast n)))
    (FINISH : True → ∀ thl : List (Thread («Σ» := «Σ»)),
      thl[0]? = some
        (y <- ModTr.trans Any.t.{0}
            (SB.sandbox
              (msk_real (msk_scp [k1] msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ (body n))) ;;
         ktr' y) →
      paco4 (_sim L) r true b
        (runThreads prog thl (pstate, res)) tstate)
    (H : (thl0 ())[0]? = some
      (y <- ModTr.trans Any.t.{0}
          (SB.sandbox
            (msk_real (msk_scp [k1] msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (x <- trigger (E := pgE.{0}) (F := crisE.{0} «Σ»)
                  Any.t.{0} (pgE.SGet (k1, k2)) ;;
               z <- unwrapU (E := crisE.{0} «Σ»)
                  (Any.downcast (T := Nat) x) ;;
               body z))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (runThreads prog (thl0 ()) (pstate, res)) tstate := by
  get_get
  exact FINISH True.intro th H

-- Pins `get_put`, Coq's first/direct-thread branch and `get_ret` cleanup.
theorem getPutDirectTest
    (L : Smallstep.semantics)
    (res : GRAUR «Σ»)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : List (Thread («Σ» := «Σ»)))
    (ktr' : Any.t.{0} → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (pstate : GMap key (Option Any.t.{0}))
    (k1 k2 : String) (v value : Any.t.{0})
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (FINISH : True → ∀ thl : List (Thread («Σ» := «Σ»)),
      thl[0]? = some (ktr' value) →
      paco4 (_sim L) r true b
        (runThreads prog thl
          (PartialMap.insert pstate (k1, k2) (some v), res)) tstate)
    (H : thl[0]? = some
      (y <- ModTr.trans Any.t.{0}
          (SB.sandbox
            (msk_real (msk_scp [k1] msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (u <- trigger (E := pgE.{0}) (F := crisE.{0} «Σ»)
                  EventUnit.{0} (pgE.SPut (k1, k2) v) ;;
               Ret (E := crisE.{0} «Σ») value))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (runThreads prog thl (pstate, res)) tstate := by
  get_put
  exact FINISH True.intro th H

-- Pins `get_put`, Coq's second/applied-thread branch.
theorem getPutAppliedTest
    (L : Smallstep.semantics)
    (res : GRAUR «Σ»)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl0 : Unit → List (Thread («Σ» := «Σ»)))
    (ktr' : Any.t.{0} → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (pstate : GMap key (Option Any.t.{0}))
    (k1 k2 : String) (v value : Any.t.{0})
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (FINISH : True → ∀ thl : List (Thread («Σ» := «Σ»)),
      thl[0]? = some (ktr' value) →
      paco4 (_sim L) r true b
        (runThreads prog thl
          (PartialMap.insert pstate (k1, k2) (some v), res)) tstate)
    (H : (thl0 ())[0]? = some
      (y <- ModTr.trans Any.t.{0}
          (SB.sandbox
            (msk_real (msk_scp [k1] msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (u <- trigger (E := pgE.{0}) (F := crisE.{0} «Σ»)
                  EventUnit.{0} (pgE.SPut (k1, k2) v) ;;
               Ret (E := crisE.{0} «Σ») value))) ;;
       ktr' y)) :
    paco4 (_sim L) r b' b
      (runThreads prog (thl0 ()) (pstate, res)) tstate := by
  get_put
  exact FINISH True.intro th H

-- Pins the sole `removeUB` branch through `unwrapU none` and `kill_by_ub`.
theorem removeUBTest
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (scopes : List String)
    (thl : List (Thread («Σ» := «Σ»)))
    (ktr : Nat → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (H : thl[0]? = some
      (x <- ModTr.trans Any.t.{0}
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (p <- unwrapU (E := crisE.{0} «Σ»)
                  (none : Option Nat) ;;
               ktr p))) ;;
       ktr' x)) :
    paco4 (_sim L) r b' b (runThreads prog thl st) tstate := by
  removeUB

-- Pins the `triggerUB` wrapper path and repeated collapse of nested
-- `impossibleU` binds before `kill_by_ub`.
theorem removeUBTriggerNestedTest
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (scopes : List String)
    (thl : List (Thread («Σ» := «Σ»)))
    (ktr : Nat → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} → Thread («Σ» := «Σ»))
    (tstate : L.state)
    (prog : String → Option (Any.t.{0} → Thread («Σ» := «Σ»)))
    (b b' : Bool) (st : lstateT.{0} (GRAUR «Σ»))
    (H : thl[0]? = some
      (x <- ModTr.trans Any.t.{0}
          (SB.sandbox
            (msk_real (msk_scp scopes msk_true))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
              (p <- triggerUB (E := crisE.{0} «Σ») ;;
               q <- Ret p ;;
               ktr q))) ;;
       ktr' x)) :
    paco4 (_sim L) r b' b (runThreads prog thl st) tstate := by
  removeUB

theorem transferRuleDirect
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : List (Thread («Σ» := «Σ»)))
    (thread : Thread («Σ» := «Σ»))
    (b₁ b₂ : Bool) (src : Beh.L.{0}) (tgt : L.state)
    (_SIDE : True)
    (EMPTY : thl = [])
    (LOOK : thl[0]? = some thread)
    (NEXT : ∀ thl' : List (Thread («Σ» := «Σ»)),
      thl' = [] → thl'[0]? = some thread → paco4 (_sim L) r b₁ b₂ src tgt) :
    paco4 (_sim L) r b₁ b₂ src tgt :=
  NEXT thl EMPTY LOOK

theorem transferRuleApplied
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thl : Unit → List (Thread («Σ» := «Σ»)))
    (thread : Thread («Σ» := «Σ»))
    (b₁ b₂ : Bool) (src : Beh.L.{0}) (tgt : L.state)
    (_SIDE : True)
    (EMPTY : thl () = [])
    (LOOK : (thl ())[0]? = some thread)
    (NEXT : ∀ thl' : Unit → List (Thread («Σ» := «Σ»)),
      thl' () = [] → (thl' ())[0]? = some thread →
        paco4 (_sim L) r b₁ b₂ src tgt) :
    paco4 (_sim L) r b₁ b₂ src tgt :=
  NEXT thl EMPTY LOOK

-- Pins `use_lemma`, Coq's outer direct-thread arm and inner direct rename arm.
example
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thread : Thread («Σ» := «Σ»))
    (b₁ b₂ : Bool) (src : Beh.L.{0}) (tgt : L.state)
    (Hbad : ([] : List (Thread («Σ» := «Σ»)))[0]? = some thread) :
    paco4 (_sim L) r b₁ b₂ src tgt := by
  let thl : List (Thread («Σ» := «Σ»)) := []
  have H : thl[0]? = some thread := by simpa [thl] using Hbad
  use_lemma transferRuleDirect
  subst th
  simp at H

-- Pins `use_lemma`, Coq's outer applied-thread arm and inner applied rename arm.
example
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thread : Thread («Σ» := «Σ»))
    (b₁ b₂ : Bool) (src : Beh.L.{0}) (tgt : L.state)
    (Hbad : ([] : List (Thread («Σ» := «Σ»)))[0]? = some thread) :
    paco4 (_sim L) r b₁ b₂ src tgt := by
  let thl0 : Unit → List (Thread («Σ» := «Σ»)) := fun _ => []
  have H : (thl0 ())[0]? = some thread := by simpa [thl0] using Hbad
  use_lemma transferRuleApplied
  have : th () = [] := by assumption
  rw [this] at H
  simp at H

-- Pins `use_next`, Coq's outer direct-thread arm and inner direct rename arm.
example
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thread : Thread («Σ» := «Σ»))
    (b₁ b₂ : Bool) (src : Beh.L.{0}) (tgt : L.state)
    (Hbad : ([] : List (Thread («Σ» := «Σ»)))[0]? = some thread) :
    paco4 (_sim L) r b₁ b₂ src tgt := by
  let thl : List (Thread («Σ» := «Σ»)) := []
  have H : thl[0]? = some thread := by simpa [thl] using Hbad
  use_next transferRuleDirect
  subst th
  simp at H

-- Pins `use_next`, Coq's outer applied-thread arm and inner applied rename arm.
example
    (L : Smallstep.semantics)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (thread : Thread («Σ» := «Σ»))
    (b₁ b₂ : Bool) (src : Beh.L.{0}) (tgt : L.state)
    (Hbad : ([] : List (Thread («Σ» := «Σ»)))[0]? = some thread) :
    paco4 (_sim L) r b₁ b₂ src tgt := by
  let thl0 : Unit → List (Thread («Σ» := «Σ»)) := fun _ => []
  have H : (thl0 ())[0]? = some thread := by simpa [thl0] using Hbad
  use_next transferRuleApplied
  have : th () = [] := by assumption
  rw [this] at H
  simp at H

end SimulationRules

end

end ClightPlus.SimTACTest
