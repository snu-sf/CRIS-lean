/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.ProofMode.HNormClasses
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Local-module transformer (CRIS port)

Lean port of `theories/modules/LModTr.v`.
-/

namespace CRIS

namespace LModTr

open itreeS
open scoped itreeS.ITreeNotations

@[rocq_alias LModTr.pure_state]
def pure_state {S : Type p} {E : itreeS.iEvent.{p, ev}} :
    E ~> Monads.stateT S (itree E) :=
  fun _ e s =>
    x <- ITree.trigger _ e ;;
    Ret (s, x)

@[rocq_alias LModTr.handle_stateE]
def handle_stateE {«Σ» : Type (g+1)} {E : CRIS.iEvent.{g}} :
    lstateE.{g} «Σ» ~> Monads.stateT (lstateT.{g} «Σ») (itree E) :=
  fun _ e glob =>
    match e with
    | lstateE.SUpdate run =>
        Ret (run glob)

@[rocq_alias LModTr.interp_stateE]
def interp_stateE {«Σ» : Type (g+1)} {E : CRIS.iEvent.{g}} :
    (R : Type r) → itree (lstateE.{g} «Σ» +' E) R →
      Monads.stateT (lstateT.{g} «Σ») (itree E) R :=
  itreeS.interp_state (itreeS.case_sum1 handle_stateE pure_state)

@[rocq_alias LModTr.ths_state]
abbrev ths_state.{g} {«Σ» : Type (g+1)} : Type (g+2) :=
  Nat × List (Citree.{g} (lmodE.{g} «Σ») Any.t.{g})

@[rocq_alias LModTr.handle_callE]
def handle_callE {«Σ» : Type (g+1)}
    (prog : String →
      Option (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g})) :
    ths_state.{g} ( «Σ» := «Σ» ) → itreeV (lstateE.{g} «Σ» +' coreE.{g})
      (ths_state.{g} ( «Σ» := «Σ» ) ⊕ Any.t.{g}) :=
  fun st =>
    let tid : Nat := st.1
    let ths : List (Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) := st.2
    match ths[tid]? with
    | none => itreeV_nvis (triggerUB (E := lstateE.{g} «Σ» +' coreE.{g}))
    | some itr =>
        match observe itr with
        | itreeF.RetF rv =>
            itreeV_nvis
              (if tid = 0 then
                Ret (Sum.inr rv)
              else
                triggerUB (E := lstateE.{g} «Σ» +' coreE.{g}))
        | itreeF.TauF itr' =>
            itreeV_nvis (Ret (Sum.inl (tid, ths.set tid itr')))
        | itreeF.VisF (sum1.inr1 e) k =>
            itreeV_vis e
              (fun v => Ret (Sum.inl (tid, ths.set tid (k v))))
        | itreeF.VisF (sum1.inl1 e) k =>
            itreeV_nvis
              (match e with
              | callE.Call fn arg =>
                  bd <- unwrapU (E := lstateE.{g} «Σ» +' coreE.{g}) (prog fn) ;;
                  Ret (Sum.inl
                    (tid, ths.set tid
                      (x <- bd arg ;;
                       Tau (k x))))
              | callE.Spawn fn arg =>
                  let new_tid := ths.length
                  bd <- unwrapU (E := lstateE.{g} «Σ» +' coreE.{g}) (prog fn) ;;
                  Ret (Sum.inl
                    (tid, (ths.set tid (k (ULift.up new_tid))) ++ [bd arg]))
              | callE.Yield tid' =>
                  Ret (Sum.inl (tid', ths.set tid (k PUnit.unit)))
              | callE.GetTid =>
                  Ret (Sum.inl (tid, ths.set tid (k (ULift.up tid)))))

@[rocq_alias LModTr.interp_callE]
def interp_callE {«Σ» : Type (g+1)}
    (prog : String →
      Option (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
    (itr : Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) :
    Citree.{g} (lstateE.{g} «Σ» +' coreE.{g}) Any.t.{g} :=
  iterV (handle_callE prog) ((0, [itr]) : ths_state.{g} ( «Σ» := «Σ» ))

@[rocq_alias LModTr.trans]
def trans {«Σ» : Type (g+1)}
    (prog : String →
      Option (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
    (itr : Citree.{g} (lmodE.{g} «Σ») Any.t.{g})
    (st : lstateT.{g} «Σ») :
    Citree.{g} coreE.{g} (lstateT.{g} «Σ» × Any.t.{g}) :=
  interp_stateE (E := coreE.{g}) Any.t.{g} (interp_callE prog itr) st

end LModTr

section HNORM_INSTANCES

open itreeS
open scoped itreeS.ITreeNotations

@[rocq_alias HNormContext_LModTr_interp_stateE]
instance {«Σ» : Type (g+1)} {E : CRIS.iEvent.{g}} {R : Type r}
    (itr : itree (lstateE.{g} «Σ» +' E) R) (st : lstateT.{g} «Σ») :
    HNormContext
      (LModTr.interp_stateE R itr st)
      (fun itr' => LModTr.interp_stateE R itr' st) itr where
  HNormContext_equal := rfl

@[rocq_alias HNormReduce_LModTr_state_ret]
instance (priority := default - 10) {«Σ» : Type (g+1)} {E : CRIS.iEvent.{g}}
    {R : Type r} (x : R) (st : lstateT.{g} «Σ») :
    HNormReduce
      (fun itr : itree (lstateE.{g} «Σ» +' E) R =>
        LModTr.interp_stateE R itr st)
      (Ret x) (Ret (st, x)) false where
  HNormReduce_equal := by
    unfold LModTr.interp_stateE
    apply itreeS.interp_state_ret

@[rocq_alias HNormReduce_LModTr_state_tau]
instance (priority := default - 10) {«Σ» : Type (g+1)} {E : CRIS.iEvent.{g}}
    {R : Type r} (itr : itree (lstateE.{g} «Σ» +' E) R)
    (st : lstateT.{g} «Σ») :
    HNormReduce
      (fun itr' : itree (lstateE.{g} «Σ» +' E) R =>
        LModTr.interp_stateE R itr' st)
      (Tau itr) (Tau (LModTr.interp_stateE R itr st)) false where
  HNormReduce_equal := by
    unfold LModTr.interp_stateE
    apply itreeS.interp_state_tau

@[rocq_alias HNormReduce_LModTr_state_vis]
instance (priority := default - 20) {«Σ» : Type (g+1)} {E : CRIS.iEvent.{g}}
    {X : Type (g+1)} {R : Type r} (e : (lstateE.{g} «Σ» +' E) X)
    (k : X → itree (lstateE.{g} «Σ» +' E) R) (st : lstateT.{g} «Σ») :
    HNormReduce
      (fun itr : itree (lstateE.{g} «Σ» +' E) R =>
        LModTr.interp_stateE R itr st)
      (Vis e k)
      (sx <- (itreeS.case_sum1 LModTr.handle_stateE LModTr.pure_state) X e st ;;
       Tau (LModTr.interp_stateE R (k sx.2) sx.1)) true where
  HNormReduce_equal := by
    unfold LModTr.interp_stateE
    apply itreeS.interp_state_vis

@[rocq_alias HNormReduce_LModTr_state_unwrapUK]
instance (priority := default - 15) {«Σ» : Type (g+1)} {E : CRIS.iEvent.{g}}
    {X : Type u} {R : Type r} [coreE.{g} -< E] (x : Option X)
    (k : X → itree (lstateE.{g} «Σ» +' E) R) (st : lstateT.{g} «Σ») :
    HNormReduce
      (fun itr : itree (lstateE.{g} «Σ» +' E) R =>
        LModTr.interp_stateE R itr st)
      (unwrapUK x k)
      (LModTr.interp_stateE R
        (match x with
        | some y => k y
        | none => impossibleU)
        st) true where
  HNormReduce_equal := by
    unfold unwrapUK
    rfl

@[rocq_alias HNormReduce_LModTr_state_bind]
instance (priority := default - 30) {«Σ» : Type (g+1)} {E : CRIS.iEvent.{g}}
    {A : Type u} {R : Type r} (itr : itree (lstateE.{g} «Σ» +' E) A)
    (k : A → itree (lstateE.{g} «Σ» +' E) R) (st : lstateT.{g} «Σ») :
    HNormReduce
      (fun itr' : itree (lstateE.{g} «Σ» +' E) R =>
        LModTr.interp_stateE R itr' st)
      (itr >>= k)
      (sx <- LModTr.interp_stateE A itr st ;;
       LModTr.interp_stateE R (k sx.2) sx.1) false where
  HNormReduce_equal := by
    unfold LModTr.interp_stateE
    apply itreeS.interp_state_bind

end HNORM_INSTANCES

end CRIS
