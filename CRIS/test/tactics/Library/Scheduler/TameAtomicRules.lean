/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import CRIS.Library.Scheduler.TameAtomicRules

namespace CRIS

open Iris Iris.Discrete BI Iris.Std Iris.ProofMode

universe g v
variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]
variable {X_s X_t : Type (g+2)}
variable {A : Type v}
variable (n : Nat) (Ew Eo Ei : CoPset) (Ist B : iProp «Σ»)
variable (P : X_t → iProp «Σ») (Q K : X_t → Any.t.{g+1} → iProp «Σ»)

-- Opening a fixed invariant in a relational accessor exposes both indices.
example (Pinv : iProp «Σ») (Pout Pclose : A → iProp «Σ») [Persistent Pinv]
    [IstInvAccess Pinv Ist Pout Pclose] (HE : Ei ⊆ Eo)
    (R : X_s → X_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (S : X_s → Any.t.{g+1} → iProp «Σ») :
    iprop(Pinv ∗
      (∀ (st : X_s) (a : A), Pout a ∗ (Pclose a -∗ Ist) -∗
        ∃ x, P x ∗
        ((P x =|n,Ew|={Eo}=∗ Ist ∗ B) ∧
         (∀ ret, Q x ret o==∗ ∃ ret_s, S st ret_s ∗ =|n,Ew|={Eo}=> R st x ret_s ret)))) ⊢
    atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei (fun _ : X_s => Ist) P B Q S R := by
  iintro ⟨#Hinv, H⟩
  iinv Hinv with Hout Hclose
  rename_i sx
  iapply H $$ %sx.1 %sx.2
  iframe

-- The simplified instance leaves the accessor witness alone.
example (Pinv : iProp «Σ») (Pout Pclose : A → iProp «Σ») [Persistent Pinv]
    [IstInvAccess Pinv Ist Pout Pclose] (HE : Ei ⊆ Eo) :
    iprop(Pinv ∗
      (∀ a : A, Pout a ∗ (Pclose a -∗ Ist) -∗
        ∃ x, P x ∗
        ((P x =|n,Ew|={Eo}=∗ Ist ∗ B) ∧
         (∀ ret, Q x ret o==∗ =|n,Ew|={Eo}=> K x ret)))) ⊢
    atomicAccSimple (Γ := Γ) (α := α) (β := β) n Ew Eo Ei Ist P B Q K := by
  iintro ⟨#Hinv, H⟩
  iinv Hinv with Hout Hclose
  rename_i a
  iapply H $$ %a
  iframe

-- Small witnesses are also available through Iris's native instance.
example (Pinv : iProp «Σ») (Pout Pclose : Nat → iProp «Σ») [Persistent Pinv]
    [IstInvAccess Pinv Ist Pout Pclose] :
    ElimInv (Ei ⊆ Eo) Nat Pinv iprop(True) Pout true (some (fun a => iprop(Pclose a -∗ Ist)))
      (atomicAccSimple (Γ := Γ) (α := α) (β := β) n Ew Eo Ei Ist P B Q K)
      (fun _ => iprop(∃ x, P x ∗
        ((P x =|n,Ew|={Eo}=∗ Ist ∗ B) ∧
         (∀ ret, Q x ret o==∗ =|n,Ew|={Eo}=> K x ret)))) := by
  infer_instance

-- Simple accessors retain Ist for abort and pass it to the commit continuation.
example (HE : Ei ⊆ Eo) :
    iprop(∃ x, P x ∗
      ((P x =|n,Ew|={Eo}=∗ B) ∧
       (∀ ret, Q x ret o==∗ =|n,Ew|={Eo}=> (Ist -∗ K x ret)))) ⊢
    atomicAccSimple (Γ := Γ) (α := α) (β := β) n Ew Eo Ei Ist P B Q K := by
  iintro H
  tAaccIntro
  iexact H

-- A mask that needs a separate argument remains the first subgoal.
example (HE : True → Ei ⊆ Eo) :
    iprop(∃ x, P x ∗
      ((P x =|n,Ew|={Eo}=∗ B) ∧
       (∀ ret, Q x ret o==∗ =|n,Ew|={Eo}=> (Ist -∗ K x ret)))) ⊢
    atomicAccSimple (Γ := Γ) (α := α) (β := β) n Ew Eo Ei Ist P B Q K := by
  iintro H
  tAaccIntro
  · exact HE trivial
  · iexact H

-- Relational accessor with source post emp hides st and keeps the context.
example (HE : Ei ⊆ Eo)
    (R : X_s → X_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ») :
    iprop(∃ x, P x ∗
      ((P x =|n,Ew|={Eo}=∗ emp ∗ B) ∧
       (∀ ret, Q x ret o==∗ ∃ r, emp ∗
         =|n,Ew|={Eo}=> ∀ st, Ist -∗ R st x r ret))) ⊢
    atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei (fun _ : X_s => Ist) P B Q
      (fun _ _ => iprop(emp)) R := by
  iintro H
  tAaccIntro
  iexact H

-- Failure at the emp premise is final. A general accessor would open here.
/-- error: tAaccIntro: source post is not discharged by emp -/
#guard_msgs in
example (R : X_s → X_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (S : X_s → Any.t.{g+1} → iProp «Σ») :
    atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei (fun _ : X_s => Ist) P B Q S R ⊢
    atomicAcc (Γ := Γ) (α := α) (β := β) n Ew Eo Ei (fun _ : X_s => Ist) P B Q S R := by
  iintro H
  tAaccIntro

-- The final catch-all rejects a non-accessor.
/-- error: tAaccIntro: goal is not a target tame-update accessor -/
#guard_msgs in
example : Ist ⊢ Ist := by
  iintro H
  tAaccIntro

section Force

open itreeS
open scoped itreeS.ITreeNotations

universe rs rt
variable [crisG Γ «Σ» α β τ] [stateGS «Σ»] [schGS Γ «Σ» α]
variable (P' Q' : X_t → Any.t.{g+1} → iProp «Σ») (arg : Any.t.{g+1})
variable (fls flt : GMap fname (fbody.{g+1} «Σ»))
variable {R_s : Type rs} {R_t : Type rt}
variable (E : CoPset) (G : isim_rel.{g+1,rs,rt} «Σ»)
variable (RR : retr_type.{g+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
variable (ktr_s : Unit → itree (crisE.{g+1} «Σ») R_s)
variable (ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
variable (msk_s msk_t : emask.{g+1} «Σ») (sp_s sp_t : specmap.{g+1} «Σ»)

-- The bare update branch recognizes the nested target under the bind, solves
-- the four side conditions, and opens a simple accessor with n = 0.
example
    (HyS : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{g})) = none)
    (HyT : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{g})) = none)
    (Hmsk : tame_update_msk msk_t)
    (HyTcall : msk_t _ (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
      Any.t.{g+1} (callE.Call (fn_name SchHdr.yield.{g}) Sch.yieldArg)) = true)
    (openUpdate : B ⊢
      atomicAccSimple (Γ := Γ) (α := α) (β := β) 0 E E ∅ Ist
        (fun x => P' x arg) B Q' (fun _ ret =>
          wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR true true
            (SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield (E := crisE.{g+1} «Σ»))) >>= ktr_s)
            (SB.sandbox msk_t
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                (Sch.yield (E := crisE.{g+1} «Σ»))) ;;;
             (SB.sandbox msk_t
               (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (Ret ret)) >>= ktr_t)))) :
    iprop(Ist ∗ B) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{g+1} «Σ»))) >>= ktr_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (tame_update P' Q' arg)) >>= ktr_t) := by
  iintro ⟨HI, HB⟩
  tForceT
  iapply openUpdate
  iexact HB

variable (its : itree (crisE.{g+1} «Σ») R_s) (itt : itree (crisE.{g+1} «Σ») R_t)

-- A binary relation can be normalized but is not the wsim head.
/-- error: tForceT: unsupported simulation goal -/
#guard_msgs in
example (rel : itree (crisE.{g+1} «Σ») R_s → itree (crisE.{g+1} «Σ») R_t → iProp «Σ») :
    rel its itt ⊢ rel its itt := by
  iintro H
  run_tac tForceTUpdate false
  tForceT

-- Strict and non-strict fallback when the target is not a bind.
/-- error: tForceT: unsupported target computation -/
#guard_msgs in
example :
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps pt its itt ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps pt its itt := by
  iintro H
  run_tac tForceTUpdate false
  tForceT

-- A bound non-update delegates to the default prophecy hook.
/-- error: tForceT: target head is not a supported tame update -/
#guard_msgs in
example (body : fbody.{g+1} «Σ») :
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps pt its
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (body arg)) >>= ktr_t) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps pt its
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (body arg)) >>= ktr_t) := by
  iintro H
  run_tac tForceTUpdate false
  tForceT

-- A known update with a bad source commits even in non-strict dispatch.
example :
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps pt its
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (tame_update P' Q' arg)) >>= ktr_t) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps pt its
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (tame_update P' Q' arg)) >>= ktr_t) := by
  iintro H
  fail_if_success run_tac tForceTUpdate false
  iexact H

-- The triple form keeps its precondition as the first goal and leaves the
-- non-update body and return choice to the continuation.
example (body : fbody.{g+1} «Σ») (x : X_t)
    (post : X_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (cont : ∀ R : X_t → iProp «Σ», R x ⊢
      wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps true its
        (y <- SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (body arg)) ;;
         ret <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
           Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
         trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
           (agE.Guarantee (iprop(∀ x, R x -∗ |==> post x y ret) : iProp «Σ»)) ;;;
         ktr_t ret)) :
    iprop(□ P' x arg) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps pt its
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (tame_triple P' post body arg)) >>= ktr_t) := by
  iintro #HP
  tForceT x as HR
  · iexact HP
  · rename_i R
    specialize cont R
    simp only [itreeS.trigger, ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l] at cont
    iapply cont
    iexact HR

-- With a supported body the triple variant opens an accessor and keeps
-- exactly R x as the retry condition after framing away Ist.
example (x : X_t) (post : X_t → Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»)
    (HyS : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{g})) = none)
    (HyT : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{g})) = none)
    (Hmsk : tame_update_msk msk_t)
    (HyTcall : msk_t _ (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
      Any.t.{g+1} (callE.Call (fn_name SchHdr.yield.{g}) Sch.yieldArg)) = true)
    (cont : ∀ R : X_t → iProp «Σ», R x ⊢
      atomicAccSimple (Γ := Γ) (α := α) (β := β) 0 E E ∅ Ist
        (fun a => P' a arg) (R x) Q' (fun _ ret =>
          wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR true true
            (SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield (E := crisE.{g+1} «Σ»))) >>= ktr_s)
            (SB.sandbox msk_t
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                (Sch.yield (E := crisE.{g+1} «Σ»))) ;;;
             y <- SB.sandbox msk_t
               (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (Ret ret)) ;;
             r <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
               Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
             trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
               (agE.Guarantee (iprop(∀ a, R a -∗ |==> post a y r) : iProp «Σ»)) ;;;
             ktr_t r))) :
    iprop((□ P' x arg) ∗ Ist) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) G R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{g+1} «Σ»))) >>= ktr_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (tame_triple P' post (tame_update P' Q') arg)) >>= ktr_t) := by
  iintro ⟨#HP, HI⟩
  tForceT x as HR
  · iexact HP
  · rename_i R
    specialize cont R
    simp only [itreeS.trigger, ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l] at cont
    iapply cont
    iexact HR

end Force

end CRIS
