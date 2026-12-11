/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.Atomic

@[expose] public section

/-! # Focused regression tests for scheduler atomic tactics -/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option quotPrecheck false

noncomputable section

section Unfold

universe u rs rt

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]

variable (fl_s : GMap fname (Option (fbody.{u+1} «Σ»)))
variable (fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
variable (Ist : iProp «Σ»)
variable (g : isim_rel.{u+1,rs,rt} «Σ»)
variable {R_s : Type rs} {R_t : Type rt}
variable (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
variable (ps pt : Bool) (ret_s : R_s) (ret_t : R_t)

example :
    RR ret_s ret_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
      ((∅, ∅) : CoPset × CoPset) g R_s R_t RR ps pt
      (iterC (E := crisE.{u+1} «Σ») (R := R_s) (I := Unit)
        (fun _ => Ret (E := crisE.{u+1} «Σ») (Sum.inr ret_s)) PUnit.unit)
      (Ret (E := crisE.{u+1} «Σ») ret_t) := by
  iintro H
  aUnfoldS
  simp only [ITree.on_left]
  cStepsS
  cStep
  iexact H

example :
    RR ret_s ret_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
      ((∅, ∅) : CoPset × CoPset) g R_s R_t RR ps pt
      (Ret (E := crisE.{u+1} «Σ») ret_s)
      (iterC (E := crisE.{u+1} «Σ») (R := R_t) (I := Unit)
        (fun _ => Ret (E := crisE.{u+1} «Σ») (Sum.inr ret_t)) PUnit.unit) := by
  iintro H
  aUnfoldT
  simp only [ITree.on_left]
  cStepsT
  cStep
  iexact H

end Unfold

section StepSource

universe u rt

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]

variable {X X2 : Type (u+2)} {R_t : Type rt}
variable (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
variable (Ist : iProp «Σ») (E1 E2 : CoPset)
variable (g : isim_rel.{u+1,u+2,rt} «Σ»)
variable (RR : retr_type.{u+1,u+2,rt} «Σ» Any.t.{u+1} R_t)
variable (ps pt : Bool)
variable (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
variable (body : Namespace → X →
  itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X2))
variable (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
variable (itr_t : itree (crisE.{u+1} «Σ») R_t)

example (arg : X) :
    iprop(∀ (N : Namespace) (x : X),
      ⌜x = arg⌝ -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        (E1 ∪ ↑N, E2 ∪ ↑N) g (Any.t.{u+1} × X2) R_t
        (fun ret_s ret_t => iprop(
          o=> winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (E1 ∪ ↑N, E2 ∪ ↑N) ∗
              Q N x ret_s.2 ret_s.1 ∗ RR ret_s.1 ret_t))
        true pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (body N x)))
        itr_t) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
      Any.t.{u+1} R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (fun _ x => iprop(⌜x = arg⌝)) body Q)))
      itr_t := by
  iintro Hsim
  aStepS (N x) ->
  ihave Hsim := Hsim $$ %N %arg
  iapply Hsim
  ipure_intro
  rfl

end StepSource

section StepAtomic

universe u

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]

variable {X_s X_t R_s R_t : Type (u+2)}
variable (N_s N_t : Namespace)
variable (αP_s : X_s → iProp «Σ»)
variable (αQ_s : X_s → Any.t.{u+1} → iProp «Σ»)
variable (αP_t : X_t → iProp «Σ»)
variable (αQ_t : X_t → Any.t.{u+1} → iProp «Σ»)
variable (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
variable (Ist : iProp «Σ») (ps pt : Bool) (E : CoPset)
variable (g : isim_rel.{u+1,u+2,u+2} «Σ»)
variable (RR : retr_type.{u+1,u+2,u+2} «Σ» R_s R_t)
variable (ktr_s : Any.t.{u+1} × X_s → itree (crisE.{u+1} «Σ») R_s)
variable (ktr_t : Any.t.{u+1} × X_t → itree (crisE.{u+1} «Σ») R_t)
variable (msk_s msk_t : emask.{u+1} «Σ»)
variable (sp_s sp_t : specmap.{u+1} «Σ»)
variable (Hsps :
  PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
variable (Hspt :
  PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
variable (Himg : img_msk msk_t)
variable (Hcall :
  msk_t Any.t.{u+1}
    (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
      (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
variable (HN : (↑N_t : CoPset) ⊆ (↑N_s : CoPset))
variable (HE : E = (↑N_s : CoPset) \ (↑N_t : CoPset))

example :
    iprop(Ist ∗
      ∃ n : Nat,
        atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (X_pub_s := X_s) (X_pub_t := X_t)
          n E E ∅ αP_s αP_t αQ_t αQ_s
          (fun x_s x_t ret_s ret_t => iprop(
            Ist -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
              R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield_namespace (E := crisE.{u+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β) (some N_s))) ;;;
               ktr_s (ret_s, x_s))
              (ktr_t (ret_t, x_t))))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR ps pt
      (retx_s <- SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            N_s αP_s αQ_s)) ;;
       ktr_s retx_s)
      (retx_t <- SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            N_t αP_t αQ_t)) ;;
       ktr_t retx_t) := by
  iintro H
  aStep

end StepAtomic

section ForceTarget

universe u

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]

variable {X X2 R_s R_t : Type (u+2)}
variable (N : Namespace) (x_t : X)
variable (P : Namespace → X → iProp «Σ»)
variable (body : Namespace → X →
  itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X2))
variable (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
variable (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
variable (Ist : iProp «Σ») (E : CoPset)
variable (g : isim_rel.{u+1,u+2,u+2} «Σ»)
variable (RR : retr_type.{u+1,u+2,u+2} «Σ» R_s R_t)
variable (ps pt : Bool) (itr_s : itree (crisE.{u+1} «Σ») R_s)
variable (msk_t : emask.{u+1} «Σ») (sp_t : specmap.{u+1} «Σ»)
variable (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
variable (Ht : ∀ T : Type (u+2),
  msk_t T (subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») T
    (coreE.Take T)) = true)
variable (Ha : ∀ P0 : iProp «Σ»,
  msk_t EventUnit.{u+1}
    (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
      EventUnit.{u+1} (agE.Assume P0)) = true)
variable (HN : (↑N : CoPset) ⊆ E)

example :
    iprop(P N x_t ∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        (E \ ↑N, E \ ↑N) g R_s R_t RR ps true itr_s
        (retx2 <- SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (body N x_t)) ;;
         trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1}
            (agE.Guarantee (iprop(
              winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                ((↑N : CoPset), (↑N : CoPset)) ∗
              Q N x_t retx2.2 retx2.1) : iProp «Σ»)) ;;;
         ktr_t retx2.1)) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR ps pt itr_s
      (ret <- SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            P body Q)) ;;
       ktr_t ret) := by
  iintro H
  icases H with ⟨HP, Hsim⟩
  aForceT N with HP

end ForceTarget

section ForceTargetAfterYield

universe u

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»] [schGS Γ «Σ» α]

variable {X X2 R_s R_t : Type (u+2)}
variable (P : Namespace → X → iProp «Σ»)
variable (αP : Namespace → X → X2 → iProp «Σ»)
variable (αQ : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
variable (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
variable (N : Namespace) (x_t : X)
variable (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
variable (Ist : iProp «Σ») (ps pt : Bool) (E : CoPset)
variable (mtid stid : Nat)
variable (g : isim_rel.{u+1,u+2,u+2} «Σ»)
variable (RR : retr_type.{u+1,u+2,u+2} «Σ» R_s R_t)
variable (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
variable (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
variable (msk_s msk_t : emask.{u+1} «Σ»)
variable (sp_s sp_t : specmap.{u+1} «Σ»)
variable (Hsps :
  PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) =
    fsp_some (fspec_to_rel
      (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) E)))
variable (Hspt :
  PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
variable (Himg : img_msk msk_t)
variable (Hcall :
  msk_t Any.t.{u+1}
    (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
      (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
variable (HN : (↑N : CoPset) ⊆ E)

example :
    iprop(
      Ist ∗
      SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        mtid stid ∗
      P N x_t ∗
      ∃ n : Nat,
        atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (X_pub_s := EventUnit.{u+1}) (X_pub_t := X2)
          n (E \ (↑N : CoPset)) (E \ (↑N : CoPset)) ∅
          (fun _ : EventUnit.{u+1} => iprop(emp))
          (fun x2 => αP N x_t x2)
          (fun x2 ret => αQ N x_t x2 ret)
          (fun _ _ => iprop(emp))
          (fun _ x2 _ ret => iprop(
            Ist -∗
            SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              mtid stid -∗
            Q N x_t x2 ret -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
              R_s R_t RR true true
              (u0 <- SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield (E := crisE.{u+1} «Σ»))) ;;
               ktr_s u0)
              (ktr_t ret)))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR ps pt
      (u0 <- SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) ;;
       ktr_s u0)
      (ret <- SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            P
            (fun N x => atomic_update_sem (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) N
              (fun x2 => αP N x x2)
              (fun x2 ret => αQ N x x2 ret))
            Q)) ;;
       ktr_t ret) := by
  iintro H
  icases H with ⟨IST, hTid, HP, HAU⟩
  aForceT N with HP

end ForceTargetAfterYield

section ForceTargetAfterNamespaceYield

universe u

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]

variable {X X2 R_s R_t : Type (u+2)}
variable (P : Namespace → X → iProp «Σ»)
variable (αP : Namespace → X → X2 → iProp «Σ»)
variable (αQ : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
variable (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
variable (N_s N_t : Namespace)
variable (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
variable (Ist : iProp «Σ») (ps pt : Bool)
variable (g : isim_rel.{u+1,u+2,u+2} «Σ»)
variable (RR : retr_type.{u+1,u+2,u+2} «Σ» R_s R_t)
variable (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
variable (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
variable (msk_s msk_t : emask.{u+1} «Σ»)
variable (sp_s sp_t : specmap.{u+1} «Σ»)
variable (Hsps :
  PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
variable (Hspt :
  PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
variable (Himg : img_msk msk_t)
variable (Hcall :
  msk_t Any.t.{u+1}
    (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
      (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
variable (HN : (↑N_t : CoPset) ⊆ (↑N_s : CoPset))

example :
    iprop(
      Ist ∗
      ∃ x_t, P N_t x_t ∗
      ∃ n : Nat,
        atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (X_pub_s := EventUnit.{u+1}) (X_pub_t := X2)
          n ((↑N_s : CoPset) \ (↑N_t : CoPset))
            ((↑N_s : CoPset) \ (↑N_t : CoPset)) ∅
          (fun _ : EventUnit.{u+1} => iprop(emp))
          (fun x2 => αP N_t x_t x2)
          (fun x2 ret => αQ N_t x_t x2 ret)
          (fun _ _ => iprop(emp))
          (fun _ x2 _ ret => iprop(
            Ist -∗
            Q N_t x_t x2 ret -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
              ((↑N_s : CoPset), (↑N_s : CoPset)) g R_s R_t RR true true
              (u0 <- SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield_namespace (E := crisE.{u+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β) (some N_s))) ;;
               ktr_s u0)
              (ktr_t ret)))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
      ((↑N_s : CoPset), (↑N_s : CoPset)) g R_s R_t RR ps pt
      (u0 <- SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ»)
            («Σ» := «Σ») (α := α) (β := β) (some N_s))) ;;
       ktr_s u0)
      (ret <- SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            P
            (fun N x => atomic_update_sem (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) N
              (fun x2 => αP N x x2)
              (fun x2 ret => αQ N x x2 ret))
            Q)) ;;
       ktr_t ret) := by
  iintro H
  icases H with ⟨IST, %x_t, HP, HAU⟩
  aForceT N_t with HP

end ForceTargetAfterNamespaceYield

section AddYield

universe u

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]

variable {X2 R_t : Type (u+2)}
variable (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
variable (Ist : iProp «Σ») (E : CoPset)
variable (g : isim_rel.{u+1,u+2,u+2} «Σ»)
variable (RR : retr_type.{u+1,u+2,u+2} «Σ» (Any.t.{u+1} × X2) R_t)
variable (ps pt : Bool)
variable (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
variable (N : Namespace)
variable (αP : X2 → iProp «Σ») (αQ : X2 → Any.t.{u+1} → iProp «Σ»)
variable (itr_t : itree (crisE.{u+1} «Σ») R_t)

example :
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      (Any.t.{u+1} × X2) R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) (some N))) ;;;
       SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            N αP αQ)))
      itr_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      (Any.t.{u+1} × X2) R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            N αP αQ)))
      itr_t := by
  iintro H
  aAddY
  iexact H

end AddYield

end
end CRIS
