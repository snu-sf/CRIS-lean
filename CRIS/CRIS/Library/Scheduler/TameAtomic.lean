/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.SchTactics
public import CRIS.IrisSystem.Atomic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Tamed triples and atomic updates

Lean port of the specifications and simulation rules in
`library/scheduler/TameAtomic.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

noncomputable section

universe u rs rt

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}

@[rocq_alias tame_triple]
def tame_triple {X Y : Type (u+2)}
    (P : X → Any.t.{u+1} → iProp «Σ»)
    (Q : X → Y → Any.t.{u+1} → iProp «Σ»)
    (body : Any.t.{u+1} → itree (crisE.{u+1} «Σ») Y) : fbody.{u+1} «Σ» :=
  fun arg =>
    res <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (GRAUR «Σ») (coreE.Choose (GRAUR «Σ»)) ;;
    R <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (X → iProp «Σ») (coreE.Choose (X → iProp «Σ»)) ;;
    trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
      (agE.Guarantee (iprop(∀ x, P x arg -∗ |==> (Own res ∗ R x)) : iProp «Σ»)) ;;;
    trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
      (agE.AssumeRes res) ;;;
    y <- body arg ;;
    ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (coreE.Choose Any.t.{u+1}) ;;
    trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
      (agE.Guarantee (iprop(∀ x, R x -∗ |==> Q x y ret) : iProp «Σ»)) ;;;
    Ret (E := crisE.{u+1} «Σ») ret

attribute [irreducible] tame_triple

@[rocq_alias fbody_trivial_yield]
def fbody_trivial_yield : fbody.{u+1} «Σ» :=
  fun _arg =>
    Sch.yield (E := crisE.{u+1} «Σ») ;;;
    trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (coreE.Choose Any.t.{u+1})

@[rocq_alias tame_update]
def tame_update {X : Type (u+2)}
    (P Q : X → Any.t.{u+1} → iProp «Σ») : fbody.{u+1} «Σ» :=
  fun arg => yield_iter (E := crisE.{u+1} «Σ») (fun arg =>
    abt <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (ULift.{u+2,0} Bool) (coreE.Choose (ULift.{u+2,0} Bool)) ;;
    res <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (GRAUR «Σ») (coreE.Choose (GRAUR «Σ»)) ;;
    if abt.down then
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.Guarantee (iprop(∀ x, P x arg -∗ |==> (Own res ∗ P x arg)) : iProp «Σ»)) ;;;
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.AssumeRes res) ;;;
      Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} ⊕ Any.t.{u+1}) (Sum.inl arg)
    else
      ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
        Any.t.{u+1} (coreE.Choose Any.t.{u+1}) ;;
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.Guarantee (iprop(∀ x, P x arg -∗ |==> (Own res ∗ Q x ret)) : iProp «Σ»)) ;;;
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.AssumeRes res) ;;;
      Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} ⊕ Any.t.{u+1}) (Sum.inr ret)
  ) arg

attribute [irreducible] tame_update

@[rocq_alias tame_update_msk]
def tame_update_msk (msk : emask.{u+1} «Σ») : Prop :=
  (∀ T : Type (u+2),
      msk _ (subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») T
        (coreE.Choose T)) = true) ∧
  (∀ r : GRAUR «Σ»,
      msk _ (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.AssumeRes r)) = true) ∧
  (∀ P : iProp «Σ»,
      msk _ (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.Guarantee P)) = true)

@[rocq_alias img_msk_tame_update_msk]
theorem img_msk_tame_update_msk (msk : emask.{u+1} «Σ») :
    img_msk msk → tame_update_msk msk := by
  rintro ⟨_, Hchoose, _, HassumeRes, Hguarantee⟩
  exact ⟨Hchoose, HassumeRes, Hguarantee⟩

variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ] [hstate : stateGS «Σ»]

@[rocq_alias tame_triple_src]
theorem tame_triple_src
    {X Y : Type (u+2)}
    (P : X → Any.t.{u+1} → iProp «Σ»)
    (Q : X → Y → Any.t.{u+1} → iProp «Σ»)
    (body : Any.t.{u+1} → itree (crisE.{u+1} «Σ») Y)
    (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E1 E2 : CoPset)
    (g : isim_rel.{u+1,u+2,rt} «Σ») {R_t : Type rt}
    (RR : retr_type.{u+1,u+2,rt} «Σ» Any.t.{u+1} R_t) (ps pt : Bool)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (itt : itree (crisE.{u+1} «Σ») R_t) :
    iprop(∃ (R1 : iProp «Σ») (R2 : X → iProp «Σ»),
      (∀ x, P x arg -∗ |==> (R1 ∗ R2 x)) ∗
      precise R1 ∗
      (R1 -∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g Y R_t
          (fun y ret_t => iprop(∃ ret,
            (∀ x, R2 x -∗ |==> Q x y ret) ∗ RR ret ret_t))
          true pt
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (body arg)))
          itt)) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g Any.t.{u+1} R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (tame_triple P Q body arg)))
      itt := by
  iintro ⟨%R1, %R2, HP, Hprec, Cont⟩
  iunfold precise in Hprec
  icases Hprec with #Hprec
  icases Hprec with ⟨%res, #HR, #HR2⟩
  unfold tame_triple
  cForceS res
  cForceS R2
  cForceS
  isplitl [HP]
  · iintro %x Hpx
    imod HP $$ %x Hpx with ⟨H1, H2⟩
    isplitl [H1]
    · iapply HR2 $$ H1
    · iexact H2
  · cNormS
    iapply wsim_assume_res_src
    iintro Hres
    imod HR $$ Hres with H1
    rw (occs := .pos [2]) [← itreeS.bind_ret_r itt]
    cNormS
    let QQ : retr_type.{u+1,u+2,rt} «Σ» Y R_t :=
      fun y ret_t => iprop(∃ ret, (∀ x, R2 x -∗ |==> Q x y ret) ∗ RR ret ret_t)
    iapply (wsim_bind (QQ := QQ))
    isplitl [Cont H1]
    · iapply Cont $$ H1
    · iintro %y %ret_t ⟨%ret, Hpost, HRR⟩
      cForceS ret
      cForceS
      isplitl [Hpost]
      · iexact Hpost
      · cNormS
        iapply wsim_ret
        iexact HRR

@[rocq_alias tame_triple_src_pure]
theorem tame_triple_src_pure
    {X Y : Type (u+2)} (R : Prop)
    (P : X → Any.t.{u+1} → iProp «Σ»)
    (Q : X → Y → Any.t.{u+1} → iProp «Σ»)
    (body : Any.t.{u+1} → itree (crisE.{u+1} «Σ») Y)
    (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E1 E2 : CoPset)
    (g : isim_rel.{u+1,u+2,rt} «Σ») {R_t : Type rt}
    (RR : retr_type.{u+1,u+2,rt} «Σ» Any.t.{u+1} R_t) (ps pt : Bool)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (itt : itree (crisE.{u+1} «Σ») R_t) :
    iprop((∀ x, P x arg -∗ |==> ⌜R⌝) ∗
      (⌜R⌝ -∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g Any.t.{u+1} R_t RR ps pt
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (tame_triple P Q body arg)))
          itt)) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g Any.t.{u+1} R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (tame_triple P Q body arg)))
      itt := by
  iintro ⟨PR, Cont⟩
  by_cases hR : R
  · iapply Cont
    ipure_intro
    exact hR
  · iapply tame_triple_src
    iexists (iprop(⌜False⌝) : iProp «Σ»)
    iexists (fun _ : X => (iprop(True) : iProp «Σ»))
    isplitl [PR]
    · iintro %x HP
      imod PR $$ %x HP with %h
      exact (hR h).elim
    · isplitl []
      · let _ : inG OwnERA Γ.toGRA := hinv.toinvGpreS.invGpreS_E
        let _ : inG OwnERA «Σ» := in_subG_general Γ «Σ» (M := OwnERA)
        iapply (precise_pure («Σ» := «Σ») False)
      · iintro %h
        exact h.elim

@[rocq_alias tame_triple_tgt]
theorem tame_triple_tgt
    {X Y : Type (u+2)}
    (P : X → Any.t.{u+1} → iProp «Σ»)
    (Q : X → Y → Any.t.{u+1} → iProp «Σ»)
    (body : Any.t.{u+1} → itree (crisE.{u+1} «Σ») Y)
    (arg : Any.t.{u+1}) (x : X)
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E1 E2 : CoPset)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
    (its : itree (crisE.{u+1} «Σ») R_s)
    (msk_t : emask.{u+1} «Σ») (sp_t : specmap.{u+1} «Σ»)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t) :
    ⊢@{iProp «Σ»} iprop(
      P x arg -∗
      (∀ R : X → iProp «Σ», R x -∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g R_s R_t RR ps true
          its
          (y <- SB.sandbox msk_t
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (body arg)) ;;
           ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
             Any.t.{u+1} (coreE.Choose Any.t.{u+1}) ;;
           trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
             (agE.Guarantee (iprop(∀ x, R x -∗ |==> Q x y ret) : iProp «Σ»)) ;;;
           ktr_t ret)) -∗
      wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g R_s R_t RR ps pt
        its
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (tame_triple P Q body arg)) >>= ktr_t)) := by
  iintro HP Hcont
  unfold tame_triple
  cNormT
  iapply wsim_choose_tgt
  iintro %res
  cNormT
  iapply wsim_choose_tgt
  iintro %R
  cNormT
  iapply wsim_guarantee_tgt
  iintro GRT
  imod GRT $$ %x HP with ⟨Hres, HR⟩
  cNormT
  iapply wsim_assume_res_tgt
  isplitl [Hres]
  · iexact Hres
  · cNormT
    simp only [SRed.vis_agE, SRed.vis_coreE, SRed.ret]
    simp only [SBRed.vis, SB.msk_default, subevent_ag_cris_eq,
      subevent_core_cris_eq, Bool.or_true, Bool.cond_true, SBRed.ret, itreeS.bind_ret_l,
      itreeS.bind_vis]
    ieval (simp only [itreeS.trigger, ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l,
      subevent_ag_cris_eq, subevent_core_cris_eq]) in Hcont
    iapply Hcont $$ %R HR

@[rocq_alias tame_triple_both]
theorem tame_triple_both
    {X Ys Yt : Type (u+2)}
    (Ps Pt : X → Any.t.{u+1} → iProp «Σ»)
    (Qs : X → Ys → Any.t.{u+1} → iProp «Σ»)
    (Qt : X → Yt → Any.t.{u+1} → iProp «Σ»)
    (body_s : Any.t.{u+1} → itree (crisE.{u+1} «Σ») Ys)
    (body_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») Yt)
    (arg_s arg_t : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E1 E2 : CoPset)
    (g : isim_rel.{u+1,u+2,u+2} «Σ»)
    (RR : retr_type.{u+1,u+2,u+2} «Σ» Any.t.{u+1} Any.t.{u+1}) (ps pt : Bool)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (msk_t : emask.{u+1} «Σ») (sp_t : specmap.{u+1} «Σ») :
    iprop((∀ x, Ps x arg_s -∗ |==> Pt x arg_t) ∗
      wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g Ys Yt
        (fun ys yt => iprop(∀ ret_t, ∃ ret_s,
          (∀ x, Qt x yt ret_t -∗ |==> Qs x ys ret_s) ∗ RR ret_s ret_t))
        true true
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (body_s arg_s)))
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (body_t arg_t)))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g
      Any.t.{u+1} Any.t.{u+1} RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (tame_triple Ps Qs body_s arg_s)))
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (tame_triple Pt Qt body_t arg_t))) := by
  iintro ⟨Hpre, Hbody⟩
  unfold tame_triple
  cNormT
  iapply wsim_choose_tgt
  iintro %res
  cNormT
  iapply wsim_choose_tgt
  iintro %R
  cNormT
  iapply wsim_guarantee_tgt
  iintro Htpre
  cForceS res
  cForceS R
  cForceS
  isplitl [Hpre Htpre]
  · iintro %x Hps
    imod Hpre $$ %x Hps with Hpt
    iapply Htpre $$ %x Hpt
  · cNormS
    iapply wsim_assume_res_src
    iintro Hres
    cForceT
    iframe Hres
    cNormS
    cNormT
    let QQ : retr_type.{u+1,u+2,u+2} «Σ» Ys Yt :=
      fun ys yt => iprop(∀ ret_t, ∃ ret_s,
        (∀ x, Qt x yt ret_t -∗ |==> Qs x ys ret_s) ∗ RR ret_s ret_t)
    iapply (wsim_bind (QQ := QQ))
    isplitl [Hbody]
    · iexact Hbody
    · iintro %ys %yt Hpost
      cNormT
      iapply wsim_choose_tgt
      iintro %ret_t
      ihave ⟨%ret_s, Hpost, HRR⟩ := Hpost $$ %ret_t
      cForceS ret_s
      cNormT
      iapply wsim_guarantee_tgt
      iintro GRT
      cForceS
      isplitl [Hpost GRT]
      · iintro %x HR
        imod GRT $$ %x HR with HQt
        iapply Hpost $$ %x HQt
      · cNormS
        cNormT
        iapply wsim_ret
        iexact HRR

@[rocq_alias tame_update_prepend_yield_src]
theorem tame_update_prepend_yield_src
    {X : Type (u+2)} {R_s : Type rs} {R_t : Type rt}
    (P Q : X → Any.t.{u+1} → iProp «Σ») (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E1 E2 : CoPset)
    (g : isim_rel.{u+1,rs,rt} «Σ»)
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (itt : itree (crisE.{u+1} «Σ») R_t)
    (ktr_s : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_s) :
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) ;;;
       (ret <- SB.sandbox msk_s
         (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (tame_update P Q arg)) ;; ktr_s ret))
      itt ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g R_s R_t RR ps pt
      (ret <- SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (tame_update P Q arg)) ;; ktr_s ret)
      itt := by
  iintro SIM
  unfold tame_update
  rw [unfold_yield_iter]
  cNormS
  iapply (wsim_yy_y (Γ := Γ) (α := α) (β := β) fls flt Ist ps pt RR E1 E2 g msk_s sp_s)
  ieval (rewrite [SRed.bind, SBRed.bind]) in SIM
  ieval (simp only [itreeS.bind_bind, itreeS.trigger, ITree.trigger,
    itreeS.bind_vis, itreeS.bind_ret_l]) in SIM
  rw [itreeS.bind_bind]
  iexact SIM

attribute [local instance_reducible] Sch.yieldArg

/-- Simulate identical source and target updates in lockstep. -/
@[rocq_alias tame_update_both]
theorem tame_update_both [_hsch : schGS Γ «Σ» α]
    {X : Type (u+2)} {R_s : Type rs} {R_t : Type rt}
    (P Q : X → Any.t.{u+1} → iProp «Σ») (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E : CoPset) (g : isim_rel.{u+1,rs,rt} «Σ»)
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
    (ktr_s : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ») (sp_s sp_t : specmap.{u+1} «Σ»)
    (HyS : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyT : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyTcall : msk_t _ (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true) :
    iprop(Ist ∗
      (∀ ret, Ist -∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR true true
          (ktr_s ret) (ktr_t ret))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (tame_update P Q arg)) >>= ktr_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (tame_update P Q arg)) >>= ktr_t) := by
  iintro ⟨IST, Cont⟩
  unfold tame_update
  iapply wsim_reset
  cCoind CIH g' Hg with (ps pt)
  istart
  iintro ⟨IST, Cont⟩
  rw [unfold_yield_iter]
  cNormS
  cNormT
  iapply (wsim_yield_tgt_rr E g' _ _ msk_s msk_t sp_s sp_t HyS HyT HyTcall)
  isplitl [IST]
  · iexact IST
  iintro IST
  iapply wsim_yield_src
  cNormT
  iapply wsim_choose_tgt
  iintro %abt
  cForceS abt
  cNormT
  iapply wsim_choose_tgt
  iintro %res
  rcases abt with ⟨_ | _⟩
  · -- Commit both updates with the target's chosen resource and result.
    cNormT
    iapply wsim_choose_tgt
    iintro %ret
    cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    cForceS res
    cNormS
    cForceS ret
    cForceS
    isplitl [GRT]
    · iexact GRT
    cNormS
    iapply wsim_assume_res_src
    iintro Hres
    cForceT
    iframe Hres
    cNormS
    cNormT
    iapply (wsim_yield_tgt_rr E g' _ _ msk_s msk_t sp_s sp_t HyS HyT HyTcall)
    isplitl [IST]
    · iexact IST
    iintro IST
    iapply wsim_yield_src
    cNormS
    cNormT
    iapply (wsim_mono_knowledge (g0 := g))
    · intro Rs Rt RR ps pt i_s i_t
      iintro H
      imodintro
      iapply Hg
      iexact H
    · iapply Cont $$ %ret IST
  · -- Abort and retry both updates using the coinductive hypothesis.
    cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    cForceS res
    cNormS
    cForceS
    isplitl [GRT]
    · iexact GRT
    cNormS
    iapply wsim_assume_res_src
    iintro Hres
    cForceT
    iframe Hres
    cNormS
    cNormT
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    simp only [← itreeS.bind_trigger]
    iapply wsim_progress
    iintro WINV
    iapply (CIH ps pt)
    iframe

@[rocq_alias tame_update_src_commit]
theorem tame_update_src_commit
    {X : Type (u+2)} {R_s : Type rs} {R_t : Type rt}
    (P Q : X → Any.t.{u+1} → iProp «Σ») (arg ret : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E1 E2 : CoPset) (g : isim_rel.{u+1,rs,rt} «Σ»)
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (itt : itree (crisE.{u+1} «Σ») R_t)
    (ktr_s : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_s) :
    iprop(∃ R1 : iProp «Σ»,
      precise R1 ∗
      (∀ x, P x arg -∗ |==> (R1 ∗ Q x ret)) ∗
      (R1 -∗
       wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g R_s R_t RR true pt
         (SB.sandbox msk_s
           (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
             (Sch.yield (E := crisE.{u+1} «Σ»))) ;;; ktr_s ret)
         itt)) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (tame_update P Q arg)) >>= ktr_s)
      itt := by
  iintro ⟨%R1, Hprec, HP, Cont⟩
  unfold tame_update
  rw [unfold_yield_iter]
  cNormS
  iapply wsim_yield_src
  cForceS (ULift.up false)
  iunfold precise in Hprec
  icases Hprec with #Hprec
  icases Hprec with ⟨%res, #Hres1, #Hres2⟩
  cForceS res
  cNormS
  cForceS ret
  cForceS
  isplitl [HP]
  · iintro %x HPx
    imod HP $$ %x HPx with ⟨HR1, HQ⟩
    isplitl [HR1]
    · iapply Hres2 $$ HR1
    · iexact HQ
  · cNormS
    iapply wsim_assume_res_src
    iintro Hres
    imod Hres1 $$ Hres with HR1
    cNormS
    simp only [SRed.ret, SBRed.ret, itreeS.bind_ret_l]
    iapply Cont $$ HR1

@[rocq_alias tame_update_tgt]
theorem tame_update_tgt [_hsch : schGS Γ «Σ» α]
    {X : Type (u+2)} {R_s : Type rs} {R_t : Type rt}
    (P Q : X → Any.t.{u+1} → iProp «Σ») (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E : CoPset) (g : isim_rel.{u+1,rs,rt} «Σ»)
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ») (sp_s sp_t : specmap.{u+1} «Σ»)
    (HyS : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyT : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hmsk : tame_update_msk msk_t)
    (HyTcall : msk_t _ (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true) :
    iprop(Ist ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) (α := α) (β := β) n E E ∅
          (fun _ : EventUnit.{u+1} => Ist) (fun x => P x arg) Q
          (fun _ _ => iprop(emp))
          (fun _ _ _ ret =>
            wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
              (SB.sandbox msk_t
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                  (Sch.yield (E := crisE.{u+1} «Σ»))) ;;;
               (SB.sandbox msk_t
                 (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (Ret ret)) >>= ktr_t))))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (tame_update P Q arg)) >>= ktr_t) := by
  iintro ⟨IST, %n, HAU⟩
  rcases Hmsk with ⟨_Hchoose, _HassumeRes, _Hguarantee⟩
  unfold tame_update
  iapply wsim_reset
  cCoind CIH g' Hg with (n)
  istart
  iintro ⟨IST, HAU⟩
  rw [unfold_yield_iter]
  cNormT
  iapply (wsim_yield_tgt_rr E g' ktr_s _ msk_s msk_t sp_s sp_t HyS HyT HyTcall)
  isplitl [IST]
  · iexact IST
  iintro IST
  cNormT
  iapply wsim_choose_tgt
  iintro %abt
  cNormT
  iapply wsim_choose_tgt
  iintro %res
  ihave Hacc := aupd_aacc $$ HAU
  iunfold atomicAcc in Hacc
  imod Hacc with HAU
  imod HAU $$ %PUnit.unit IST with ⟨%x, HP, HAU⟩
  rcases abt with ⟨_ | _⟩
  · cNormT
    iapply wsim_choose_tgt
    iintro %ret
    cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    imod GRT $$ %x HP with ⟨Hres, HQ⟩
    cForceT
    iframe Hres
    cNormT
    ihave Hcommit := BI.and_elim_r $$ HAU
    imod Hcommit $$ %ret HQ with ⟨%_ret_s, _, Hpost⟩
    imod Hpost
    iapply (wsim_mono_knowledge (g0 := g))
    · intro Rs Rt RR ps pt i_s i_t
      iintro H
      imodintro
      iapply Hg
      iexact H
    · iexact Hpost
  · cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    imod GRT $$ %x HP with ⟨Hres, HP⟩
    cForceT
    iframe Hres
    cNormT
    iapply wsim_tau_tgt
    ihave Habort := BI.and_elim_l $$ HAU
    imod Habort $$ HP with ⟨IST, HAU⟩
    simp only [← itreeS.bind_trigger]
    iapply wsim_progress
    iintro WINV
    iapply (CIH n)
    iframe

/-- Preserve the owner's scheduler token through retries when the source yield
uses the scheduler specification. -/
@[rocq_alias tame_update_tgt_ir]
theorem tame_update_tgt_ir [hsch : schGS Γ «Σ» α]
    {X : Type (u+2)} {R_s : Type rs} {R_t : Type rt}
    (P Q : X → Any.t.{u+1} → iProp «Σ») (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E : CoPset) (g : isim_rel.{u+1,rs,rt} «Σ»)
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool) (mtid stid : Nat)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ») (sp_s sp_t : specmap.{u+1} «Σ»)
    (HyS : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) =
      fsp_some (fspec_to_rel
        (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E)))
    (HyT : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hmsk : tame_update_msk msk_t)
    (HyTcall : msk_t _ (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true) :
    iprop(Ist ∗ SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) (α := α) (β := β) n E E ∅
          (fun _ : EventUnit.{u+1} => Ist) (fun x => P x arg) Q
          (fun _ _ => iprop(emp))
          (fun _ _ _ ret => iprop(
            SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid -∗
            wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
              (SB.sandbox msk_t
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                  (Sch.yield (E := crisE.{u+1} «Σ»))) ;;;
               (SB.sandbox msk_t
                 (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (Ret ret)) >>= ktr_t)))))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (tame_update P Q arg)) >>= ktr_t) := by
  iintro ⟨IST, hTid, %n, HAU⟩
  rcases Hmsk with ⟨_Hchoose, _HassumeRes, _Hguarantee⟩
  unfold tame_update
  iapply wsim_reset
  cCoind CIH g' Hg with (n)
  istart
  iintro ⟨⟨IST, hTid⟩, HAU⟩
  rw [unfold_yield_iter]
  cNormT
  iapply (wsim_yield_tgt_ir E g' ktr_s _ msk_s msk_t sp_s sp_t mtid stid HyS HyT HyTcall)
  isplitl [IST]
  · iexact IST
  isplitl [hTid]
  · iexact hTid
  iintro IST hTid
  cNormT
  iapply wsim_choose_tgt
  iintro %abt
  cNormT
  iapply wsim_choose_tgt
  iintro %res
  ihave Hacc := aupd_aacc $$ HAU
  iunfold atomicAcc in Hacc
  imod Hacc with HAU
  imod HAU $$ %PUnit.unit IST with ⟨%x, HP, HAU⟩
  rcases abt with ⟨_ | _⟩
  · cNormT
    iapply wsim_choose_tgt
    iintro %ret
    cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    imod GRT $$ %x HP with ⟨Hres, HQ⟩
    cForceT
    iframe Hres
    cNormT
    ihave Hcommit := BI.and_elim_r $$ HAU
    imod Hcommit $$ %ret HQ with ⟨%_ret_s, _, Hpost⟩
    imod Hpost
    iapply (wsim_mono_knowledge (g0 := g))
    · intro Rs Rt RR ps pt i_s i_t
      iintro H
      imodintro
      iapply Hg
      iexact H
    · iapply Hpost $$ hTid
  · cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    imod GRT $$ %x HP with ⟨Hres, HP⟩
    cForceT
    iframe Hres
    cNormT
    iapply wsim_tau_tgt
    ihave Habort := BI.and_elim_l $$ HAU
    imod Habort $$ HP with ⟨IST, HAU⟩
    simp only [← itreeS.bind_trigger]
    iapply wsim_progress
    iintro WINV
    iapply (CIH n)
    iframe


end
end CRIS
