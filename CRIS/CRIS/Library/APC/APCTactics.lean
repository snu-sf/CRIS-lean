/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.APC.APCA
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # APC simulation helpers

Lean port of `library/apc/APCTactics.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

universe u

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [_crisG : crisG Γ «Σ» α β τ] [STATE : stateGS «Σ»]

namespace APCTactics

@[rocq_alias rel]
private def rel («Σ» : GRA.{u+2}) : Type (u+3) :=
  ∀ R_s R_t : Type (u+1),
    retr_type.{u+1,u+1,u+1} «Σ» R_s R_t → Bool → Bool →
      itree (crisE.{u+1} «Σ») R_s → itree (crisE.{u+1} «Σ») R_t → iProp «Σ»

end APCTactics

variable (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
variable (Ist : iProp «Σ»)
variable (R_s R_t : Type (u+1))
variable (RR : retr_type.{u+1,u+1,u+1} «Σ» R_s R_t)
variable (ps pt : Bool)

@[rocq_alias wsim_apc_src]
theorem wsim_apc_src
    (E : CoPset)
    (g : ∀ R_s R_t : Type (u+1),
      retr_type.{u+1,u+1,u+1} «Σ» R_s R_t → Bool → Bool →
        itree (crisE.{u+1} «Σ») R_s → itree (crisE.{u+1} «Σ») R_t → iProp «Σ»)
    (k_src : Unit → itree (crisE.{u+1} «Σ») R_s)
    (i_tgt : itree (crisE.{u+1} «Σ») R_t)
    (msk_s : emask.{u+1} «Σ») (sp_s sp_pure : specmap.{u+1} «Σ»)
    (ow od : Ord.t) :
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR true pt (k_src ()) i_tgt ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (_APC («Σ» := «Σ») od sp_pure ow)) ;;; k_src ())
        i_tgt := by
  iintro ISIM
  rw [unfold_APC od sp_pure ow]
  cStepsS
  cForceS (ULift.up true : ULift.{u+2,0} Bool)
  cStepsS
  iexact ISIM

@[rocq_alias wsim_apc_src_call_tgt_weaker]
theorem wsim_apc_src_call_tgt_weaker
    (E : CoPset)
    (g : ∀ R_s R_t : Type (u+1),
      retr_type.{u+1,u+1,u+1} «Σ» R_s R_t → Bool → Bool →
        itree (crisE.{u+1} «Σ») R_s → itree (crisE.{u+1} «Σ») R_t → iProp «Σ»)
    (k_src : Unit → itree (crisE.{u+1} «Σ») R_s)
    (k_tgt : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s : emask.{u+1} «Σ») (sp_s sp_pure : specmap.{u+1} «Σ»)
    (fn : String) (args : Any.t.{u+1})
    (fsp' fsp : fspec_rel.{u+1} «Σ»)
    (X : Type (u+1)) (spec_arg : X) (o : X → Ord.t)
    (P Q : X → Any.t.{u+1} → iProp «Σ»)
    (ow_src ow_fn od_src od_fn : Ord.t)
    (WIDTH : Ord.lt ow_fn ow_src)
    (DEPTH : Ord.lt od_fn od_src)
    (SpPureInSp : sp_pure ⊆ sp_s)
    (fnInSpPure : PartialMap.get? sp_pure.1 (fname.funid fn) = some fsp')
    (WEAK : ⊢@{iProp «Σ»} fspec_imply fsp' fsp)
    (fspIsfspecapc :
      fsp = fspec_apc («Σ» := «Σ») o (fun x => (P x, Q x))) :
    BIBase.sep
      (BIBase.sep
        (iprop(P spec_arg args ∗
          ⌜∃ vo : Ord.t,
            apcOrdAny.{u} od_fn = apcOrdAny.{u} vo ∧ o spec_arg ≤ vo⌝))
        Ist)
      (BIBase.forall (fun ret : Any.t.{u+1} =>
        BIBase.wand (iprop(term(Ist) ∗ Q spec_arg ret))
          (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
            R_s R_t RR false false
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (_APC («Σ» := «Σ») od_src sp_pure ow_fn)) ;;; k_src ())
              (k_tgt ret)))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (_APC («Σ» := «Σ») od_src sp_pure ow_src)) ;;; k_src ())
        (ret <- trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
          Any.t.{u+1} (callE.Call fn args) ;;
          k_tgt ret) := by
  iintro H
  icases H with ⟨⟨⟨PRE, Hord⟩, IST⟩, ISIM⟩
  icases Hord with %Hord
  rcases Hord with ⟨vo, Hod, Ho⟩
  rw [unfold_APC od_src sp_pure ow_src]
  cStepsS
  cForceS (ULift.up false : ULift.{u+2,0} Bool)
  cStepsS
  cForceS (ULift.up ow_fn : ULift.{u+2,1} Ord.t)
  cStepsS
  cForceS (ULift.up (PLift.up WIDTH) :
    ULift.{u+2,0} (PLift (Ord.lt ow_fn ow_src)))
  cStepsS
  cForceS (ULift.up fn : ULift.{u+2,0} String)
  cStepsS
  cForceS (ULift.up od_fn : ULift.{u+2,1} Ord.t)
  cStepsS
  cForceS
  isplit
  · ipure_intro
    exact And.intro ⟨fsp', fnInSpPure⟩ DEPTH
  cStepsS
  cStepsS
  have fnInSp : PartialMap.get? sp_s.1 (fname.funid fn) = some fsp' :=
    SpPureInSp.1 (fname.funid fn) fsp' fnInSpPure
  rw [fnInSp]
  ihave WEAK0 := WEAK
  iunfold fspec_imply in WEAK0
  let P1 : Any.t.{u+1} → Any.t.{u+1} → iProp «Σ» :=
    fun x a => iprop(P spec_arg a ∗
      ⌜∃ vo0 : Ord.t, x = apcOrdAny.{u} vo0 ∧ o spec_arg ≤ vo0⌝)
  let Q1 : Any.t.{u+1} → Any.t.{u+1} → iProp «Σ» :=
    fun _ a => Q spec_arg a
  have HfspRel : fsp P1 Q1 := by
    rw [fspIsfspecapc]
    exact ⟨spec_arg, rfl, rfl⟩
  ispecialize WEAK0 $$ %P1 %Q1
  ihave WEAKRel : iprop(∀ varg arg, P1 varg arg o==∗
      ∃ P0 Q0 : Any.t.{u+1} → Any.t.{u+1} → iProp «Σ»,
        ⌜fsp' P0 Q0⌝ ∧ P0 varg arg ∗
          ∀ vret ret, Q0 vret ret o==∗ Q1 vret ret) $$ [WEAK0]
  · iapply WEAK0
    ipure_intro
    exact HfspRel
  ihave PREapc : P1 (apcOrdAny.{u} od_fn) args $$ [PRE]
  · unfold P1
    isplitl [PRE]
    · iexact PRE
    · ipure_intro
      exact ⟨vo, Hod, Ho⟩
  ihave Hupd : iprop(o=>
      ∃ pre post : Any.t.{u+1} → Any.t.{u+1} → iProp «Σ»,
        ⌜fsp' pre post⌝ ∧ pre (apcOrdAny.{u} od_fn) args ∗
          ∀ vret ret, post vret ret o==∗ Q1 vret ret) $$ [WEAKRel PREapc]
  · iapply WEAKRel $$ %(apcOrdAny.{u} od_fn) %args
    iexact PREapc
  imod Hupd with ⟨%pre, %post, Hfsp, PRE, POST⟩
  icases Hfsp with %Hfsp
  cForceS (FSpec_mk pre post Hfsp)
  cStepsS
  cForceS args
  cStepsS
  cForceS
  isplitl [PRE]
  · iexact PRE
  · let ev_call : crisE.{u+1} «Σ» Any.t.{u+1} :=
      subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
        (callE.Call fn args)
    cases Hmsk_s_call :
        (msk_s Any.t.{u+1} ev_call || SB.msk_default Any.t.{u+1} ev_call) with
    | false =>
        letI : HNormBool
            (msk_s Any.t.{u+1} ev_call || SB.msk_default Any.t.{u+1} ev_call)
            false := ⟨Hmsk_s_call⟩
        cNormS
        iapply wsim_take_src
        iintro %bad
        exact False.elim bad.down.down
    | true =>
        letI : CMaskPass msk_s ev_call := ⟨Hmsk_s_call⟩
        cStepsS
        cStepsT
        cCall [IST] as (ret) IST
        let ev_take : crisE.{u+1} «Σ» Any.t.{u+1} :=
          subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
            (coreE.Take Any.t.{u+1})
        cases Hmsk_s_take :
            (msk_s Any.t.{u+1} ev_take || SB.msk_default Any.t.{u+1} ev_take) with
        | false =>
            simp only
            cNormS
            iapply wsim_take_src
            iintro %bad
            exact False.elim bad.down.down
        | true =>
            letI : CMaskPass msk_s ev_take := ⟨Hmsk_s_take⟩
            cStepsS
            iintro %vret
            cStepsS
            let Ppost : iProp «Σ» := post vret ret
            let ev_assume : crisE.{u+1} «Σ» EventUnit.{u+1} :=
              subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Assume Ppost)
            cases Hmsk_s_assume :
                (msk_s EventUnit.{u+1} ev_assume ||
                  SB.msk_default EventUnit.{u+1} ev_assume) with
            | false =>
                have Hmsk_s_assume_raw : msk_s EventUnit.{u+1} ev_assume = false := by
                  simpa [ev_assume, Ppost, SB.msk_default, subevent_ag_cris_eq] using Hmsk_s_assume
                simp only [ev_assume, Ppost] at Hmsk_s_assume_raw
                simp only [Hmsk_s_assume_raw]
                cNormS
                iapply wsim_take_src
                iintro %bad
                exact False.elim bad.down.down
            | true =>
                have Hmsk_s_assume_raw : msk_s EventUnit.{u+1} ev_assume = true := by
                  simpa [ev_assume, Ppost, SB.msk_default] using Hmsk_s_assume
                simp only [ev_assume, Ppost] at Hmsk_s_assume_raw
                simp only [Hmsk_s_assume_raw]
                cStepsS
                iintro ASM
                cStepsS
                imod POST $$ ASM with POST
                iapply wsim_reset
                ispecialize ISIM $$ %ret
                cStepsT
                iapply ISIM
                isplitl [IST]
                · iexact IST
                · iexact POST

@[rocq_alias wsim_apc_src_call_tgt]
theorem wsim_apc_src_call_tgt
    (E : CoPset)
    (g : ∀ R_s R_t : Type (u+1),
      retr_type.{u+1,u+1,u+1} «Σ» R_s R_t → Bool → Bool →
        itree (crisE.{u+1} «Σ») R_s → itree (crisE.{u+1} «Σ») R_t → iProp «Σ»)
    (k_src : Unit → itree (crisE.{u+1} «Σ») R_s)
    (k_tgt : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s : emask.{u+1} «Σ») (sp_s sp_pure : specmap.{u+1} «Σ»)
    (fn : String) (args : Any.t.{u+1})
    (fsp : fspec_rel.{u+1} «Σ»)
    (X : Type (u+1)) (spec_arg : X) (o : X → Ord.t)
    (P Q : X → Any.t.{u+1} → iProp «Σ»)
    (ow_src ow_fn od_src od_fn : Ord.t)
    (WIDTH : Ord.lt ow_fn ow_src)
    (DEPTH : Ord.lt od_fn od_src)
    (SpPureInSp : sp_pure ⊆ sp_s)
    (fnInSpPure : PartialMap.get? sp_pure.1 (fname.funid fn) = some fsp)
    (fspIsfspecapc :
      fsp = fspec_apc («Σ» := «Σ») o (fun x => (P x, Q x))) :
    BIBase.sep
      (BIBase.sep
        (iprop(P spec_arg args ∗
          ⌜∃ vo : Ord.t,
            apcOrdAny.{u} od_fn = apcOrdAny.{u} vo ∧ o spec_arg ≤ vo⌝))
        Ist)
      (BIBase.forall (fun ret : Any.t.{u+1} =>
        BIBase.wand (iprop(term(Ist) ∗ Q spec_arg ret))
          (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
            R_s R_t RR false false
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (_APC («Σ» := «Σ») od_src sp_pure ow_fn)) ;;; k_src ())
              (k_tgt ret)))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (_APC («Σ» := «Σ») od_src sp_pure ow_src)) ;;; k_src ())
        (ret <- trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
          Any.t.{u+1} (callE.Call fn args) ;;
          k_tgt ret) := by
  exact wsim_apc_src_call_tgt_weaker
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := R_s) (R_t := R_t) (RR := RR) (ps := ps) (pt := pt)
    E g k_src k_tgt msk_s sp_s sp_pure fn args fsp fsp X spec_arg o P Q
    ow_src ow_fn od_src od_fn WIDTH DEPTH SpPureInSp fnInSpPure
    (fspec_imply_refl fsp) fspIsfspecapc

end
end CRIS
