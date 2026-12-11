/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.SchA
public import CRIS.Simulations.MSim.TacticsInit
public import Paco.gpaco4
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Scheduler simulation helper lemmas

Lean port of the non-Ltac proof helpers from `library/scheduler/SchTactics.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open Paco
open scoped itreeS.ITreeNotations

attribute [local instance_reducible] Sch.yieldArg

set_option linter.unusedVariables false

noncomputable section

universe u rs rt

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ] [hstate : stateGS «Σ»]
variable [hsch : schGS Γ «Σ» α]

omit hsch in
@[rocq_alias wsim_yield_tgt_rr]
theorem wsim_yield_tgt_rr
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»}
    (E : CoPset) (g : isim_rel.{u+1,rs,rt} «Σ»)
    {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t}
    {ps pt : Bool}
    (k_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (k_t : Unit → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true) :
    iprop(
      Ist ∗
      (Ist -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
          R_s R_t RR true true
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
          (k_t ()))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_t) := by
  iintro H
  cCoind CIH g' Hg with (ps pt)
  istart
  iintro H
  icases H with ⟨IST, SIM⟩
  rw (occs := .pos [2, 3]) [yield_unfold (E := crisE.{u+1} «Σ»)]
  unfold Sch.choose_optbool
  cStepsS
  cNormS
  cStepsT
  iintro %q
  cases q with
  | up ob =>
    cases ob with
    | none =>
      cStepsT
      cForceS (ULift.up (some false : Option Bool))
      cStepsS
      iapply (wsim_mono_knowledge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (Ep := (E, E))
        (g := g') (g0 := g) (RR := RR)
        (ps := true) (pt := true)
        (i_s := SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
        (i_t := k_t ()))
      · intro Rs0 Rt0 RR0 ps0 pt0 i_src0 i_tgt0
        iintro P
        imodintro
        iapply Hg
        iexact P
      · iapply SIM
        iexact IST
    | some b =>
      cases b with
      | false =>
        cStepsT
        cForceS (ULift.up (some false : Option Bool))
        cStepsS
        iapply wsim_progress
        iintro WINV
        iapply (CIH false false)
        isplitl [IST SIM]
        · isplitl [IST]
          · iexact IST
          · iexact SIM
        · iexact WINV
      | true =>
        cStepsT
        cForceS (ULift.up (some true : Option Bool))
        cStepsS
        cStepsT
        cStepsS
        unfold Sch.yieldCall
        cStepsS
        rw [Hsps]
        cNormS
        by_cases Hmsk_s_call :
            (msk_s Any.t.{u+1}
              (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
                (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) ||
              SB.msk_default Any.t.{u+1}
                (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
                  (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg))) = true
        · simp [SB.msk_default] at Hmsk_s_call
          simp only [Hmsk_s_call]
          cStepsS
          cStepsT
          rw [Hspt]
          cStepsT
          rw [Hcall]
          cStepsT
          cCall [IST] as (ret) IST
          cStepsT
          cStepsS
          iapply wsim_progress
          iintro WINV
          iapply (CIH false false)
          isplitl [IST SIM]
          · isplitl [IST]
            · iexact IST
            · iexact SIM
          · iexact WINV
        · have Hmsk_s_call_false :
              (msk_s Any.t.{u+1}
                (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
                  (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) ||
                SB.msk_default Any.t.{u+1}
                  (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
                    (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg))) = false := by
            simpa [SB.msk_default, subevent_call_cris_eq] using Hmsk_s_call
          simp [SB.msk_default] at Hmsk_s_call_false
          simp only [Hmsk_s_call_false]
          cNormS
          iapply wsim_take_src
          iintro %bad
          exact False.elim bad.down.down

@[rocq_alias wsim_yield_tgt_ir]
theorem wsim_yield_tgt_ir
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»}
    (Es : CoPset) (g : isim_rel.{u+1,rs,rt} «Σ»)
    {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t}
    {ps pt : Bool}
    (k_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (k_t : Unit → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (mtid stid : Nat)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) =
        fsp_some (fspec_to_rel
          (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) Es)))
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true) :
    iprop(
      Ist ∗
      SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid ∗
      (Ist -∗
        SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Es, Es) g
          R_s R_t RR true true
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
          (k_t ()))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Es, Es) g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_t) := by
  iintro H
  cCoind CIH g' Hg with (ps pt)
  istart
  iintro H
  icases H with ⟨IST, hTid, SIM⟩
  rw (occs := .pos [2, 3]) [yield_unfold (E := crisE.{u+1} «Σ»)]
  unfold Sch.choose_optbool
  cStepsS
  cStepsT
  iintro %q
  cases q with
  | up ob =>
    cases ob with
    | none =>
      cStepsT
      cForceS (ULift.up (some false : Option Bool))
      cStepsS
      cStepsT
      iapply (wsim_mono_knowledge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (Ep := (Es, Es))
        (g := g') (g0 := g) (RR := RR)
        (ps := true) (pt := true)
        (i_s := SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
        (i_t := k_t ()))
      · intro Rs0 Rt0 RR0 ps0 pt0 i_src0 i_tgt0
        iintro P
        imodintro
        iapply Hg
        iexact P
      · iapply SIM $$ IST hTid
    | some b =>
      cases b with
      | false =>
        cStepsT
        cForceS (ULift.up (some false : Option Bool))
        cStepsS
        cStepsT
        iapply wsim_progress
        iintro WINV
        iapply (CIH false false)
        isplitl [IST hTid SIM]
        · isplitl [IST]
          · iexact IST
          · isplitl [hTid]
            · iexact hTid
            · iexact SIM
        · iexact WINV
      | true =>
        cStepsT
        cForceS (ULift.up (some true : Option Bool))
        cStepsS
        letI : COptionNorm
            (PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})))
            (fsp_some (fspec_to_rel
              (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) Es))) := ⟨Hsps⟩
        unfold Sch.yieldCall
        cStepsS
        rw [Hsps]
        cStepsT
        unfold fsp_some
        let yieldFSpec : fspec.{u+1} «Σ» :=
          SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) Es
        let yieldMeta : yieldFSpec.meta :=
          ((stid, mtid), (ULift.up () : SchUnit.{u}))
        cStepsS
        cForceS yieldMeta
        cForceS (((ULift.up () : SchUnit.{u})↑) : Any.t.{u+1})
        ieval (dsimp [yieldFSpec, yieldMeta, SchA.yield_spec, SchA.fspec_sch,
          fspec_winv])
        iapply (wsim_guarantee_src_WP (Γ := Γ) (α := α) (β := β)
          (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
          (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
          (ps := true) (pt := true)
          (P := iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (Es, Es) ∗
            SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) mtid stid ∗
            ⌜(((ULift.up () : SchUnit.{u})↑) : Any.t.{u+1}) =
                Sch.yieldArg ∧
              Sch.yieldArg =
                (((ULift.up () : SchUnit.{u})↑) : Any.t.{u+1})⌝))
          (i :=
            { space := Es
              remainder := iprop(
                SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mtid stid ∗
                ⌜(((ULift.up () : SchUnit.{u})↑) : Any.t.{u+1}) =
                    Sch.yieldArg ∧
                  Sch.yieldArg =
                    (((ULift.up () : SchUnit.{u})↑) : Any.t.{u+1})⌝)
              iff := by
                isplit <;> iintro H <;> iexact H })
          (Ew := Es) (E := Es)
          (HsubEw := by intro p hp; exact hp)
          (HsubE := by intro p hp; exact hp))
        isplitl [hTid]
        · dsimp only [WP_remainder]
          isplitl [hTid]
          · iexact hTid
          · ipure_intro
            constructor <;> rfl
        cStepsS
        cStepsT
        let yieldArg : Any.t.{u+1} :=
          (((ULift.up () : SchUnit.{u})↑) : Any.t.{u+1})
        let ev_call_src : crisE.{u+1} «Σ» Any.t.{u+1} :=
          subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
            (callE.Call (fn_name SchHdr.yield.{u}) yieldArg)
        cases Hmsk_s_call :
            (msk_s Any.t.{u+1} ev_call_src ||
              SB.msk_default Any.t.{u+1} ev_call_src) with
        | false =>
          have Hmsk_s_call_raw : msk_s Any.t.{u+1} ev_call_src = false := by
            simpa [ev_call_src, yieldArg, SB.msk_default, subevent_call_cris_eq,
                    subevent_ag_cris_eq] using Hmsk_s_call
          simp only [ev_call_src, yieldArg] at Hmsk_s_call_raw
          cStepsS
          simp only [Hmsk_s_call_raw]
          cNormS
          iapply wsim_take_src
          iintro %bad
          exact False.elim bad.down.down
        | true =>
          have Hmsk_s_call_raw : msk_s Any.t.{u+1} ev_call_src = true := by
            simpa [ev_call_src, yieldArg, SB.msk_default] using Hmsk_s_call
          simp only [ev_call_src, yieldArg] at Hmsk_s_call_raw
          let ev_call_tgt : crisE.{u+1} «Σ» Any.t.{u+1} :=
            subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
              (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)
          letI : CMaskPass msk_s ev_call_src := ⟨Hmsk_s_call⟩
          letI : CMaskPass msk_t ev_call_tgt := ⟨by
            have Hmt : msk_t Any.t.{u+1} ev_call_tgt = true := by
              simpa [ev_call_tgt] using Hcall
            simp [Hmt]
          ⟩
          cNormS
          rw [Hspt]
          cNormT
          cStepsT
          cCall [IST] as (ret) IST
          cStepsT
          let ev_take : crisE.{u+1} «Σ» Any.t.{u+1} :=
            subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
              (coreE.Take Any.t.{u+1})
          cases Hmsk_s_take :
              (msk_s Any.t.{u+1} ev_take ||
                SB.msk_default Any.t.{u+1} ev_take) with
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            cStepsS
            iintro %bad
            exact False.elim bad.down.down
          | true =>
            letI : CMaskPass msk_s ev_take := ⟨Hmsk_s_take⟩
            cStepsS
            iintro %vret
            cStepsS
            let Ppost : iProp «Σ» :=
              iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (Es, Es) ∗
                SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mtid stid ∗
                ⌜ret = vret ∧ vret = yieldArg⌝)
            let ev_assume_src : crisE.{u+1} «Σ» EventUnit.{u+1} :=
              subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Assume Ppost)
            cases Hmsk_s_assume :
                (msk_s EventUnit.{u+1} ev_assume_src ||
                  SB.msk_default EventUnit.{u+1} ev_assume_src) with
            | false =>
              have Hmsk_s_assume_raw :
                  msk_s EventUnit.{u+1} ev_assume_src = false := by
                simpa [ev_assume_src, Ppost, SB.msk_default, subevent_call_cris_eq,
                        subevent_ag_cris_eq] using Hmsk_s_assume
              simp only [ev_assume_src, Ppost] at Hmsk_s_assume_raw
              cStepsS
              rw [Hmsk_s_assume_raw]
              cNormS
              iapply wsim_take_src
              iintro %bad
              exact False.elim bad.down.down
            | true =>
              have Hmsk_s_assume_raw :
                  msk_s EventUnit.{u+1} ev_assume_src = true := by
                simpa [ev_assume_src, Ppost, SB.msk_default] using Hmsk_s_assume
              simp only [ev_assume_src, Ppost] at Hmsk_s_assume_raw
              letI : CMaskPass msk_s ev_assume_src := ⟨Hmsk_s_assume⟩
              cStepsS
              rw [Hmsk_s_assume_raw]
              cStepsS
              iintro ASM
              icases ASM with ⟨W2, hTid2, hPureRet⟩
              cStepsS
              iapply wsim_progress
              iintro _WINV
              iapply (CIH false false)
              isplitl [IST hTid2 SIM]
              · isplitl [IST]
                · iexact IST
                · isplitl [hTid2]
                  · iexact hTid2
                  · iexact SIM
              · iexact W2

@[rocq_alias wsim_yield_i_i]
theorem wsim_yield_i_i
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»}
    (E Es Et : CoPset) (g : isim_rel.{u+1,rs,rt} «Σ»)
    {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t}
    {ps pt : Bool}
    (k_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (k_t : Unit → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) =
        fsp_some (fspec_to_rel
          (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) Es)))
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) =
        fsp_some (fspec_to_rel
          (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) Et)))
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HE : Et ⊆ Es)
    (HEq : E = Es \ Et) :
    iprop(
      Ist ∗
      (Ist -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
          R_s R_t RR true true
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
          (k_t ()))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_t) := by
  rcases Himg with ⟨Ht, Hc, Ha, Har, Hg⟩
  subst E
  iintro H
  cCoind CIH g' Hg' with (ps pt)
  istart
  iintro H
  icases H with ⟨IST, SIM⟩
  rw (occs := .pos [2, 3]) [yield_unfold (E := crisE.{u+1} «Σ»)]
  unfold Sch.choose_optbool
  cStepsS
  cStepsT
  iintro %q
  cases q with
  | up ob =>
    cases ob with
    | none =>
      cStepsT
      cForceS (ULift.up (some false : Option Bool))
      cStepsS
      cStepsT
      iapply (wsim_mono_knowledge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
        (Ep := (Es \ Et, Es \ Et))
        (g := g') (g0 := g) (RR := RR)
        (ps := true) (pt := true)
        (i_s := SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
        (i_t := k_t ()))
      · intro Rs0 Rt0 RR0 ps0 pt0 i_src0 i_tgt0
        iintro P
        imodintro
        iapply Hg'
        iexact P
      · iapply SIM $$ IST
    | some b =>
      cases b with
      | false =>
        cStepsT
        cForceS (ULift.up (some false : Option Bool))
        cStepsS
        cStepsT
        iapply wsim_progress
        iintro WINV
        iapply (CIH false false)
        isplitl [IST SIM]
        · isplitl [IST]
          · iexact IST
          · iexact SIM
        · iexact WINV
      | true =>
        cStepsT
        cForceS (ULift.up (some true : Option Bool))
        cStepsS
        letI : COptionNorm
            (PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})))
            (fsp_some (fspec_to_rel
              (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) Et))) := ⟨Hspt⟩
        unfold Sch.yieldCall
        cStepsT
        rw [Hspt]
        unfold fsp_some
        cStepsT
        iintro %PQ
        rcases PQ with ⟨⟨stid, mtid⟩, uarg⟩
        cases uarg
        cStepsT
        iintro %arg
        cStepsT
        iintro GRT
        ieval (dsimp [SchA.yield_spec, SchA.fspec_sch, fspec_winv]) in GRT
        icases GRT with ⟨WEt, hTid, hPureArg⟩
        icases hPureArg with %hargPair
        rcases hargPair with ⟨harg, hyarg⟩
        subst arg
        let ev_call_tgt : crisE.{u+1} «Σ» Any.t.{u+1} :=
          subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
            (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)
        letI : CMaskPass msk_t ev_call_tgt := ⟨by
          have Hmt : msk_t Any.t.{u+1} ev_call_tgt = true := by
            simpa [ev_call_tgt] using Hcall
          simp [Hmt]
        ⟩
        cStepsT
        iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
          (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
          (g := g') (RR := RR) (ps := true) (pt := true)
          (Ew := Es \ Et) (E := Es \ Et) (Ew' := Et) (E' := Et))
        isplitl [WEt]
        · iexact WEt
        · have hUnion : (Es \ Et) ∪ Et = Es := by
            set_solver
          rw [hUnion]
          letI : COptionNorm
              (PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})))
              (fsp_some (fspec_to_rel
                (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) Es))) := ⟨Hsps⟩
          cStepsS
          rw [Hsps]
          unfold fsp_some
          let yieldFSpec : fspec.{u+1} «Σ» :=
            SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) Es
          let yieldMeta : yieldFSpec.meta :=
            ((stid, mtid), (ULift.up () : SchUnit.{u}))
          cStepsS
          cForceS yieldMeta
          let yieldArg : Any.t.{u+1} :=
            (((ULift.up () : SchUnit.{u})↑) : Any.t.{u+1})
          cForceS yieldArg
          ieval (dsimp [yieldFSpec, yieldMeta, SchA.yield_spec, SchA.fspec_sch,
            fspec_winv])
          iapply (wsim_guarantee_src_WP (Γ := Γ) (α := α) (β := β)
            (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
            (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
            (ps := true) (pt := true)
            (P := iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (Es, Es) ∗
              SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) mtid stid ∗
              ⌜yieldArg = Sch.yieldArg ∧ Sch.yieldArg = yieldArg⌝))
            (i :=
              { space := Es
                remainder := iprop(
                  SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    (τ := τ) mtid stid ∗
                  ⌜yieldArg = Sch.yieldArg ∧ Sch.yieldArg = yieldArg⌝)
                iff := by
                  isplit <;> iintro H <;> iexact H })
            (Ew := Es) (E := Es)
            (HsubEw := by intro p hp; exact hp)
            (HsubE := by intro p hp; exact hp))
          isplitl [hTid]
          · dsimp only [WP_remainder]
            isplitl [hTid]
            · iexact hTid
            · ipure_intro
              constructor <;> rfl
          cStepsS
          cStepsT
          let ev_call_src : crisE.{u+1} «Σ» Any.t.{u+1} :=
            subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
              (callE.Call (fn_name SchHdr.yield.{u}) yieldArg)
          cases Hmsk_s_call :
              (msk_s Any.t.{u+1} ev_call_src ||
                SB.msk_default Any.t.{u+1} ev_call_src) with
          | false =>
            have Hmsk_s_call_raw : msk_s Any.t.{u+1} ev_call_src = false := by
              simpa [ev_call_src, SB.msk_default, subevent_call_cris_eq,
                      subevent_ag_cris_eq] using Hmsk_s_call
            simp only [ev_call_src] at Hmsk_s_call_raw
            cStepsS
            simp only [Hmsk_s_call_raw]
            cNormS
            iapply wsim_take_src
            iintro %bad
            exact False.elim bad.down.down
          | true =>
            letI : CMaskPass msk_s ev_call_src := ⟨Hmsk_s_call⟩
            cNormS
            cCall [IST] as (ret) IST
            let ev_take_src : crisE.{u+1} «Σ» Any.t.{u+1} :=
              subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
                (coreE.Take Any.t.{u+1})
            cases Hmsk_s_take :
                (msk_s Any.t.{u+1} ev_take_src ||
                  SB.msk_default Any.t.{u+1} ev_take_src) with
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              cStepsS
              iintro %bad
              exact False.elim bad.down.down
            | true =>
              letI : CMaskPass msk_s ev_take_src := ⟨Hmsk_s_take⟩
              cStepsS
              iintro %vret_src
              cStepsS
              let Ppost_src : iProp «Σ» :=
                iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (Es, Es) ∗
                  SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    (τ := τ) mtid stid ∗
                  ⌜ret = vret_src ∧ vret_src = yieldArg⌝)
              let ev_assume_src : crisE.{u+1} «Σ» EventUnit.{u+1} :=
                subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                  EventUnit.{u+1} (agE.Assume Ppost_src)
              cases Hmsk_s_assume :
                  (msk_s EventUnit.{u+1} ev_assume_src ||
                    SB.msk_default EventUnit.{u+1} ev_assume_src) with
              | false =>
                have Hmsk_s_assume_raw :
                    msk_s EventUnit.{u+1} ev_assume_src = false := by
                  simpa [ev_assume_src, Ppost_src, yieldArg, SB.msk_default,
                          subevent_call_cris_eq, subevent_ag_cris_eq]
                    using Hmsk_s_assume
                simp only [ev_assume_src, Ppost_src, yieldArg] at Hmsk_s_assume_raw
                simp only [Hmsk_s_assume_raw]
                cNormS
                iapply wsim_take_src
                iintro %bad
                exact False.elim bad.down.down
              | true =>
                have Hmsk_s_assume_raw :
                    msk_s EventUnit.{u+1} ev_assume_src = true := by
                  simpa [ev_assume_src, Ppost_src, yieldArg, SB.msk_default]
                    using Hmsk_s_assume
                simp only [ev_assume_src, Ppost_src, yieldArg] at Hmsk_s_assume_raw
                letI : CMaskPass msk_s ev_assume_src := ⟨Hmsk_s_assume⟩
                simp only [Hmsk_s_assume_raw]
                cStepsS
                iintro ASM
                icases ASM with ⟨WEs, hTid2, hPureRetSrc⟩
                icases hPureRetSrc with %hretSrcPair
                rcases hretSrcPair with ⟨hret_vret, hvret_unit⟩
                cStepsS
                let ev_take_tgt : crisE.{u+1} «Σ» Any.t.{u+1} :=
                  subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
                    Any.t.{u+1} (coreE.Take Any.t.{u+1})
                have Hmsk_t_take : msk_t Any.t.{u+1} ev_take_tgt = true := by
                  simpa [ev_take_tgt] using Ht Any.t.{u+1}
                letI : CMaskPass msk_t ev_take_tgt := ⟨by
                  simp [Hmsk_t_take]
                ⟩
                rw [CMaskPass.eq]
                simp only
                cForceT vret_src
                iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
                  (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
                  (g := g') (RR := RR) (ps := true) (pt := true)
                  (Ew := Es \ Es) (E := Es \ Es) (Ew' := Es) (E' := Es))
                isplitl [WEs]
                · iexact WEs
                · let Pret_tgt : iProp «Σ» :=
                    iprop(SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) (τ := τ) mtid stid ∗
                      ⌜ret = vret_src ∧ vret_src = yieldArg⌝)
                  let ev_assume_tgt : crisE.{u+1} «Σ» EventUnit.{u+1} :=
                    subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                      EventUnit.{u+1}
                      (agE.Assume (iprop(winv (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (Et, Et) ∗ Pret_tgt) : iProp «Σ»))
                  have Hmsk_t_assume :
                      msk_t EventUnit.{u+1} ev_assume_tgt = true := by
                    simpa [ev_assume_tgt] using
                      Ha (iprop(winv (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (Et, Et) ∗ Pret_tgt) : iProp «Σ»)
                  letI : CMaskPass msk_t ev_assume_tgt := ⟨by
                    simp [Hmsk_t_assume]
                  ⟩
                  cStepsT
                  have Hmsk_t_assume_direct :
                      msk_t EventUnit.{u+1}
                        (subevent (E := agE.{u+1} «Σ»)
                          (F := crisE.{u+1} «Σ») EventUnit.{u+1}
                          (agE.Assume (iprop(winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (Et, Et) ∗ Pret_tgt) :
                            iProp «Σ»))) = true := by
                    simpa [ev_assume_tgt] using Hmsk_t_assume
                  simp only [Pret_tgt, yieldArg] at Hmsk_t_assume_direct
                  simp only [Hmsk_t_assume_direct, _root_.true_or, ite_true]
                  cNormT
                  have hEmptyUnion : Es \ Es ∪ Es = Es := by
                    set_solver
                  rw [hEmptyUnion]
                  iapply (wsim_assume_tgt_WP (Γ := Γ) (α := α) (β := β)
                    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
                    (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
                    (ps := true) (pt := true)
                    (P := iprop(winv (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) (Et, Et) ∗ Pret_tgt))
                    (i :=
                      { space := Et
                        remainder := Pret_tgt
                        iff := by
                          isplit <;> iintro H <;> iexact H })
                    (Ew := Es) (E := Es)
                    (HsubEw := HE) (HsubE := HE))
                  isplitl [hTid2]
                  · dsimp only [WP_remainder, Pret_tgt]
                    isplitl [hTid2]
                    · iexact hTid2
                    · ipure_intro
                      exact ⟨hret_vret, hvret_unit⟩
                  · cStepsT
                    iapply wsim_progress
                    iintro WINV
                    iapply (CIH false false)
                    isplitl [IST SIM]
                    · isplitl [IST]
                      · iexact IST
                      · iexact SIM
                    · iexact WINV

omit hsch in
@[rocq_alias wsim_yield_src]
theorem wsim_yield_src
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»} {Ep : CoPset × CoPset}
    {g : isim_rel.{u+1,rs,rt} «Σ»} {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t}
    {ps pt : Bool}
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (k_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (i_t : itree (crisE.{u+1} «Σ») R_t) :
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
      R_s R_t RR true pt (k_s ()) i_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
      i_t := by
  iintro SIM
  rw [yield_unfold]
  unfold Sch.choose_optbool
  cStepsS
  cForceS (ULift.up (none : Option Bool))
  iexact SIM

omit hsch in
@[rocq_alias wsim_yield_namespace_src]
theorem wsim_yield_namespace_src
    (N : Option Namespace)
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»} {Ep : CoPset × CoPset}
    {g : isim_rel.{u+1,rs,rt} «Σ»} {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t}
    {ps pt : Bool}
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (k_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (i_t : itree (crisE.{u+1} «Σ») R_t) :
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
      R_s R_t RR true pt (k_s ()) i_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N)) >>= k_s)
      i_t := by
  iintro SIM
  rw [yield_namespace_unfold]
  unfold Sch.choose_optbool
  cStepsS
  cForceS (ULift.up (none : Option Bool))
  iexact SIM

omit hsch in
@[rocq_alias wsim_yield_namespace_ir]
theorem wsim_yield_namespace_ir
    (N : Namespace)
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»}
    (g : isim_rel.{u+1,rs,rt} «Σ»)
    {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t}
    {ps pt : Bool}
    (k_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (k_t : Unit → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true) :
    iprop(
      Ist ∗
      (Ist -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          ((↑N : CoPset), ↑N) g R_s R_t RR true true
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) (some N))) >>= k_s)
          (k_t ()))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
      ((↑N : CoPset), ↑N) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) (some N))) >>= k_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_t) := by
  iintro H
  cCoind CIH g' Hg with (ps pt)
  istart
  iintro H
  icases H with ⟨IST, SIM⟩
  rw [yield_unfold (E := crisE.{u+1} «Σ»)]
  rw (occs := .pos [2]) [yield_namespace_unfold (N := some N)]
  unfold Sch.choose_optbool
  cStepsS
  cStepsT
  iintro %q
  cases q with
  | up ob =>
    cases ob with
    | none =>
      cStepsT
      cForceS (ULift.up (some false : Option Bool))
      cStepsS
      iapply (wsim_mono_knowledge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
        (Ep := ((↑N : CoPset), ↑N)) (g := g') (g0 := g) (RR := RR)
        (ps := true) (pt := true)
        (i_s := SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) (some N))) >>= k_s)
        (i_t := k_t ()))
      · intro Rs0 Rt0 RR0 ps0 pt0 i_src0 i_tgt0
        iintro P
        imodintro
        iapply Hg
        iexact P
      · iapply SIM
        iexact IST
    | some b =>
      cases b with
      | false =>
        cStepsT
        cForceS (ULift.up (some false : Option Bool))
        cStepsS
        iapply wsim_progress
        iintro WINV
        iapply (CIH false false)
        isplitl [IST SIM]
        · isplitl [IST]
          · iexact IST
          · iexact SIM
        · iexact WINV
      | true =>
        cStepsT
        cForceS (ULift.up (some true : Option Bool))
        let Pns : iProp «Σ» :=
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            ((↑N : CoPset), (↑N : CoPset))
        unfold option_Guarantee
        cNormS
        iapply (wsim_guarantee_src_WP (Γ := Γ) (α := α) (β := β)
          (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
          (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
          (ps := true) (pt := true) (P := Pns)
          (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (↑N : CoPset))
          (Ew := ↑N) (E := ↑N)
          (HsubEw := by intro p hp; exact hp)
          (HsubE := by intro p hp; exact hp))
        isplitl []
        · change ⊢@{iProp «Σ»} (iprop(True) : iProp «Σ»)
          ipure_intro
          trivial
        · cStepsS
          unfold Sch.yieldCall
          cStepsS
          rw [Hsps]
          cStepsS
          cStepsT
          let ev_call_src : crisE.{u+1} «Σ» Any.t.{u+1} :=
            subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
              (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)
          cases Hmsk_s_call :
              (msk_s Any.t.{u+1} ev_call_src ||
                SB.msk_default Any.t.{u+1} ev_call_src) with
          | false =>
            have Hmsk_s_call_raw : msk_s Any.t.{u+1} ev_call_src = false := by
              simpa [ev_call_src, SB.msk_default, subevent_call_cris_eq,
                      subevent_ag_cris_eq] using Hmsk_s_call
            simp only [ev_call_src] at Hmsk_s_call_raw
            cStepsS
            simp only [Hmsk_s_call_raw]
            cNormS
            iapply wsim_take_src
            iintro %bad
            exact False.elim bad.down.down
          | true =>
            have Hmsk_s_call_raw : msk_s Any.t.{u+1} ev_call_src = true := by
              simpa [ev_call_src, SB.msk_default] using Hmsk_s_call
            simp only [ev_call_src] at Hmsk_s_call_raw
            let ev_call_tgt : crisE.{u+1} «Σ» Any.t.{u+1} :=
              subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
                (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)
            letI : CMaskPass msk_s ev_call_src := ⟨Hmsk_s_call⟩
            letI : CMaskPass msk_t ev_call_tgt := ⟨by
              have Hmt : msk_t Any.t.{u+1} ev_call_tgt = true := by
                simpa [ev_call_tgt] using Hcall
              simp [Hmt]
            ⟩
            cNormS
            simp only [Hmsk_s_call_raw]
            cNormS
            rw [Hspt]
            cNormT
            cStepsT
            cCall [IST] as (ret) IST
            cStepsS
            cStepsT
            let ev_assume_src : crisE.{u+1} «Σ» EventUnit.{u+1} :=
              subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Assume Pns)
            cases Hmsk_s_assume :
                (msk_s EventUnit.{u+1} ev_assume_src ||
                  SB.msk_default EventUnit.{u+1} ev_assume_src) with
            | false =>
              have Hmsk_s_assume_raw :
                  msk_s EventUnit.{u+1} ev_assume_src = false := by
                simpa [ev_assume_src, Pns, SB.msk_default, subevent_call_cris_eq,
                        subevent_ag_cris_eq] using Hmsk_s_assume
              simp only [ev_assume_src, Pns] at Hmsk_s_assume_raw
              unfold option_Assume
              cStepsS
              simp only [Hmsk_s_assume_raw]
              cNormS
              iapply wsim_take_src
              iintro %bad
              exact False.elim bad.down.down
            | true =>
              have Hmsk_s_assume_raw :
                  msk_s EventUnit.{u+1} ev_assume_src = true := by
                simpa [ev_assume_src, Pns, SB.msk_default] using Hmsk_s_assume
              simp only [ev_assume_src, Pns] at Hmsk_s_assume_raw
              letI : CMaskPass msk_s ev_assume_src := ⟨Hmsk_s_assume⟩
              unfold option_Assume
              cNormS
              cNormS
              iapply (wsim_assume_src_WP (Γ := Γ) (α := α) (β := β)
                (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
                (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
                (ps := true) (pt := true) (P := Pns)
                (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (↑N : CoPset)))
              iintro _
              cStepsS
              simp only [WP_space, «WP».space]
              have hNsUnion :
                  ((↑N : CoPset) \ (↑N : CoPset)) ∪ (↑N : CoPset) =
                    (↑N : CoPset) := by
                set_solver
              rw [hNsUnion]
              iapply wsim_progress
              iintro WINV
              iapply (CIH false false)
              isplitl [IST SIM]
              · isplitl [IST]
                · iexact IST
                · iexact SIM
              · iexact WINV

omit hsch in
@[rocq_alias wsim_yield_namespace_N_N]
theorem wsim_yield_namespace_N_N
    (N_s N_t : Namespace) (E : CoPset)
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»}
    (g : isim_rel.{u+1,rs,rt} «Σ»)
    {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t}
    {ps pt : Bool}
    (k_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (k_t : Unit → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (Hsub : (↑N_t : CoPset) ⊆ (↑N_s : CoPset))
    (HEq : E = (↑N_s : CoPset) \ (↑N_t : CoPset)) :
    iprop(
      Ist ∗
      (Ist -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (E, E) g R_s R_t RR true true
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) (some N_s))) >>= k_s)
          (k_t ()))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
      (E, E) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) (some N_s))) >>= k_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) (some N_t))) >>= k_t) := by
  rcases Himg with ⟨Ht, Hc, Ha, Har, Hg⟩
  subst E
  let Erest : CoPset := (↑N_s : CoPset) \ (↑N_t : CoPset)
  let Ens : CoPset := ↑N_s
  let Ent : CoPset := ↑N_t
  iintro H
  cCoind CIH g' Hg' with (ps pt)
  istart
  iintro H
  icases H with ⟨IST, SIM⟩
  rw (occs := .pos [2]) [yield_namespace_unfold (N := some N_s)]
  rw (occs := .pos [1]) [yield_namespace_unfold (N := some N_t)]
  unfold Sch.choose_optbool
  cStepsS
  cStepsT
  iintro %q
  cases q with
  | up ob =>
    cases ob with
    | none =>
      cStepsT
      cForceS (ULift.up (some false : Option Bool))
      iapply (wsim_mono_knowledge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (Ep := (Erest, Erest))
        (g := g') (g0 := g) (RR := RR)
        (ps := true) (pt := true)
        (i_s := SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) (some N_s))) >>= k_s)
        (i_t := k_t ()))
      · intro Rs0 Rt0 RR0 ps0 pt0 i_src0 i_tgt0
        iintro P
        imodintro
        iapply Hg'
        iexact P
      · iapply SIM
        iexact IST
    | some b =>
      cases b with
      | false =>
        cStepsT
        cForceS (ULift.up (some false : Option Bool))
        iapply wsim_progress
        iintro WINV
        iapply (CIH false false)
        isplitl [IST SIM]
        · isplitl [IST]
          · iexact IST
          · iexact SIM
        · iexact WINV
      | true =>
        let Pnt : iProp «Σ» :=
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ent, Ent)
        let Pns : iProp «Σ» :=
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ens, Ens)
        unfold option_Guarantee
        cStepsT
        iintro _
        simp only [«WP».space]
        have hNtUnion : Erest ∪ Ent = Ens := by
          dsimp [Erest, Ent, Ens]
          set_solver
        rw [hNtUnion]
        cForceS (ULift.up (some true : Option Bool))
        iapply (wsim_guarantee_src_WP (Γ := Γ) (α := α) (β := β)
          (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
          (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
          (ps := true) (pt := true) (P := Pns)
          (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ens)
          (Ew := Ens) (E := Ens)
          (HsubEw := by intro p hp; exact hp)
          (HsubE := by intro p hp; exact hp))
        isplitl []
        · change ⊢@{iProp «Σ»} (iprop(True) : iProp «Σ»)
          ipure_intro
          trivial
        · cStepsS
          simp only [WP_space, «WP».space]
          unfold Sch.yieldCall
          cStepsS
          rw [Hsps]
          cStepsS
          cStepsT
          let ev_call_src : crisE.{u+1} «Σ» Any.t.{u+1} :=
            subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
              (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)
          cases Hmsk_s_call :
              (msk_s Any.t.{u+1} ev_call_src ||
                SB.msk_default Any.t.{u+1} ev_call_src) with
          | false =>
            have Hmsk_s_call_raw : msk_s Any.t.{u+1} ev_call_src = false := by
              simpa [ev_call_src, SB.msk_default, subevent_call_cris_eq,
                      subevent_ag_cris_eq] using Hmsk_s_call
            simp only [ev_call_src] at Hmsk_s_call_raw
            cStepsS
            simp only [Hmsk_s_call_raw]
            cNormS
            iapply wsim_take_src
            iintro %bad
            exact False.elim bad.down.down
          | true =>
            have Hmsk_s_call_raw : msk_s Any.t.{u+1} ev_call_src = true := by
              simpa [ev_call_src, SB.msk_default] using Hmsk_s_call
            simp only [ev_call_src] at Hmsk_s_call_raw
            let ev_call_tgt : crisE.{u+1} «Σ» Any.t.{u+1} :=
              subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
                (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)
            letI : CMaskPass msk_s ev_call_src := ⟨Hmsk_s_call⟩
            letI : CMaskPass msk_t ev_call_tgt := ⟨by
              have Hmt : msk_t Any.t.{u+1} ev_call_tgt = true := by
                simpa [ev_call_tgt] using Hcall
              simp [Hmt]
            ⟩
            cNormS
            simp only [Hmsk_s_call_raw]
            cNormS
            rw [Hspt]
            cNormT
            cStepsT
            cCall [IST] as (ret) IST
            cStepsS
            cStepsT
            let ev_assume_src : crisE.{u+1} «Σ» EventUnit.{u+1} :=
              subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Assume Pns)
            cases Hmsk_s_assume :
                (msk_s EventUnit.{u+1} ev_assume_src ||
                  SB.msk_default EventUnit.{u+1} ev_assume_src) with
            | false =>
              have Hmsk_s_assume_raw :
                  msk_s EventUnit.{u+1} ev_assume_src = false := by
                simpa [ev_assume_src, Pns, SB.msk_default, subevent_call_cris_eq,
                        subevent_ag_cris_eq] using Hmsk_s_assume
              simp only [ev_assume_src, Pns] at Hmsk_s_assume_raw
              unfold option_Assume
              cStepsS
              rw [Hmsk_s_assume_raw]
              cNormS
              iapply wsim_take_src
              iintro %bad
              exact False.elim bad.down.down
            | true =>
              have Hmsk_s_assume_raw :
                  msk_s EventUnit.{u+1} ev_assume_src = true := by
                simpa [ev_assume_src, Pns, SB.msk_default] using Hmsk_s_assume
              simp only [ev_assume_src, Pns] at Hmsk_s_assume_raw
              letI : CMaskPass msk_s ev_assume_src := ⟨Hmsk_s_assume⟩
              unfold option_Assume
              cNormS
              cNormS
              iapply (wsim_assume_src_WP (Γ := Γ) (α := α) (β := β)
                (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
                (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
                (ps := true) (pt := true) (P := Pns)
                (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ens))
              iintro _
              cStepsS
              simp only [WP_space, «WP».space]
              have hNsUnion : (Ens \ Ens) ∪ Ens = Ens := by
                set_solver
              rw [hNsUnion]
              let ev_assume_tgt : crisE.{u+1} «Σ» EventUnit.{u+1} :=
                subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                  EventUnit.{u+1} (agE.Assume Pnt)
              have Hmsk_t_assume : msk_t EventUnit.{u+1} ev_assume_tgt = true := by
                simpa [ev_assume_tgt, Pnt] using Ha Pnt
              letI : CMaskPass msk_t ev_assume_tgt := ⟨by
                simp [Hmsk_t_assume]
              ⟩
              cStepsT
              have Hmsk_t_assume_direct :
                  msk_t EventUnit.{u+1}
                    (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                      EventUnit.{u+1} (agE.Assume Pnt)) = true := by
                simpa [ev_assume_tgt] using Hmsk_t_assume
              simp only [Pnt, Ent] at Hmsk_t_assume_direct
              cNormT
              iapply (wsim_assume_tgt_WP (Γ := Γ) (α := α) (β := β)
                (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
                (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
                (ps := true) (pt := true) (P := Pnt)
                (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ent)
                (Ew := Ens) (E := Ens)
                (HsubEw := Hsub) (HsubE := Hsub))
              isplitl []
              · change ⊢@{iProp «Σ»} (iprop(True) : iProp «Σ»)
                ipure_intro
                trivial
              · cStepsT
                simp only [WP_space, «WP».space]
                have hBack : Ens \ Ent = Erest := by
                  rfl
                rw [hBack]
                cStepsT
                iapply wsim_progress
                iintro WINV
                iapply (CIH false false)
                isplitl [IST SIM]
                · isplitl [IST]
                  · iexact IST
                  · iexact SIM
                · iexact WINV

@[rocq_alias wsim_yield_namespace_i_N]
theorem wsim_yield_namespace_i_N
    (E_s : CoPset) (N_t : Namespace) (mtid stid : Nat)
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»}
    (g : isim_rel.{u+1,rs,rt} «Σ»)
    {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t}
    {ps pt : Bool}
    (k_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (k_t : Unit → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) =
        fsp_some (fspec_to_rel
          (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) E_s)))
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (Hsub : (↑N_t : CoPset) ⊆ E_s) :
    iprop(
      Ist ∗
      SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid ∗
      (Ist -∗
        SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (E_s \ (↑N_t : CoPset), E_s \ (↑N_t : CoPset)) g
          R_s R_t RR true true
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
          (k_t ()))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
      (E_s \ (↑N_t : CoPset), E_s \ (↑N_t : CoPset)) g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) (some N_t))) >>= k_t) := by
  rcases Himg with ⟨Ht, Hc, Ha, Har, Hg⟩
  let Erest : CoPset := E_s \ (↑N_t : CoPset)
  let Ent : CoPset := ↑N_t
  iintro H
  cCoind CIH g' Hg' with (ps pt)
  istart
  iintro H
  icases H with ⟨IST, hTid, SIM⟩
  rw (occs := .pos [2]) [yield_unfold (E := crisE.{u+1} «Σ»)]
  rw (occs := .pos [1]) [yield_namespace_unfold (N := some N_t)]
  unfold Sch.choose_optbool
  cStepsS
  cStepsT
  iintro %q
  cases q with
  | up ob =>
    cases ob with
    | none =>
      cStepsT
      cForceS (ULift.up (some false : Option Bool))
      iapply (wsim_mono_knowledge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (Ep := (Erest, Erest))
        (g := g') (g0 := g) (RR := RR)
        (ps := true) (pt := true)
        (i_s := SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield (E := crisE.{u+1} «Σ»))) >>= k_s)
        (i_t := k_t ()))
      · intro Rs0 Rt0 RR0 ps0 pt0 i_src0 i_tgt0
        iintro P
        imodintro
        iapply Hg'
        iexact P
      · iapply SIM $$ IST
        iexact hTid
    | some b =>
      cases b with
      | false =>
        cStepsT
        cForceS (ULift.up (some false : Option Bool))
        iapply wsim_progress
        iintro WINV
        iapply (CIH false false)
        isplitl [IST hTid SIM]
        · isplitl [IST]
          · iexact IST
          · isplitl [hTid]
            · iexact hTid
            · iexact SIM
        · iexact WINV
      | true =>
        let Pnt : iProp «Σ» :=
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ent, Ent)
        unfold option_Guarantee
        cStepsT
        iintro _
        simp only [«WP».space]
        have hNtUnion : Erest ∪ Ent = E_s := by
          dsimp [Erest, Ent]
          set_solver
        rw [hNtUnion]
        cForceS (ULift.up (some true : Option Bool))
        cStepsS
        letI : COptionNorm
            (PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})))
            (fsp_some (fspec_to_rel
              (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) E_s))) := ⟨Hsps⟩
        unfold Sch.yieldCall
        cStepsS
        rw [Hsps]
        unfold fsp_some
        let yieldFSpec : fspec.{u+1} «Σ» :=
          SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) E_s
        let yieldMeta : yieldFSpec.meta :=
          ((stid, mtid), (ULift.up () : SchUnit.{u}))
        cStepsS
        cForceS yieldMeta
        let yieldArg : Any.t.{u+1} :=
          (((ULift.up () : SchUnit.{u})↑) : Any.t.{u+1})
        cForceS yieldArg
        ieval (dsimp [yieldFSpec, yieldMeta, SchA.yield_spec, SchA.fspec_sch,
          fspec_winv])
        iapply (wsim_guarantee_src_WP (Γ := Γ) (α := α) (β := β)
          (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
          (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
          (ps := true) (pt := true)
          (P := iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (E_s, E_s) ∗
            SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) mtid stid ∗
            ⌜yieldArg = Sch.yieldArg ∧ Sch.yieldArg = yieldArg⌝))
          (i :=
            { space := E_s
              remainder := iprop(
                SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mtid stid ∗
                ⌜yieldArg = Sch.yieldArg ∧ Sch.yieldArg = yieldArg⌝)
              iff := by
                isplit <;> iintro H <;> iexact H })
          (Ew := E_s) (E := E_s)
          (HsubEw := by intro p hp; exact hp)
          (HsubE := by intro p hp; exact hp))
        isplitl [hTid]
        · dsimp only [WP_remainder]
          isplitl [hTid]
          · iexact hTid
          · ipure_intro
            constructor <;> rfl
        cStepsS
        cStepsT
        let ev_call_src : crisE.{u+1} «Σ» Any.t.{u+1} :=
          subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
            (callE.Call (fn_name SchHdr.yield.{u}) yieldArg)
        cases Hmsk_s_call :
            (msk_s Any.t.{u+1} ev_call_src ||
              SB.msk_default Any.t.{u+1} ev_call_src) with
        | false =>
          have Hmsk_s_call_raw : msk_s Any.t.{u+1} ev_call_src = false := by
            simpa [ev_call_src, yieldArg, SB.msk_default, subevent_call_cris_eq,
                    subevent_ag_cris_eq] using Hmsk_s_call
          simp only [ev_call_src, yieldArg] at Hmsk_s_call_raw
          cStepsS
          simp only [yieldArg, Hmsk_s_call_raw]
          cNormS
          iapply wsim_take_src
          iintro %bad
          exact False.elim bad.down.down
        | true =>
          have Hmsk_s_call_raw : msk_s Any.t.{u+1} ev_call_src = true := by
            simpa [ev_call_src, yieldArg, SB.msk_default] using Hmsk_s_call
          simp only [ev_call_src, yieldArg] at Hmsk_s_call_raw
          let ev_call_tgt : crisE.{u+1} «Σ» Any.t.{u+1} :=
            subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
              (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)
          letI : CMaskPass msk_s ev_call_src := ⟨Hmsk_s_call⟩
          letI : CMaskPass msk_t ev_call_tgt := ⟨by
            have Hmt : msk_t Any.t.{u+1} ev_call_tgt = true := by
              simpa [ev_call_tgt] using Hcall
            simp [Hmt]
          ⟩
          cNormS
          rw [Hspt]
          cNormT
          cStepsT
          cCall [IST] as (ret) IST
          cStepsT
          let ev_take : crisE.{u+1} «Σ» Any.t.{u+1} :=
            subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
              (coreE.Take Any.t.{u+1})
          cases Hmsk_s_take :
              (msk_s Any.t.{u+1} ev_take ||
                SB.msk_default Any.t.{u+1} ev_take) with
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            cStepsS
            iintro %bad
            exact False.elim bad.down.down
          | true =>
            letI : CMaskPass msk_s ev_take := ⟨Hmsk_s_take⟩
            cStepsS
            iintro %vret
            cStepsS
            let Ppost : iProp «Σ» :=
              iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (E_s, E_s) ∗
                SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mtid stid ∗
                ⌜ret = vret ∧ vret = yieldArg⌝)
            let ev_assume_src : crisE.{u+1} «Σ» EventUnit.{u+1} :=
              subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Assume Ppost)
            cases Hmsk_s_assume :
                (msk_s EventUnit.{u+1} ev_assume_src ||
                  SB.msk_default EventUnit.{u+1} ev_assume_src) with
            | false =>
              have Hmsk_s_assume_raw :
                  msk_s EventUnit.{u+1} ev_assume_src = false := by
                simpa [ev_assume_src, Ppost, SB.msk_default, subevent_call_cris_eq,
                        subevent_ag_cris_eq] using Hmsk_s_assume
              simp only [ev_assume_src, Ppost] at Hmsk_s_assume_raw
              cStepsS
              rw [Hmsk_s_assume_raw]
              cNormS
              iapply wsim_take_src
              iintro %bad
              exact False.elim bad.down.down
            | true =>
              have Hmsk_s_assume_raw :
                  msk_s EventUnit.{u+1} ev_assume_src = true := by
                simpa [ev_assume_src, Ppost, SB.msk_default] using Hmsk_s_assume
              simp only [ev_assume_src, Ppost] at Hmsk_s_assume_raw
              letI : CMaskPass msk_s ev_assume_src := ⟨Hmsk_s_assume⟩
              cStepsS
              rw [Hmsk_s_assume_raw]
              cStepsS
              iintro ASM
              icases ASM with ⟨WEs, hTid2, hPureRet⟩
              cStepsS
              iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
                (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
                (g := g') (RR := RR) (ps := true) (pt := true)
                (Ew := E_s \ E_s) (E := E_s \ E_s)
                (Ew' := E_s) (E' := E_s))
              isplitl [WEs]
              · iexact WEs
              · have hEmptyUnion : (E_s \ E_s) ∪ E_s = E_s := by
                  set_solver
                rw [hEmptyUnion]
                let ev_assume_tgt : crisE.{u+1} «Σ» EventUnit.{u+1} :=
                  subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                    EventUnit.{u+1} (agE.Assume Pnt)
                have Hmsk_t_assume : msk_t EventUnit.{u+1} ev_assume_tgt = true := by
                  simpa [ev_assume_tgt, Pnt] using Ha Pnt
                letI : CMaskPass msk_t ev_assume_tgt := ⟨by
                  simp [Hmsk_t_assume]
                ⟩
                unfold option_Assume
                cStepsT
                have Hmsk_t_assume_direct :
                    msk_t EventUnit.{u+1}
                      (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                        EventUnit.{u+1} (agE.Assume Pnt)) = true := by
                  simpa [ev_assume_tgt] using Hmsk_t_assume
                simp only [Pnt, Ent] at Hmsk_t_assume_direct
                cNormT
                iapply (wsim_assume_tgt_WP (Γ := Γ) (α := α) (β := β)
                  (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
                  (R_s := R_s) (R_t := R_t) (g := g') (RR := RR)
                  (ps := true) (pt := true) (P := Pnt)
                  (i := WP_refl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ent)
                  (Ew := E_s) (E := E_s)
                  (HsubEw := Hsub) (HsubE := Hsub))
                isplitl []
                · change ⊢@{iProp «Σ»} (iprop(True) : iProp «Σ»)
                  ipure_intro
                  trivial
                · cStepsT
                  simp only [WP_space, «WP».space]
                  have hBack : E_s \ Ent = Erest := by
                    rfl
                  rw [hBack]
                  cStepsT
                  iapply wsim_progress
                  iintro WINV
                  iapply (CIH false false)
                  isplitl [IST hTid2 SIM]
                  · isplitl [IST]
                    · iexact IST
                    · isplitl [hTid2]
                      · iexact hTid2
                      · iexact SIM
                  · iexact WINV

/-! ## Scheduler source-side relation (`SREL`) -/

omit hsub hinv hcris hsch in
abbrev srel_type.{v,r} («Σ» : GRA.{v+1}) :=
  (R : Type r) → Bool →
    itree (crisE.{v} «Σ») R → itree (crisE.{v} «Σ») R → Prop

omit hsub hinv hcris hsch in
@[rocq_alias srel_def]
inductive srel_def
    (coself : srel_type.{u+1,u+2} «Σ») {R : Type (u+2)}
    (self : Bool → itree (crisE.{u+1} «Σ») R →
      itree (crisE.{u+1} «Σ») R → Prop) :
    Bool → itree (crisE.{u+1} «Σ») R →
      itree (crisE.{u+1} «Σ») R → Prop where
  | srel_def_ret (p : Bool) (r : R) (SRELEQ : True) :
      srel_def coself self p
        (Ret (E := crisE.{u+1} «Σ») r)
        (Ret (E := crisE.{u+1} «Σ») r)
  | srel_def_tau (p : Bool)
      (itr_src itr_tgt : itree (crisE.{u+1} «Σ») R)
      (SRELTAU : True)
      (SELF : coself R false itr_src itr_tgt) :
      srel_def coself self p (Tau itr_src) (Tau itr_tgt)
  | srel_def_tau_r (p : Bool)
      (itr_src itr_tgt : itree (crisE.{u+1} «Σ») R)
      (SRELTAUR : True)
      (SELF : self true itr_src itr_tgt) :
      srel_def coself self p itr_src (Tau itr_tgt)
  | srel_def_choose_diff (p : Bool) (X : Type (u+2))
      (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
      (SRELCHOOSEDIFF : True)
      (SELF : ∀ x_src : X, ∃ x_tgt : X,
        coself R false (ktr_src x_src) (ktr_tgt x_tgt)) :
      srel_def coself self p
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_src x)
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_tgt x)
  | srel_def_choose_r (p : Bool) (X : Type (u+2))
      (itr_src : itree (crisE.{u+1} «Σ») R)
      (ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
      (SRELCHOOSER : True)
      (SELF : ∃ x : X, self true itr_src (ktr_tgt x)) :
      srel_def coself self p itr_src
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_tgt x)
  | srel_def_choose (p : Bool) (X : Type (u+2))
      (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
      (SRELCHOOSE : True)
      (SELF : ∀ x : X, coself R false (ktr_src x) (ktr_tgt x)) :
      srel_def coself self p
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_src x)
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_tgt x)
  | srel_def_take (p : Bool) (X : Type (u+2))
      (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
      (SRELTAKE : True)
      (SELF : ∀ x : X, coself R false (ktr_src x) (ktr_tgt x)) :
      srel_def coself self p
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Take X)) ;; ktr_src x)
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Take X)) ;; ktr_tgt x)
  | srel_def_io (p : Bool) (I O : Type (u+2)) (f : String) (i : I)
      (ktr_src ktr_tgt : O → itree (crisE.{u+1} «Σ») R)
      (SRELIO : True)
      (SELF : ∀ x : O, coself R false (ktr_src x) (ktr_tgt x)) :
      srel_def coself self p
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») O
            (coreE.IO (O := I) (I := O) f i)) ;; ktr_src x)
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») O
            (coreE.IO (O := I) (I := O) f i)) ;; ktr_tgt x)
  | srel_def_assume (p : Bool) (P : iProp «Σ»)
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELASSUME : True)
      (SELF : coself R false (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
      srel_def coself self p
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Assume P)) ;; ktr_src x)
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Assume P)) ;; ktr_tgt x)
  | srel_def_assumeres (p : Bool) (r : GRAUR «Σ»)
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELASSUMERES : True)
      (SELF : coself R false (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
      srel_def coself self p
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.AssumeRes r)) ;; ktr_src x)
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.AssumeRes r)) ;; ktr_tgt x)
  | srel_def_guarantee (p : Bool) (P : iProp «Σ»)
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELGUARANTEE : True)
      (SELF : coself R false (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
      srel_def coself self p
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Guarantee P)) ;; ktr_src x)
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Guarantee P)) ;; ktr_tgt x)
  | srel_def_call (p : Bool) (fn : String) (args : Any.t.{u+1})
      (ktr_src ktr_tgt : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELGUARANTEE : True)
      (SELF : ∀ x : Any.t.{u+1}, coself R false (ktr_src x) (ktr_tgt x)) :
      srel_def coself self p
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (callE.Call fn args)) ;; ktr_src x)
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (callE.Call fn args)) ;; ktr_tgt x)
  | srel_def_spawn (p : Bool) (fn : String) (args : Any.t.{u+1})
      (ktr_src ktr_tgt : EventNat.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELSPAWN : True)
      (SELF : ∀ x : EventNat.{u+1}, coself R false (ktr_src x) (ktr_tgt x)) :
      srel_def coself self p
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventNat.{u+1} (callE.Spawn fn args)) ;; ktr_src x)
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventNat.{u+1} (callE.Spawn fn args)) ;; ktr_tgt x)
  | srel_def_yield (p : Bool) (n : Nat)
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELYIELD : True)
      (SELF : ∀ x : EventUnit.{u+1}, coself R false (ktr_src x) (ktr_tgt x)) :
      srel_def coself self p
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (callE.Yield n)) ;; ktr_src x)
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (callE.Yield n)) ;; ktr_tgt x)
  | srel_def_get_tid (p : Bool)
      (ktr_src ktr_tgt : EventNat.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELGETTID : True)
      (SELF : ∀ x : EventNat.{u+1}, coself R false (ktr_src x) (ktr_tgt x)) :
      srel_def coself self p
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventNat.{u+1} callE.GetTid) ;; ktr_src x)
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventNat.{u+1} callE.GetTid) ;; ktr_tgt x)
  | srel_def_sput (p : Bool) (k : key) (v : Any.t.{u+1})
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELSPUT : True)
      (SELF : ∀ x : EventUnit.{u+1}, coself R false (ktr_src x) (ktr_tgt x)) :
      srel_def coself self p
        (x <- (trigger (E := pgE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (pgE.SPut k v)) ;; ktr_src x)
        (x <- (trigger (E := pgE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (pgE.SPut k v)) ;; ktr_tgt x)
  | srel_def_sget (p : Bool) (k : key)
      (ktr_src ktr_tgt : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELSGET : True)
      (SELF : ∀ x : Any.t.{u+1}, coself R false (ktr_src x) (ktr_tgt x)) :
      srel_def coself self p
        (x <- (trigger (E := pgE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (pgE.SGet k)) ;; ktr_src x)
        (x <- (trigger (E := pgE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (pgE.SGet k)) ;; ktr_tgt x)

omit hsub hinv hcris hsch in
@[rocq_alias _srel]
inductive _srel (srel : srel_type.{u+1,u+2} «Σ») (R : Type (u+2)) :
    Bool → itree (crisE.{u+1} «Σ») R →
      itree (crisE.{u+1} «Σ») R → Prop where
  | srel_def_ret (p : Bool) (r : R) (SRELEQ : True) :
      _srel srel R p
        (Ret (E := crisE.{u+1} «Σ») r)
        (Ret (E := crisE.{u+1} «Σ») r)
  | srel_def_tau (p : Bool)
      (itr_src itr_tgt : itree (crisE.{u+1} «Σ») R)
      (SRELTAU : True)
      (SELF : srel R false itr_src itr_tgt) :
      _srel srel R p (Tau itr_src) (Tau itr_tgt)
  | srel_def_tau_r (p : Bool)
      (itr_src itr_tgt : itree (crisE.{u+1} «Σ») R)
      (SRELTAUR : True)
      (SELF : _srel srel R true itr_src itr_tgt) :
      _srel srel R p itr_src (Tau itr_tgt)
  | srel_def_choose_diff (p : Bool) (X : Type (u+2))
      (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
      (choose : X → X)
      (SRELCHOOSEDIFF : True)
      (SELF : ∀ x_src : X, srel R false (ktr_src x_src) (ktr_tgt (choose x_src))) :
      _srel srel R p
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_src x)
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_tgt x)
  | srel_def_choose_r (p : Bool) (X : Type (u+2))
      (itr_src : itree (crisE.{u+1} «Σ») R)
      (ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
      (x : X)
      (SRELCHOOSER : True)
      (SELF : _srel srel R true itr_src (ktr_tgt x)) :
      _srel srel R p itr_src
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_tgt x)
  | srel_def_choose (p : Bool) (X : Type (u+2))
      (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
      (SRELCHOOSE : True)
      (SELF : ∀ x : X, srel R false (ktr_src x) (ktr_tgt x)) :
      _srel srel R p
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_src x)
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Choose X)) ;; ktr_tgt x)
  | srel_def_take (p : Bool) (X : Type (u+2))
      (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
      (SRELTAKE : True)
      (SELF : ∀ x : X, srel R false (ktr_src x) (ktr_tgt x)) :
      _srel srel R p
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Take X)) ;; ktr_src x)
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Take X)) ;; ktr_tgt x)
  | srel_def_io (p : Bool) (I O : Type (u+2)) (f : String) (i : I)
      (ktr_src ktr_tgt : O → itree (crisE.{u+1} «Σ») R)
      (SRELIO : True)
      (SELF : ∀ x : O, srel R false (ktr_src x) (ktr_tgt x)) :
      _srel srel R p
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») O
            (coreE.IO (O := I) (I := O) f i)) ;; ktr_src x)
        (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») O
            (coreE.IO (O := I) (I := O) f i)) ;; ktr_tgt x)
  | srel_def_assume (p : Bool) (P : iProp «Σ»)
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELASSUME : True)
      (SELF : srel R false (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
      _srel srel R p
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Assume P)) ;; ktr_src x)
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Assume P)) ;; ktr_tgt x)
  | srel_def_assumeres (p : Bool) (r : GRAUR «Σ»)
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELASSUMERES : True)
      (SELF : srel R false (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
      _srel srel R p
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.AssumeRes r)) ;; ktr_src x)
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.AssumeRes r)) ;; ktr_tgt x)
  | srel_def_guarantee (p : Bool) (P : iProp «Σ»)
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELGUARANTEE : True)
      (SELF : srel R false (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
      _srel srel R p
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Guarantee P)) ;; ktr_src x)
        (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Guarantee P)) ;; ktr_tgt x)
  | srel_def_call (p : Bool) (fn : String) (args : Any.t.{u+1})
      (ktr_src ktr_tgt : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELGUARANTEE : True)
      (SELF : ∀ x : Any.t.{u+1}, srel R false (ktr_src x) (ktr_tgt x)) :
      _srel srel R p
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (callE.Call fn args)) ;; ktr_src x)
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (callE.Call fn args)) ;; ktr_tgt x)
  | srel_def_spawn (p : Bool) (fn : String) (args : Any.t.{u+1})
      (ktr_src ktr_tgt : EventNat.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELSPAWN : True)
      (SELF : ∀ x : EventNat.{u+1}, srel R false (ktr_src x) (ktr_tgt x)) :
      _srel srel R p
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventNat.{u+1} (callE.Spawn fn args)) ;; ktr_src x)
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventNat.{u+1} (callE.Spawn fn args)) ;; ktr_tgt x)
  | srel_def_yield (p : Bool) (n : Nat)
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELYIELD : True)
      (SELF : ∀ x : EventUnit.{u+1}, srel R false (ktr_src x) (ktr_tgt x)) :
      _srel srel R p
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (callE.Yield n)) ;; ktr_src x)
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (callE.Yield n)) ;; ktr_tgt x)
  | srel_def_get_tid (p : Bool)
      (ktr_src ktr_tgt : EventNat.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELGETTID : True)
      (SELF : ∀ x : EventNat.{u+1}, srel R false (ktr_src x) (ktr_tgt x)) :
      _srel srel R p
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventNat.{u+1} callE.GetTid) ;; ktr_src x)
        (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventNat.{u+1} callE.GetTid) ;; ktr_tgt x)
  | srel_def_sput (p : Bool) (k : key) (v : Any.t.{u+1})
      (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELSPUT : True)
      (SELF : ∀ x : EventUnit.{u+1}, srel R false (ktr_src x) (ktr_tgt x)) :
      _srel srel R p
        (x <- (trigger (E := pgE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (pgE.SPut k v)) ;; ktr_src x)
        (x <- (trigger (E := pgE.{u+1}) (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (pgE.SPut k v)) ;; ktr_tgt x)
  | srel_def_sget (p : Bool) (k : key)
      (ktr_src ktr_tgt : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R)
      (SRELSGET : True)
      (SELF : ∀ x : Any.t.{u+1}, srel R false (ktr_src x) (ktr_tgt x)) :
      _srel srel R p
        (x <- (trigger (E := pgE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (pgE.SGet k)) ;; ktr_src x)
        (x <- (trigger (E := pgE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (pgE.SGet k)) ;; ktr_tgt x)

/-
Lean rejects Rocq's nested-inductive presentation
`srel_intro : srel_def srel (_srel srel R) ... → _srel srel R ...` because
the recursive relation occurs as a parameter of `srel_def`.  The constructors
above are the strictly-positive expansion accepted by Lean.  This transparent
constructor function restores the exact Rocq construction interface.
-/
omit hsub hinv hcris hsch in
@[rocq_alias srel_intro]
noncomputable def _srel.srel_intro
    {srel : srel_type.{u+1,u+2} «Σ»} {R : Type (u+2)}
    {p : Bool} {itr_src itr_tgt : itree (crisE.{u+1} «Σ») R}
    (STEP : srel_def srel ((@_srel «Σ») srel R) p itr_src itr_tgt) :
    _srel srel R p itr_src itr_tgt := by
  cases STEP with
  | srel_def_ret r SRELEQ =>
      exact _srel.srel_def_ret p r SRELEQ
  | srel_def_tau itr_src itr_tgt SRELTAU SELF =>
      exact _srel.srel_def_tau p itr_src itr_tgt SRELTAU SELF
  | srel_def_tau_r itr_src itr_tgt SRELTAUR SELF =>
      exact _srel.srel_def_tau_r p itr_src itr_tgt SRELTAUR SELF
  | srel_def_choose_diff X ktr_src ktr_tgt SRELCHOOSEDIFF SELF =>
      let choose : X → X := fun x_src => Classical.choose (SELF x_src)
      exact _srel.srel_def_choose_diff p X ktr_src ktr_tgt choose
        SRELCHOOSEDIFF (fun x_src => Classical.choose_spec (SELF x_src))
  | srel_def_choose_r X itr_src ktr_tgt SRELCHOOSER SELF =>
      rcases SELF with ⟨x, SELF⟩
      exact _srel.srel_def_choose_r p X itr_src ktr_tgt x SRELCHOOSER SELF
  | srel_def_choose X ktr_src ktr_tgt SRELCHOOSE SELF =>
      exact _srel.srel_def_choose p X ktr_src ktr_tgt SRELCHOOSE SELF
  | srel_def_take X ktr_src ktr_tgt SRELTAKE SELF =>
      exact _srel.srel_def_take p X ktr_src ktr_tgt SRELTAKE SELF
  | srel_def_io I O f i ktr_src ktr_tgt SRELIO SELF =>
      exact _srel.srel_def_io p I O f i ktr_src ktr_tgt SRELIO SELF
  | srel_def_assume P ktr_src ktr_tgt SRELASSUME SELF =>
      exact _srel.srel_def_assume p P ktr_src ktr_tgt SRELASSUME SELF
  | srel_def_assumeres r ktr_src ktr_tgt SRELASSUMERES SELF =>
      exact _srel.srel_def_assumeres p r ktr_src ktr_tgt SRELASSUMERES SELF
  | srel_def_guarantee P ktr_src ktr_tgt SRELGUARANTEE SELF =>
      exact _srel.srel_def_guarantee p P ktr_src ktr_tgt SRELGUARANTEE SELF
  | srel_def_call fn args ktr_src ktr_tgt SRELGUARANTEE SELF =>
      exact _srel.srel_def_call p fn args ktr_src ktr_tgt SRELGUARANTEE SELF
  | srel_def_spawn fn args ktr_src ktr_tgt SRELSPAWN SELF =>
      exact _srel.srel_def_spawn p fn args ktr_src ktr_tgt SRELSPAWN SELF
  | srel_def_yield n ktr_src ktr_tgt SRELYIELD SELF =>
      exact _srel.srel_def_yield p n ktr_src ktr_tgt SRELYIELD SELF
  | srel_def_get_tid ktr_src ktr_tgt SRELGETTID SELF =>
      exact _srel.srel_def_get_tid p ktr_src ktr_tgt SRELGETTID SELF
  | srel_def_sput k v ktr_src ktr_tgt SRELSPUT SELF =>
      exact _srel.srel_def_sput p k v ktr_src ktr_tgt SRELSPUT SELF
  | srel_def_sget k ktr_src ktr_tgt SRELSGET SELF =>
      exact _srel.srel_def_sget p k ktr_src ktr_tgt SRELSGET SELF

omit hsub hinv hcris hsch in
@[rocq_alias srel]
def srel : srel_type.{u+1,u+2} «Σ» :=
  paco4 (@_srel «Σ») Bot4

omit hsub hinv hcris hsch in
@[rocq_alias _srel_tarski]
theorem _srel_tarski
    {srel : srel_type.{u+1,u+2} «Σ»} {R : Type (u+2)}
    (rel : Bool → itree (crisE.{u+1} «Σ») R →
      itree (crisE.{u+1} «Σ») R → Prop)
    (FIX : ∀ p itr_src itr_tgt,
      srel_def srel rel p itr_src itr_tgt → rel p itr_src itr_tgt) :
    @_srel «Σ» srel R <3= rel := by
  intro p itr_src itr_tgt PR
  induction PR with
  | srel_def_ret p x H =>
      apply FIX
      exact srel_def.srel_def_ret (coself := srel) (self := rel) p x H
  | srel_def_tau p itr_src itr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_tau (coself := srel) (self := rel) p itr_src itr_tgt H SELF
  | srel_def_tau_r p itr_src itr_tgt H SELF IH =>
      apply FIX
      exact srel_def.srel_def_tau_r (coself := srel) (self := rel) p itr_src itr_tgt H
        IH
  | srel_def_choose_diff p X ktr_src ktr_tgt choose H SELF =>
      apply FIX
      exact srel_def.srel_def_choose_diff (coself := srel) (self := rel) p X
        ktr_src ktr_tgt H
        (fun x_src => ⟨choose x_src, SELF x_src⟩)
  | srel_def_choose_r p X itr_src ktr_tgt x H SELF IH =>
      apply FIX
      exact srel_def.srel_def_choose_r (coself := srel) (self := rel) p X
        itr_src ktr_tgt H ⟨x, IH⟩
  | srel_def_choose p X ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_choose (coself := srel) (self := rel) p X
        ktr_src ktr_tgt H SELF
  | srel_def_take p X ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_take (coself := srel) (self := rel) p X
        ktr_src ktr_tgt H SELF
  | srel_def_io p I O f i ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_io (coself := srel) (self := rel) p I O f i
        ktr_src ktr_tgt H SELF
  | srel_def_assume p P ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_assume (coself := srel) (self := rel) p P
        ktr_src ktr_tgt H SELF
  | srel_def_assumeres p res ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_assumeres (coself := srel) (self := rel) p res
        ktr_src ktr_tgt H SELF
  | srel_def_guarantee p P ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_guarantee (coself := srel) (self := rel) p P
        ktr_src ktr_tgt H SELF
  | srel_def_call p fn args ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_call (coself := srel) (self := rel) p fn args
        ktr_src ktr_tgt H SELF
  | srel_def_spawn p fn args ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_spawn (coself := srel) (self := rel) p fn args
        ktr_src ktr_tgt H SELF
  | srel_def_yield p n ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_yield (coself := srel) (self := rel) p n
        ktr_src ktr_tgt H SELF
  | srel_def_get_tid p ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_get_tid (coself := srel) (self := rel) p
        ktr_src ktr_tgt H SELF
  | srel_def_sput p k v ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_sput (coself := srel) (self := rel) p k v
        ktr_src ktr_tgt H SELF
  | srel_def_sget p k ktr_src ktr_tgt H SELF =>
      apply FIX
      exact srel_def.srel_def_sget (coself := srel) (self := rel) p k
        ktr_src ktr_tgt H SELF

omit hsub hinv hcris hsch in
@[rocq_alias srel_def_mon]
theorem srel_def_mon
    {r r' : srel_type.{u+1,u+2} «Σ»} {R : Type (u+2)}
    {s s' : Bool → itree (crisE.{u+1} «Σ») R →
      itree (crisE.{u+1} «Σ») R → Prop}
    {p : Bool} {itr_src itr_tgt : itree (crisE.{u+1} «Σ») R}
    (REL : srel_def r s p itr_src itr_tgt)
    (LEr : r <4= r') (LEs : s <3= s') :
    srel_def r' s' p itr_src itr_tgt := by
  cases REL with
  | srel_def_ret x H =>
      exact srel_def.srel_def_ret (coself := r') (self := s') p x H
  | srel_def_tau itr_src itr_tgt H SELF =>
      exact srel_def.srel_def_tau (coself := r') (self := s') p itr_src itr_tgt H
        (LEr _ _ _ _ SELF)
  | srel_def_tau_r itr_src itr_tgt H SELF =>
      exact srel_def.srel_def_tau_r (coself := r') (self := s') p itr_src itr_tgt H
        (LEs _ _ _ SELF)
  | srel_def_choose_diff X ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_choose_diff (coself := r') (self := s') p X ktr_src
        ktr_tgt H
        (fun x_src => by
          rcases SELF x_src with ⟨x_tgt, h⟩
          exact ⟨x_tgt, LEr _ _ _ _ h⟩)
  | srel_def_choose_r X itr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_choose_r (coself := r') (self := s') p X itr_src
        ktr_tgt H
        (by
          rcases SELF with ⟨x, h⟩
          exact ⟨x, LEs _ _ _ h⟩)
  | srel_def_choose X ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_choose (coself := r') (self := s') p X ktr_src
        ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_take X ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_take (coself := r') (self := s') p X ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_io I O f i ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_io (coself := r') (self := s') p I O f i ktr_src
        ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_assume P ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_assume (coself := r') (self := s') p P ktr_src
        ktr_tgt H
        (LEr _ _ _ _ SELF)
  | srel_def_assumeres res ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_assumeres (coself := r') (self := s') p res ktr_src
        ktr_tgt H
        (LEr _ _ _ _ SELF)
  | srel_def_guarantee P ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_guarantee (coself := r') (self := s') p P ktr_src
        ktr_tgt H
        (LEr _ _ _ _ SELF)
  | srel_def_call fn args ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_call (coself := r') (self := s') p fn args ktr_src
        ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_spawn fn args ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_spawn (coself := r') (self := s') p fn args ktr_src
        ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_yield n ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_yield (coself := r') (self := s') p n ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_get_tid ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_get_tid (coself := r') (self := s') p ktr_src
        ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_sput k v ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_sput (coself := r') (self := s') p k v ktr_src
        ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_sget k ktr_src ktr_tgt H SELF =>
      exact srel_def.srel_def_sget (coself := r') (self := s') p k ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))

omit hsub hinv hcris hsch in
@[rocq_alias _srel_mon, paco]
theorem _srel_mon : monotone4 (@_srel «Σ») := by
  intro R p itr_src itr_tgt r r' PR LEr
  induction PR generalizing r' with
  | srel_def_ret p x H =>
      exact _srel.srel_def_ret (srel := r') (R := R) p x H
  | srel_def_tau p itr_src itr_tgt H SELF =>
      exact _srel.srel_def_tau (srel := r') (R := R) p itr_src itr_tgt H
        (LEr _ _ _ _ SELF)
  | srel_def_tau_r p itr_src itr_tgt H SELF IH =>
      exact _srel.srel_def_tau_r (srel := r') (R := R) p itr_src itr_tgt H
        (IH r' LEr)
  | srel_def_choose_diff p X ktr_src ktr_tgt choose H SELF =>
      exact _srel.srel_def_choose_diff (srel := r') (R := R) p X ktr_src
        ktr_tgt choose H
        (fun x_src => LEr _ _ _ _ (SELF x_src))
  | srel_def_choose_r p X itr_src ktr_tgt x H SELF IH =>
      exact _srel.srel_def_choose_r (srel := r') (R := R) p X itr_src ktr_tgt x H
        (IH r' LEr)
  | srel_def_choose p X ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_choose (srel := r') (R := R) p X ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_take p X ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_take (srel := r') (R := R) p X ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_io p I O f i ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_io (srel := r') (R := R) p I O f i ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_assume p P ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_assume (srel := r') (R := R) p P ktr_src ktr_tgt H
        (LEr _ _ _ _ SELF)
  | srel_def_assumeres p res ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_assumeres (srel := r') (R := R) p res ktr_src ktr_tgt H
        (LEr _ _ _ _ SELF)
  | srel_def_guarantee p P ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_guarantee (srel := r') (R := R) p P ktr_src ktr_tgt H
        (LEr _ _ _ _ SELF)
  | srel_def_call p fn args ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_call (srel := r') (R := R) p fn args ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_spawn p fn args ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_spawn (srel := r') (R := R) p fn args ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_yield p n ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_yield (srel := r') (R := R) p n ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_get_tid p ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_get_tid (srel := r') (R := R) p ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_sput p k v ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_sput (srel := r') (R := R) p k v ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))
  | srel_def_sget p k ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_sget (srel := r') (R := R) p k ktr_src ktr_tgt H
        (fun x => LEr _ _ _ _ (SELF x))

omit hsub hinv hcris hsch in
@[rocq_alias _srel_mon_auto, paco]
theorem _srel_mon_auto
    (r r' : srel_type.{u+1,u+2} «Σ») (R : Type (u+2))
    (p : Bool) (i_src i_tgt : itree (crisE.{u+1} «Σ») R)
    (REL : _srel r R p i_src i_tgt)
    (LEr : r <4= r') :
    _srel r' R p i_src i_tgt :=
  _srel_mon R p i_src i_tgt r r' REL LEr

omit hsub hinv hcris hsch in
@[rocq_alias _srel_flag_mon]
theorem _srel_flag_mon
    (r : srel_type.{u+1,u+2} «Σ») (R : Type (u+2))
    (p p' : Bool) (i_src i_tgt : itree (crisE.{u+1} «Σ») R)
    (SIM : _srel r R p i_src i_tgt)
    (LES : p = true → p' = true) :
    _srel r R p' i_src i_tgt := by
  cases SIM with
  | srel_def_ret _ x H =>
      exact _srel.srel_def_ret (srel := r) (R := R) p' x H
  | srel_def_tau _ itr_src itr_tgt H SELF =>
      exact _srel.srel_def_tau (srel := r) (R := R) p' itr_src itr_tgt H SELF
  | srel_def_tau_r _ itr_src itr_tgt H SELF =>
      exact _srel.srel_def_tau_r (srel := r) (R := R) p' i_src itr_tgt H SELF
  | srel_def_choose_diff _ X ktr_src ktr_tgt choose H SELF =>
      exact _srel.srel_def_choose_diff (srel := r) (R := R) p' X ktr_src ktr_tgt choose H SELF
  | srel_def_choose_r _ X itr_src ktr_tgt x H SELF =>
      exact _srel.srel_def_choose_r (srel := r) (R := R) p' X i_src ktr_tgt x H SELF
  | srel_def_choose _ X ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_choose (srel := r) (R := R) p' X ktr_src ktr_tgt H SELF
  | srel_def_take _ X ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_take (srel := r) (R := R) p' X ktr_src ktr_tgt H SELF
  | srel_def_io _ I O f i ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_io (srel := r) (R := R) p' I O f i ktr_src ktr_tgt H SELF
  | srel_def_assume _ P ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_assume (srel := r) (R := R) p' P ktr_src ktr_tgt H SELF
  | srel_def_assumeres _ res ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_assumeres (srel := r) (R := R) p' res ktr_src ktr_tgt H SELF
  | srel_def_guarantee _ P ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_guarantee (srel := r) (R := R) p' P ktr_src ktr_tgt H SELF
  | srel_def_call _ fn args ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_call (srel := r) (R := R) p' fn args ktr_src ktr_tgt H SELF
  | srel_def_spawn _ fn args ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_spawn (srel := r) (R := R) p' fn args ktr_src ktr_tgt H SELF
  | srel_def_yield _ n ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_yield (srel := r) (R := R) p' n ktr_src ktr_tgt H SELF
  | srel_def_get_tid _ ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_get_tid (srel := r) (R := R) p' ktr_src ktr_tgt H SELF
  | srel_def_sput _ k v ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_sput (srel := r) (R := R) p' k v ktr_src ktr_tgt H SELF
  | srel_def_sget _ k ktr_src ktr_tgt H SELF =>
      exact _srel.srel_def_sget (srel := r) (R := R) p' k ktr_src ktr_tgt H SELF

/-! ### `srel` up-to closures -/

omit hsub hinv hcris hsch in
@[rocq_alias srel_flagC]
inductive srel_flagC (r : srel_type.{u+1,u+2} «Σ») :
    srel_type.{u+1,u+2} «Σ» where
  | srel_flagC_intro {R : Type (u+2)} {p1 : Bool}
      {i_src i_tgt : itree (crisE.{u+1} «Σ») R}
      (p0 : Bool)
      (SIM : r R p0 i_src i_tgt)
      (FLAG : p0 = true → p1 = true) :
      srel_flagC r R p1 i_src i_tgt

omit hsub hinv hcris hsch in
@[rocq_alias srel_flagC_mon]
theorem srel_flagC_mon {r1 r2 : srel_type.{u+1,u+2} «Σ»}
    (LE : r1 <4= r2) :
    (@srel_flagC «Σ») r1 <4= (@srel_flagC «Σ») r2 := by
  intro R p i_src i_tgt PR
  cases PR with
  | srel_flagC_intro p0 SIM FLAG =>
      exact srel_flagC.srel_flagC_intro p0 (LE _ _ _ _ SIM) FLAG

omit hsub hinv hcris hsch in
private theorem srel_flagC_wrespectful :
    wrespectful4 (@_srel «Σ») (@srel_flagC «Σ») := by
  constructor
  · intro R p i_src i_tgt r1 r2 PR LE
    exact srel_flagC_mon (LE := LE) R p i_src i_tgt PR
  · intro l r LER LGF R p i_src i_tgt PR
    cases PR with
    | srel_flagC_intro p0 SIM FLAG =>
        have Hstep : _srel r R p0 i_src i_tgt := LGF _ _ _ _ SIM
        have Hflag : _srel r R p i_src i_tgt :=
          _srel_flag_mon r R p0 p i_src i_tgt Hstep FLAG
        exact _srel_mon_auto r (rclo4 (@srel_flagC «Σ») r)
          R p i_src i_tgt Hflag (fun R p i_src i_tgt h => rclo4.base h)

omit hsub hinv hcris hsch in
@[rocq_alias srel_flagC_spec]
theorem srel_flagC_spec :
    (@srel_flagC «Σ») <5=
      gupaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) := by
  exact wrespect4_uclo (@_srel «Σ») (@srel_flagC «Σ»)
    _srel_mon srel_flagC_wrespectful

omit hsub hinv hcris hsch in
@[rocq_alias srel_eqC]
inductive srel_eqC (r : srel_type.{u+1,u+2} «Σ») :
    srel_type.{u+1,u+2} «Σ» where
  | srel_eqC_intro {R : Type (u+2)} (p : Bool)
      (itr : itree (crisE.{u+1} «Σ») R) :
      srel_eqC r R p itr itr

omit hsub hinv hcris hsch in
@[rocq_alias srel_eqC_mon]
theorem srel_eqC_mon {r1 r2 : srel_type.{u+1,u+2} «Σ»}
    (LEr : r1 <4= r2) :
    (@srel_eqC «Σ») r1 <4= (@srel_eqC «Σ») r2 := by
  intro R p i_src i_tgt PR
  cases PR with
  | srel_eqC_intro p itr =>
      exact srel_eqC.srel_eqC_intro p i_src

omit hsub hinv hcris hsch in
@[rocq_alias srel_eqC_compatible]
theorem srel_eqC_compatible :
    compatible4 (@_srel «Σ») (@srel_eqC «Σ») := by
  constructor
  · intro R p i_src i_tgt r1 r2 PR LE
    exact srel_eqC_mon (LEr := LE) R p i_src i_tgt PR
  · intro r R p i_src i_tgt PR
    cases PR with
    | srel_eqC_intro p itr =>
        cases hobs : observe i_src with
        | RetF x =>
            have htr : i_src = Ret x := by rw [itree_eta i_src, hobs]; rfl
            rw [htr]
            exact _srel.srel_def_ret (srel := (@srel_eqC «Σ») r) (R := R) p x True.intro
        | TauF t =>
            have htr : i_src = Tau t := by rw [itree_eta i_src, hobs]; rfl
            rw [htr]
            exact _srel.srel_def_tau (srel := (@srel_eqC «Σ») r) (R := R) p
              t t True.intro (srel_eqC.srel_eqC_intro false t)
        | VisF ev k =>
            have htr : i_src = Vis ev k := by rw [itree_eta i_src, hobs]; rfl
            rw [htr]
            cases ev with
            | inl1 ag =>
                cases ag with
                | Assume P =>
                    simpa [itreeS.trigger, bind_trigger, subevent_ag_cris_eq] using
                      (_srel.srel_def_assume (srel := (@srel_eqC «Σ») r) (R := R)
                        p P k k True.intro
                        (srel_eqC.srel_eqC_intro false (k PUnit.unit)))
                | AssumeRes res =>
                    simpa [itreeS.trigger, bind_trigger, subevent_ag_cris_eq] using
                      (_srel.srel_def_assumeres (srel := (@srel_eqC «Σ») r) (R := R)
                        p res k k True.intro
                        (srel_eqC.srel_eqC_intro false (k PUnit.unit)))
                | Guarantee P =>
                    simpa [itreeS.trigger, bind_trigger, subevent_ag_cris_eq] using
                      (_srel.srel_def_guarantee (srel := (@srel_eqC «Σ») r) (R := R)
                        p P k k True.intro
                        (srel_eqC.srel_eqC_intro false (k PUnit.unit)))
            | inr1 ev' =>
                cases ev' with
                | inl1 call =>
                    cases call with
                    | Call fn args =>
                        simpa [itreeS.trigger, bind_trigger, subevent_call_cris_eq] using
                          (_srel.srel_def_call (srel := (@srel_eqC «Σ») r) (R := R)
                            p fn args k k True.intro
                            (fun x => srel_eqC.srel_eqC_intro false (k x)))
                    | Spawn fn args =>
                        simpa [itreeS.trigger, bind_trigger, subevent_call_cris_eq] using
                          (_srel.srel_def_spawn (srel := (@srel_eqC «Σ») r) (R := R)
                            p fn args k k True.intro
                            (fun x => srel_eqC.srel_eqC_intro false (k x)))
                    | Yield n =>
                        simpa [itreeS.trigger, bind_trigger, subevent_call_cris_eq] using
                          (_srel.srel_def_yield (srel := (@srel_eqC «Σ») r) (R := R)
                            p n k k True.intro
                            (fun x => srel_eqC.srel_eqC_intro false (k x)))
                    | GetTid =>
                        simpa [itreeS.trigger, bind_trigger, subevent_call_cris_eq] using
                          (_srel.srel_def_get_tid (srel := (@srel_eqC «Σ») r) (R := R)
                            p k k True.intro
                            (fun x => srel_eqC.srel_eqC_intro false (k x)))
                | inr1 ev'' =>
                    cases ev'' with
                    | inl1 pg =>
                        cases pg with
                        | SPut key val =>
                            simpa [itreeS.trigger, bind_trigger, subevent_pg_cris_eq] using
                              (_srel.srel_def_sput (srel := (@srel_eqC «Σ») r) (R := R)
                                p key val k k True.intro
                                (fun x => srel_eqC.srel_eqC_intro false (k x)))
                        | SGet key =>
                            simpa [itreeS.trigger, bind_trigger, subevent_pg_cris_eq] using
                              (_srel.srel_def_sget (srel := (@srel_eqC «Σ») r) (R := R)
                                p key k k True.intro
                                (fun x => srel_eqC.srel_eqC_intro false (k x)))
                    | inr1 core =>
                        cases core with
                        | Choose X =>
                            simpa [itreeS.trigger, bind_trigger] using!
                              (_srel.srel_def_choose (srel := (@srel_eqC «Σ») r) (R := R)
                                p _ k k True.intro
                                (fun x => srel_eqC.srel_eqC_intro false (k x)))
                        | Take X =>
                            simpa [itreeS.trigger, bind_trigger] using!
                              (_srel.srel_def_take (srel := (@srel_eqC «Σ») r) (R := R)
                                p _ k k True.intro
                                (fun x => srel_eqC.srel_eqC_intro false (k x)))
                        | IO fn args =>
                            simpa [itreeS.trigger, bind_trigger] using!
                              (_srel.srel_def_io (srel := (@srel_eqC «Σ») r) (R := R)
                                p _ _ fn args k k True.intro
                                (fun x => srel_eqC.srel_eqC_intro false (k x)))

omit hsub hinv hcris hsch in
@[rocq_alias srel_eqC_spec]
theorem srel_eqC_spec :
    (@srel_eqC «Σ») <5=
      gupaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) := by
  intro r R p i_src i_tgt PR
  exact gpaco4_clo (@_srel «Σ») (cpn4 (@_srel «Σ»)) r r
    R p i_src i_tgt
    (cpn4.intro (@srel_eqC «Σ») srel_eqC_compatible PR)

omit hsub hinv hcris hsch in
@[rocq_alias srel_bindC]
inductive srel_bindC (r : srel_type.{u+1,u+2} «Σ») :
    srel_type.{u+1,u+2} «Σ» where
  | srel_bindC_intro {Q R : Type (u+2)} (p : Bool)
      (i_src i_tgt : itree (crisE.{u+1} «Σ») Q)
      (k_src k_tgt : Q → itree (crisE.{u+1} «Σ») R)
      (SIM : r Q p i_src i_tgt)
      (SIMK : ∀ vret, r R false (k_src vret) (k_tgt vret)) :
      srel_bindC r R p (x <- i_src ;; k_src x) (x <- i_tgt ;; k_tgt x)

omit hsub hinv hcris hsch in
@[rocq_alias srel_bindC_mon]
theorem srel_bindC_mon {r1 r2 : srel_type.{u+1,u+2} «Σ»}
    (LEr : r1 <4= r2) :
    (@srel_bindC «Σ») r1 <4= (@srel_bindC «Σ») r2 := by
  intro R p i_src i_tgt PR
  cases PR with
  | srel_bindC_intro p i0_src i0_tgt k_src k_tgt SIM SIMK =>
      exact srel_bindC.srel_bindC_intro p i0_src i0_tgt k_src k_tgt
        (LEr _ _ _ _ SIM) (fun v => LEr _ _ _ _ (SIMK v))

omit hsub hinv hcris hsch in
private theorem srel_bindC_clo_base
    {r : srel_type.{u+1,u+2} «Σ»} {Q R : Type (u+2)} {p : Bool}
    {i_src i_tgt : itree (crisE.{u+1} «Σ») Q}
    {k_src k_tgt : Q → itree (crisE.{u+1} «Σ») R}
    (SIM : r Q p i_src i_tgt)
    (SIMK : ∀ vret, r R false (k_src vret) (k_tgt vret)) :
    rclo4 (@srel_bindC «Σ») r R p
      (x <- i_src ;; k_src x) (x <- i_tgt ;; k_tgt x) :=
  rclo4_clo_base (@srel_bindC «Σ») r R p
    (x <- i_src ;; k_src x) (x <- i_tgt ;; k_tgt x)
    (srel_bindC.srel_bindC_intro p i_src i_tgt k_src k_tgt SIM SIMK)

omit hsub hinv hcris hsch in
@[rocq_alias srel_bindC_wrespectful]
theorem srel_bindC_wrespectful :
    wrespectful4 (@_srel «Σ») (@srel_bindC «Σ») := by
  constructor
  · intro R p i_src i_tgt r1 r2 PR LE
    exact srel_bindC_mon (LEr := LE) R p i_src i_tgt PR
  · intro l r LER LGF R p i_src i_tgt PR
    cases PR with
    | srel_bindC_intro p i0_src i0_tgt k_src k_tgt SIM SIMK =>
        have HSIM : _srel r _ p i0_src i0_tgt := LGF _ _ _ _ SIM
        have SIMK_r : ∀ vret, r R false (k_src vret) (k_tgt vret) :=
          fun vret => LER _ _ _ _ (SIMK vret)
        clear SIM
        revert R k_src k_tgt SIMK SIMK_r
        induction HSIM with
        | srel_def_ret p0 x H =>
            intro R k_src k_tgt SIMK SIMK_r
            rw [bind_ret_l, bind_ret_l]
            have HK : _srel r R false (k_src x) (k_tgt x) :=
              LGF _ _ _ _ (SIMK x)
            have HKflag : _srel r R p0 (k_src x) (k_tgt x) :=
              _srel_flag_mon r R false p0 (k_src x) (k_tgt x) HK
                (by intro hfalse; cases hfalse)
            exact _srel_mon_auto r (rclo4 (@srel_bindC «Σ») r)
              R p0 (k_src x) (k_tgt x) HKflag
              (fun R p i_src i_tgt h => rclo4.base h)
        | srel_def_tau p0 itr_src itr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            rw [bind_tau, bind_tau]
            exact _srel.srel_def_tau (srel := rclo4 (@srel_bindC «Σ») r)
              (R := R) p0 (x <- itr_src ;; k_src x)
              (x <- itr_tgt ;; k_tgt x) H
              (srel_bindC_clo_base (r := r) (p := false) SELF SIMK_r)
        | srel_def_tau_r p0 itr_src itr_tgt H SELF IH =>
            intro R k_src k_tgt SIMK SIMK_r
            rw [bind_tau]
            exact _srel.srel_def_tau_r (srel := rclo4 (@srel_bindC «Σ») r)
              (R := R) p0 (x <- itr_src ;; k_src x)
              (x <- itr_tgt ;; k_tgt x) H
              (IH R k_src k_tgt SIMK SIMK_r)
        | srel_def_choose_diff p0 X ktr_src ktr_tgt choose H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_choose_diff
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 X
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) choose H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))
        | srel_def_choose_r p0 X itr_src ktr_tgt x H SELF IH =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_choose_r
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 X
                (x <- itr_src ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) x H
                (IH R k_src k_tgt SIMK SIMK_r))
        | srel_def_choose p0 X ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_choose
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 X
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))
        | srel_def_take p0 X ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_take
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 X
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))
        | srel_def_io p0 I O f i ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_io
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 I O f i
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))
        | srel_def_assume p0 P ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_assume
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 P
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (srel_bindC_clo_base (r := r) (p := false) SELF SIMK_r))
        | srel_def_assumeres p0 res ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_assumeres
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 res
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (srel_bindC_clo_base (r := r) (p := false) SELF SIMK_r))
        | srel_def_guarantee p0 P ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_guarantee
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 P
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (srel_bindC_clo_base (r := r) (p := false) SELF SIMK_r))
        | srel_def_call p0 fn args ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_call
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 fn args
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))
        | srel_def_spawn p0 fn args ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_spawn
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 fn args
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))
        | srel_def_yield p0 n ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_yield
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 n
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))
        | srel_def_get_tid p0 ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_get_tid
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))
        | srel_def_sput p0 k v ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_sput
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 k v
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))
        | srel_def_sget p0 k ktr_src ktr_tgt H SELF =>
            intro R k_src k_tgt SIMK SIMK_r
            simpa [bind_bind] using
              (_srel.srel_def_sget
                (srel := rclo4 (@srel_bindC «Σ») r) (R := R) p0 k
                (fun x => x <- (ktr_src x) ;; k_src x)
                (fun x => x <- (ktr_tgt x) ;; k_tgt x) H
                (fun x => srel_bindC_clo_base (r := r) (p := false)
                  (SELF x) SIMK_r))

omit hsub hinv hcris hsch in
@[rocq_alias srel_bindC_spec]
theorem srel_bindC_spec :
    (@srel_bindC «Σ») <5=
      gupaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) := by
  exact wrespect4_uclo (@_srel «Σ») (@srel_bindC «Σ»)
    _srel_mon srel_bindC_wrespectful

omit hsub hinv hcris hsch in
@[rocq_alias srel_upaco_bot]
theorem srel_upaco_bot {R : Type (u+2)} (p : Bool)
    (i_src i_tgt : itree (crisE.{u+1} «Σ») R)
    (SIM : upaco4 (@_srel «Σ») Bot4 R p i_src i_tgt) :
    (@srel «Σ») R p i_src i_tgt := by
  cases SIM with
  | inl h => exact h
  | inr h => exact False.elim h

omit hsub hinv hcris hsch in
@[rocq_alias srel_cont]
theorem srel_cont {X R : Type (u+2)}
    (k_src k_rew k_org : X → itree (crisE.{u+1} «Σ») R)
    (EQ : k_rew = k_src)
    (SIM : ∀ x, upaco4 (@_srel «Σ») Bot4 R false
      (k_rew x) (k_org x)) (x : X) :
    (@srel «Σ») R false (k_src x) (k_org x) := by
  subst k_src
  exact srel_upaco_bot false (k_rew x) (k_org x) (SIM x)

omit hsub hinv hcris hsch in
@[rocq_alias srel_cont_at]
theorem srel_cont_at {X R : Type (u+2)}
    (k_src k_rew k_org : X → itree (crisE.{u+1} «Σ») R) (x : X)
    (EQ : k_rew = k_src)
    (SIM : upaco4 (@_srel «Σ») Bot4 R false
      (k_rew x) (k_org x)) :
    (@srel «Σ») R false (k_src x) (k_org x) := by
  subst k_src
  exact srel_upaco_bot false (k_rew x) (k_org x) SIM

omit hsub hinv hcris hsch in
@[rocq_alias srel_cont_left]
theorem srel_cont_left {X R : Type (u+2)}
    (k_src k_rew : X → itree (crisE.{u+1} «Σ») R)
    (x : X) (itr_org : itree (crisE.{u+1} «Σ») R)
    (EQ : k_rew = k_src)
    (SIM : upaco4 (@_srel «Σ») Bot4 R false (k_rew x) itr_org) :
    (@srel «Σ») R false (k_src x) itr_org := by
  subst k_src
  exact srel_upaco_bot false (k_rew x) itr_org SIM

omit hsub hinv hcris hsch in
@[rocq_alias srel_bind_cont]
theorem srel_bind_cont {X R : Type (u+2)}
    (itr : itree (crisE.{u+1} «Σ») X)
    (k_src k_rew k_org : X → itree (crisE.{u+1} «Σ») R)
    (EQ : k_rew = k_src)
    (SIM : ∀ x, upaco4 (@_srel «Σ») Bot4 R false
      (k_rew x) (k_org x)) :
    (@srel «Σ») R false
      (x <- itr ;; k_src x) (x <- itr ;; k_org x) := by
  ginit
  guclo srel_bindC_spec
  refine srel_bindC.srel_bindC_intro false itr itr k_src k_org ?_ ?_
  · guclo srel_eqC_spec
    exact srel_eqC.srel_eqC_intro false itr
  · intro x
    gfinal
    right
    exact srel_cont k_src k_rew k_org EQ SIM x

omit hsub hinv hcris hsch in
@[rocq_alias srel_source_ind]
theorem srel_source_ind {R : Type (u+2)}
    (itr_src : itree (crisE.{u+1} «Σ») R)
    (P : Bool → itree (crisE.{u+1} «Σ») R → Prop)
    (STEP : ∀ p itr_rew itr_org,
      @srel_def «Σ» (upaco4 (@_srel «Σ») Bot4) R
        (fun p itr_rew itr_org => itr_rew = itr_src → P p itr_org)
        p itr_rew itr_org →
      itr_rew = itr_src → P p itr_org)
    (itr_org : itree (crisE.{u+1} «Σ») R)
    (SIM : (@srel «Σ») R false itr_src itr_org) :
    P false itr_org := by
  punfold SIM
  have FOLD := _srel_tarski («Σ» := «Σ»)
    (srel := upaco4 (@_srel «Σ») Bot4) (R := R)
    (rel := fun p itr_rew itr_org => itr_rew = itr_src → P p itr_org)
    STEP false itr_src itr_org SIM
  exact FOLD rfl

/-! ### `msim` closure generated by `srel` -/

omit hsub hinv hcris hsch in
@[rocq_alias msim_srelD]
def msim_srelD {Rs Rt : Type (u+2)}
    (q : msim_type.{u+1,u+2,u+2} «Σ» Rs Rt) :
    msim_type.{u+1,u+2,u+2} «Σ» Rs Rt :=
  fun ps pt itr_rew itr_tgt fmr =>
    ∀ itr_org, (@srel «Σ») Rs false itr_rew itr_org →
      q ps pt itr_org itr_tgt fmr

omit hsub hinv hcris hsch in
@[rocq_alias msim_srelC]
inductive msim_srelC
    (r : msim_rel.{u+1,u+2,u+2} «Σ») :
    msim_rel.{u+1,u+2,u+2} «Σ» where
  | msim_srelC_intro
      {Rs Rt : Type (u+2)}
      (RR : retr_type.{u+1,u+2,u+2} «Σ» Rs Rt)
      (ps pt : Bool)
      (itr_rew itr_org : itree (crisE.{u+1} «Σ») Rs)
      (itr_tgt : itree (crisE.{u+1} «Σ») Rt)
      (fmr : GRAUR «Σ»)
      (SREL : (@srel «Σ») Rs false itr_rew itr_org)
      (SIM : r Rs Rt RR ps pt itr_rew itr_tgt fmr) :
      msim_srelC r Rs Rt RR ps pt itr_org itr_tgt fmr

omit hsub hinv hcris hsch in
@[rocq_alias msim_roll]
theorem msim_roll
    (contextual : contextuality)
    (fl_src fl_tgt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (q : msim_rel.{u+1,u+2,u+2} «Σ»)
    {Rs Rt : Type (u+2)}
    (RR : retr_type.{u+1,u+2,u+2} «Σ» Rs Rt)
    (ps pt : Bool)
    (itr_src : itree (crisE.{u+1} «Σ») Rs)
    (itr_tgt : itree (crisE.{u+1} «Σ») Rt)
    (fmr : GRAUR «Σ»)
    (STEP : _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) q RR
      (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) q RR)
      ps pt itr_src itr_tgt fmr) :
    _msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) q RR ps pt itr_src itr_tgt fmr := by
  apply _msim_intro_hsupd (ctx := contextual) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) q RR
  intro NODFS NODFT
  exact hsupd_incl _ _ STEP

omit hsub hinv hcris hsch in
@[rocq_alias msim_srelC_mon, paco]
theorem msim_srelC_mon
    (r1 r2 : msim_rel.{u+1,u+2,u+2} «Σ»)
    (LEr : r1 <8= r2) :
    (@msim_srelC «Σ») r1 <8= (@msim_srelC «Σ») r2 := by
  intro Rs Rt RR ps pt itr_src itr_tgt fmr PR
  cases PR
  apply msim_srelC.msim_srelC_intro
  · assumption
  · apply LEr <;> assumption

omit hsub hinv hcris hsch in
private theorem itree_ret_inj {R : Type (u+2)} {x y : R}
    (EQ : Ret (E := crisE.{u+1} «Σ») x = Ret (E := crisE.{u+1} «Σ») y) :
    x = y := by
  have HOBS := congrArg observe EQ
  simp [Ret] at HOBS
  exact HOBS

omit hsub hinv hcris hsch in
private theorem itree_tau_inj {R : Type (u+2)}
    {itr_src itr_tgt : itree (crisE.{u+1} «Σ») R}
    (EQ : Tau itr_src = Tau itr_tgt) :
    itr_src = itr_tgt := by
  have HOBS := congrArg observe EQ
  simp [Tau] at HOBS
  exact HOBS

omit hsub hinv hcris hsch in
private theorem itree_tau_ne_ret {R : Type (u+2)}
    {itr : itree (crisE.{u+1} «Σ») R} {x : R}
    (EQ : Tau itr = Ret (E := crisE.{u+1} «Σ») x) :
    False := by
  have HOBS := congrArg observe EQ
  simp [Tau, Ret] at HOBS

omit hsub hinv hcris hsch in
private theorem itree_ret_ne_tau {R : Type (u+2)}
    {x : R} {itr : itree (crisE.{u+1} «Σ») R}
    (EQ : Ret (E := crisE.{u+1} «Σ») x = Tau itr) :
    False :=
  itree_tau_ne_ret EQ.symm

omit hsub hinv hcris hsch in
private theorem itree_bind_trigger_ne_ret
    {E : iEvent.{u+1}} [E -< crisE.{u+1} «Σ»]
    {X : Type (u+2)} {R : Type (u+2)} (ev : E X)
    (ktr : X → itree (crisE.{u+1} «Σ») R) {x : R}
    (EQ : (y <- trigger (E := E) (F := crisE.{u+1} «Σ») X ev ;; ktr y) =
      Ret (E := crisE.{u+1} «Σ») x) :
    False := by
  rw [bind_trigger_vis] at EQ
  have HOBS := congrArg observe EQ
  simp [itreeS.vis, Ret, Vis] at HOBS

omit hsub hinv hcris hsch in
private theorem itree_bind_trigger_ne_tau
    {E : iEvent.{u+1}} [E -< crisE.{u+1} «Σ»]
    {X : Type (u+2)} {R : Type (u+2)} (ev : E X)
    (ktr : X → itree (crisE.{u+1} «Σ») R)
    {itr : itree (crisE.{u+1} «Σ») R}
    (EQ : (y <- trigger (E := E) (F := crisE.{u+1} «Σ») X ev ;; ktr y) =
      Tau itr) :
    False := by
  rw [bind_trigger_vis] at EQ
  have HOBS := congrArg observe EQ
  simp [itreeS.vis, Tau, Vis] at HOBS

private inductive srel_head_tag where
  | ret | tau
  | assume | assumeRes | guarantee
  | call | spawn | yield | getTid
  | sput | sget
  | choose | take | io
  deriving DecidableEq

omit hsub hinv hcris hsch in
private def cris_event_tag {X : Type (u+2)}
    (ev : crisE.{u+1} «Σ» X) : srel_head_tag :=
  match ev with
  | sum1.inl1 ag =>
      match ag with
      | agE.Assume _ => .assume
      | agE.AssumeRes _ => .assumeRes
      | agE.Guarantee _ => .guarantee
  | sum1.inr1 ev' =>
      match ev' with
      | sum1.inl1 call =>
          match call with
          | callE.Call _ _ => .call
          | callE.Spawn _ _ => .spawn
          | callE.Yield _ => .yield
          | callE.GetTid => .getTid
      | sum1.inr1 ev'' =>
          match ev'' with
          | sum1.inl1 pg =>
              match pg with
              | pgE.SPut _ _ => .sput
              | pgE.SGet _ => .sget
          | sum1.inr1 core =>
              match core with
              | coreE.Choose _ => .choose
              | coreE.Take _ => .take
              | coreE.IO _ _ => .io

omit hsub hinv hcris hsch in
private def itree_head_tag {R : Type (u+2)}
    (itr : itree (crisE.{u+1} «Σ») R) : srel_head_tag :=
  match observe itr with
  | itreeF.RetF _ => .ret
  | itreeF.TauF _ => .tau
  | itreeF.VisF ev _ => cris_event_tag («Σ» := «Σ») ev

omit hsub hinv hcris hsch in
@[simp]
private theorem itree_head_tag_bind_trigger
    {E : iEvent.{u+1}} [E -< crisE.{u+1} «Σ»]
    {X : Type (u+2)} {R : Type (u+2)} (ev : E X)
    (ktr : X → itree (crisE.{u+1} «Σ») R) :
    itree_head_tag («Σ» := «Σ»)
      (y <- trigger (E := E) (F := crisE.{u+1} «Σ») X ev ;; ktr y) =
      cris_event_tag («Σ» := «Σ»)
        (subevent (E := E) (F := crisE.{u+1} «Σ») X ev) := by
  rw [bind_trigger_vis]
  rfl

omit hsub hinv hcris hsch in
private theorem itree_bind_trigger_tag_eq
    {E₁ E₂ : iEvent.{u+1}}
    [E₁ -< crisE.{u+1} «Σ»] [E₂ -< crisE.{u+1} «Σ»]
    {X₁ X₂ : Type (u+2)} {R : Type (u+2)}
    (ev₁ : E₁ X₁) (ktr₁ : X₁ → itree (crisE.{u+1} «Σ») R)
    (ev₂ : E₂ X₂) (ktr₂ : X₂ → itree (crisE.{u+1} «Σ») R)
    (EQ : (y <- trigger (E := E₁) (F := crisE.{u+1} «Σ») X₁ ev₁ ;;
        ktr₁ y) =
      (y <- trigger (E := E₂) (F := crisE.{u+1} «Σ») X₂ ev₂ ;;
        ktr₂ y)) :
    cris_event_tag («Σ» := «Σ»)
        (subevent (E := E₁) (F := crisE.{u+1} «Σ») X₁ ev₁) =
      cris_event_tag («Σ» := «Σ»)
        (subevent (E := E₂) (F := crisE.{u+1} «Σ») X₂ ev₂) := by
  simpa only [itree_head_tag_bind_trigger] using
    congrArg (itree_head_tag («Σ» := «Σ»)) EQ

omit hsub hinv hcris hsch in
private theorem srel_tau_upaco {R : Type (u+2)}
    {itr_src itr_tgt : itree (crisE.{u+1} «Σ») R}
    (SIM : upaco4 (@_srel «Σ») Bot4 R false itr_src itr_tgt) :
    upaco4 (@_srel «Σ») Bot4 R false (Tau itr_src) (Tau itr_tgt) := by
  left
  apply paco4_fold (@_srel «Σ») Bot4
  exact _srel.srel_def_tau
    (srel := upaco4 (@_srel «Σ») Bot4) (R := R)
    false itr_src itr_tgt True.intro SIM

omit hsub hinv hcris hsch in
@[rocq_alias msim_srelC_step]
theorem msim_srelC_step
    (contextual : contextuality)
    (fl_src fl_tgt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (r : msim_rel.{u+1,u+2,u+2} «Σ»)
    {Rs Rt : Type (u+2)}
    (RR : retr_type.{u+1,u+2,u+2} «Σ» Rs Rt) :
    _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) r RR
      (msim_srelD
        (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) ((@msim_srelC «Σ») r) RR)) <5=
    msim_srelD
      (_msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) ((@msim_srelC «Σ») r) RR
        (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) ((@msim_srelC «Σ») r) RR)) := by
  intro ps pt itr_rew itr_tgt fmr STEP itr_org SREL
  cases STEP with
  | msim_ret MSIM_RET ps pt fmr v_src v_tgt «RET» =>
      apply srel_source_ind («Σ» := «Σ»)
        (Ret (E := crisE.{u+1} «Σ») v_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org (Ret v_tgt) fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret x _ =>
            cases itree_ret_inj EQ
            exact _msim'.msim_ret MSIM_RET (p || ps) pt fmr v_src v_tgt «RET»
        | srel_def_tau itr_src itr_tgt _ SELF =>
            exact False.elim (itree_tau_ne_ret EQ)
        | srel_def_tau_r _ itr_tgt SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt
              (Ret v_tgt) (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt (Ret v_tgt) fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt (Ret v_tgt) (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) (Ret v_tgt) fmr
                (SELF EQ))
        | srel_def_choose_diff X ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_choose X ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_take X ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_io I O fn varg ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_assume P ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_assumeres res ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_guarantee P ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_call fn varg ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_spawn fn varg ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_yield tid ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_get_tid ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_sput k v ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
        | srel_def_sget k ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ)
      · exact SREL
  | msim_call MSIM_CALL ps pt fmr fn varg k_src k_tgt FR INV K =>
      apply srel_source_ind («Σ» := «Σ») (msim_call_src fn varg k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org (msim_call_tgt fn varg k_tgt) fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret x _ =>
            unfold msim_call_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt _ SELF =>
            unfold msim_call_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt
              (msim_call_tgt fn varg k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt itr_tgt (msim_call_tgt fn varg k_tgt) fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt (msim_call_tgt fn varg k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt (ktr_tgt x) (msim_call_tgt fn varg k_tgt) fmr
                (SELF EQ))
        | srel_def_call fn0 varg0 ktr_src ktr_tgt SRELCALL SELF =>
            unfold msim_call_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_call_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            rcases HEV with ⟨rfl, rfl⟩
            exact _msim'.msim_call MSIM_CALL (p || ps) pt fmr fn0 varg0
              ktr_tgt k_tgt FR INV
              (fun vret fmr0 VALID INV0 =>
                K vret fmr0 VALID INV0 (ktr_tgt vret)
                  (srel_cont k_src ktr_src ktr_tgt HKsrc (SELF) vret))
        | _ =>
            exfalso
            unfold msim_call_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_io MSIM_IO ps pt fmr I O fn varg k_src k_tgt K =>
      apply srel_source_ind («Σ» := «Σ»)
        (msim_io_src (I := I) (O := O) fn varg k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org
            (msim_io_tgt (I := I) (O := O) fn varg k_tgt) fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret x _ =>
            unfold msim_io_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt _ SELF =>
            unfold msim_io_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt
              (msim_io_tgt (I := I) (O := O) fn varg k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt itr_tgt
                (msim_io_tgt (I := I) (O := O) fn varg k_tgt) fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt (msim_io_tgt (I := I) (O := O) fn varg k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt (ktr_tgt x)
                (msim_io_tgt (I := I) (O := O) fn varg k_tgt) fmr
                (SELF EQ))
        | srel_def_io I0 O0 fn0 varg0 ktr_src ktr_tgt SRELIO SELF =>
            unfold msim_io_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_core_cris_eq] at HOBS
            rcases HOBS with ⟨HTY, HEV, HKsrc⟩
            cases HTY
            rcases HEV with ⟨rfl, rfl⟩
            have HKsrc' : (fun vret => k_src vret) = ktr_src := by
              funext vret
              exact (congrFun (eq_of_heq HKsrc) vret).symm
            cases HKsrc'
            exact _msim'.msim_io MSIM_IO (p || ps) pt fmr _ _ _ _
              ktr_tgt k_tgt
              (fun vret => K vret (ktr_tgt vret)
                (srel_upaco_bot false (k_src vret) (ktr_tgt vret)
                  (SELF vret)))
        | _ =>
            exfalso
            unfold msim_io_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_inline_src MSIM_INLINE_SRC ps pt fmr fn f varg k_src itr_tgt FUN K =>
      apply srel_source_ind («Σ» := «Σ») (msim_call_src fn varg k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret x _ =>
            unfold msim_call_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_call_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_call fn0 varg0 ktr_src ktr_tgt SRELCALL SELF =>
            unfold msim_call_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_call_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            rcases HEV with ⟨rfl, rfl⟩
            have HKtau :
                (fun ret => Tau (ktr_src ret)) =
                  (fun ret => Tau (k_src ret)) := by
              have HKsrc' : (fun vret => k_src vret) = ktr_src := by
                funext vret
                exact (congrFun HKsrc vret).symm
              cases HKsrc'
              rfl
            exact _msim'.msim_inline_src MSIM_INLINE_SRC (p || ps) pt fmr
              fn0 f varg0 ktr_tgt itr_tgt FUN
              (K (ret <- f varg0 ;; Tau (ktr_tgt ret))
                (srel_bind_cont (f varg0)
                  (fun ret => Tau (k_src ret))
                  (fun ret => Tau (ktr_src ret))
                  (fun ret => Tau (ktr_tgt ret)) HKtau
                  (fun ret => srel_tau_upaco (SELF ret))))
        | _ =>
            exfalso
            unfold msim_call_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_choose_src MSIM_CHOOSE_SRC ps pt fmr X x k_src itr_tgt K =>
      apply srel_source_ind («Σ» := «Σ») (msim_choose_src (X := X) k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_choose_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_choose_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_diff Y ktr_src ktr_tgt SRELCHOOSEDIFF SELF =>
            unfold msim_choose_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_core_cris_eq] at HOBS
            rcases HOBS with ⟨HTY, _HEV, HK⟩
            cases HTY
            have HK' : (fun x => k_src x) = ktr_src := by
              funext x
              exact (congrFun (eq_of_heq HK) x).symm
            cases HK'
            rcases SELF x with ⟨x_tgt, HS⟩
            exact _msim'.msim_choose_src MSIM_CHOOSE_SRC (p || ps) pt fmr
              X x_tgt ktr_tgt itr_tgt
              (K (ktr_tgt x_tgt)
                (srel_upaco_bot false (k_src x) (ktr_tgt x_tgt) HS))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨y, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ y
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt y) itr_tgt fmr
                (SELF EQ))
        | srel_def_choose Y ktr_src ktr_tgt SRELCHOOSE SELF =>
            unfold msim_choose_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_core_cris_eq] at HOBS
            rcases HOBS with ⟨HTY, _HEV, HK⟩
            cases HTY
            have HK' : (fun x => k_src x) = ktr_src := by
              funext x
              exact (congrFun (eq_of_heq HK) x).symm
            cases HK'
            exact _msim'.msim_choose_src MSIM_CHOOSE_SRC (p || ps) pt fmr
              X x ktr_tgt itr_tgt
              (K (ktr_tgt x)
                (srel_upaco_bot false (k_src x) (ktr_tgt x) (SELF x)))
        | _ =>
            exfalso
            unfold msim_choose_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_take_src MSIM_TAKE_SRC ps pt fmr X k_src itr_tgt K =>
      apply srel_source_ind («Σ» := «Σ») (msim_take_src (X := X) k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_take_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_take_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_take Y ktr_src ktr_tgt SRELTAKE SELF =>
            unfold msim_take_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_core_cris_eq] at HOBS
            rcases HOBS with ⟨HTY, _HEV, HK⟩
            cases HTY
            have HK' : (fun x => k_src x) = ktr_src := by
              funext x
              exact (congrFun (eq_of_heq HK) x).symm
            cases HK'
            exact _msim'.msim_take_src MSIM_TAKE_SRC (p || ps) pt fmr
              X ktr_tgt itr_tgt
              (fun x => K x (ktr_tgt x)
                (srel_upaco_bot false (k_src x) (ktr_tgt x) (SELF x)))
        | _ =>
            exfalso
            unfold msim_take_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_sput_src MSIM_SPUT_SRC ps pt fmr FMR k_src itr_tgt k v v' CUR K =>
      apply srel_source_ind («Σ» := «Σ») (msim_sput_src k v' k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_sput_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_sput_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_sput k0 v0 ktr_src ktr_tgt SRELSPUT SELF =>
            unfold msim_sput_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_pg_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            rcases HEV with ⟨rfl, rfl⟩
            have HKsrc' : (fun u : EventUnit.{u+1} => k_src u) = ktr_src := by
              funext u
              exact (congrFun HKsrc u).symm
            cases HKsrc'
            exact _msim'.msim_sput_src MSIM_SPUT_SRC (p || ps) pt fmr FMR
              ktr_tgt itr_tgt k0 v v0 CUR
              (fun fmr0 VALID NEW =>
                K fmr0 VALID NEW (ktr_tgt PUnit.unit)
                  (srel_upaco_bot false (k_src PUnit.unit) (ktr_tgt PUnit.unit)
                    (SELF PUnit.unit)))
        | _ =>
            exfalso
            unfold msim_sput_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps pt fmr FMR k_src itr_tgt k v' CUR K =>
      apply srel_source_ind («Σ» := «Σ») (msim_sput_src k v' k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_sput_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_sput_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_sput k0 v0 ktr_src ktr_tgt SRELSPUT SELF =>
            unfold msim_sput_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_pg_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            rcases HEV with ⟨rfl, rfl⟩
            have HKsrc' : (fun u : EventUnit.{u+1} => k_src u) = ktr_src := by
              funext u
              exact (congrFun HKsrc u).symm
            cases HKsrc'
            exact _msim'.msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT
              (p || ps) pt fmr FMR
              ktr_tgt itr_tgt k0 v0 CUR
              (fun fmr0 VALID NEW =>
                K fmr0 VALID NEW (ktr_tgt PUnit.unit)
                  (srel_upaco_bot false (k_src PUnit.unit) (ktr_tgt PUnit.unit)
                    (SELF PUnit.unit)))
        | _ =>
            exfalso
            unfold msim_sput_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_sget_src MSIM_SGET_SRC ps pt fmr FMR k_src itr_tgt k v CUR K =>
      apply srel_source_ind («Σ» := «Σ») (msim_sget_src k k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_sget_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_sget_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_sget k0 ktr_src ktr_tgt SRELSGET SELF =>
            unfold msim_sget_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_pg_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            cases HEV
            have HKsrc' : (fun v => k_src v) = ktr_src := by
              funext v
              exact (congrFun HKsrc v).symm
            cases HKsrc'
            exact _msim'.msim_sget_src MSIM_SGET_SRC (p || ps) pt fmr FMR
              ktr_tgt itr_tgt k v CUR
              (fun fmr0 VALID NEW =>
                K fmr0 VALID NEW (ktr_tgt v)
                  (srel_upaco_bot false (k_src v) (ktr_tgt v) (SELF v)))
        | _ =>
            exfalso
            unfold msim_sget_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps pt fmr FMR k_src itr_tgt k CUR K =>
      apply srel_source_ind («Σ» := «Σ») (msim_sget_src k k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_sget_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_sget_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_sget k0 ktr_src ktr_tgt SRELSGET SELF =>
            unfold msim_sget_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_pg_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            cases HEV
            have HKsrc' : (fun v => k_src v) = ktr_src := by
              funext v
              exact (congrFun HKsrc v).symm
            cases HKsrc'
            let vunit : Any.t.{u+1} :=
              Any.upcast (T := ULift.{u+1,0} Unit) (ULift.up ())
            exact _msim'.msim_sget_src_uninit MSIM_SGET_SRC_UNINIT
              (p || ps) pt fmr FMR ktr_tgt itr_tgt k CUR
              (fun fmr0 VALID NEW =>
                K fmr0 VALID NEW (ktr_tgt vunit)
                  (srel_upaco_bot false (k_src vunit) (ktr_tgt vunit)
                    (SELF vunit)))
        | _ =>
            exfalso
            unfold msim_sget_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_assume_src MSIM_ASSUME_SRC ps pt fmr iP k_src itr_tgt FMR CUR K =>
      apply srel_source_ind («Σ» := «Σ») (msim_assume_src iP k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_assume_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_assume_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_assume iP0 ktr_src ktr_tgt SRELASSUME SELF =>
            unfold msim_assume_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_ag_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            cases HEV
            have HKsrc' : (fun u : EventUnit.{u+1} => k_src u) = ktr_src := by
              funext u
              exact (congrFun HKsrc u).symm
            cases HKsrc'
            exact _msim'.msim_assume_src MSIM_ASSUME_SRC (p || ps) pt fmr iP
              ktr_tgt itr_tgt FMR CUR
              (fun fmr0 VALID NEW =>
                K fmr0 VALID NEW (ktr_tgt PUnit.unit)
                  (srel_upaco_bot false (k_src PUnit.unit)
                    (ktr_tgt PUnit.unit) SELF))
        | _ =>
            exfalso
            unfold msim_assume_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_assume_res_src MSIM_ASSUME_RES_SRC ps pt fmr res k_src itr_tgt FMR CUR K =>
      apply srel_source_ind («Σ» := «Σ») (msim_assume_res_src res k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_assume_res_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_assume_res_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_assumeres res0 ktr_src ktr_tgt SRELASSUMERES SELF =>
            unfold msim_assume_res_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_ag_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            cases HEV
            have HKsrc' : (fun u : EventUnit.{u+1} => k_src u) = ktr_src := by
              funext u
              exact (congrFun HKsrc u).symm
            cases HKsrc'
            exact _msim'.msim_assume_res_src MSIM_ASSUME_RES_SRC
              (p || ps) pt fmr res
              ktr_tgt itr_tgt FMR CUR
              (fun fmr0 VALID NEW =>
                K fmr0 VALID NEW (ktr_tgt PUnit.unit)
                  (srel_upaco_bot false (k_src PUnit.unit)
                    (ktr_tgt PUnit.unit) SELF))
        | _ =>
            exfalso
            unfold msim_assume_res_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_guarantee_src MSIM_GUARANTEE_SRC ps pt fmr iP k_src itr_tgt FMR CUR K =>
      apply srel_source_ind («Σ» := «Σ») (msim_guarantee_src iP k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_guarantee_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_guarantee_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_guarantee iP0 ktr_src ktr_tgt SRELGUARANTEE SELF =>
            unfold msim_guarantee_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_ag_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            cases HEV
            have HKsrc' : (fun u : EventUnit.{u+1} => k_src u) = ktr_src := by
              funext u
              exact (congrFun HKsrc u).symm
            cases HKsrc'
            exact _msim'.msim_guarantee_src MSIM_GUARANTEE_SRC
              (p || ps) pt fmr iP
              ktr_tgt itr_tgt FMR CUR
              (fun fmr0 VALID NEW =>
                K fmr0 VALID NEW (ktr_tgt PUnit.unit)
                  (srel_upaco_bot false (k_src PUnit.unit)
                    (ktr_tgt PUnit.unit) SELF))
        | _ =>
            exfalso
            unfold msim_guarantee_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_spawn MSIM_SPAWN ps pt fmr fn arg k_src k_tgt K =>
      apply srel_source_ind («Σ» := «Σ») (msim_spawn_src fn arg k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org (msim_spawn_tgt fn arg k_tgt) fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_spawn_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt _ SELF =>
            unfold msim_spawn_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt
              (msim_spawn_tgt fn arg k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt itr_tgt (msim_spawn_tgt fn arg k_tgt) fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt (msim_spawn_tgt fn arg k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt (ktr_tgt x) (msim_spawn_tgt fn arg k_tgt) fmr
                (SELF EQ))
        | srel_def_spawn fn0 arg0 ktr_src ktr_tgt SRELSPAWN SELF =>
            unfold msim_spawn_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_call_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            rcases HEV with ⟨rfl, rfl⟩
            have HKsrc' : (fun tid : EventNat.{u+1} => k_src tid) = ktr_src := by
              funext tid
              exact (congrFun HKsrc tid).symm
            cases HKsrc'
            exact _msim'.msim_spawn MSIM_SPAWN (p || ps) pt fmr fn0 arg0
              ktr_tgt k_tgt
              (fun tid =>
                K tid (ktr_tgt tid)
                  (srel_upaco_bot false (k_src tid) (ktr_tgt tid) (SELF tid)))
        | _ =>
            exfalso
            unfold msim_spawn_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_yield MSIM_YIELD ps pt fmr tid k_src k_tgt FR INV K =>
      apply srel_source_ind («Σ» := «Σ») (msim_yield_src tid k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org (msim_yield_tgt tid k_tgt) fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_yield_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt _ SELF =>
            unfold msim_yield_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt
              (msim_yield_tgt tid k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt itr_tgt (msim_yield_tgt tid k_tgt) fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt (msim_yield_tgt tid k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt (ktr_tgt x) (msim_yield_tgt tid k_tgt) fmr
                (SELF EQ))
        | srel_def_yield tid0 ktr_src ktr_tgt SRELYIELD SELF =>
            unfold msim_yield_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_call_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            cases HEV
            have HKsrc' : (fun u : EventUnit.{u+1} => k_src u) = ktr_src := by
              funext u
              exact (congrFun HKsrc u).symm
            cases HKsrc'
            exact _msim'.msim_yield MSIM_YIELD (p || ps) pt fmr tid
              ktr_tgt k_tgt FR INV
              (fun fmr0 VALID INV0 =>
                K fmr0 VALID INV0 (ktr_tgt PUnit.unit)
                  (srel_upaco_bot false (k_src PUnit.unit) (ktr_tgt PUnit.unit)
                    (SELF PUnit.unit)))
        | _ =>
            exfalso
            unfold msim_yield_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_gettid MSIM_GETTID ps pt fmr k_src k_tgt K =>
      apply srel_source_ind («Σ» := «Σ») (msim_gettid_src k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org (msim_gettid_tgt k_tgt) fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret y _ =>
            unfold msim_gettid_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt _ SELF =>
            unfold msim_gettid_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt
              (msim_gettid_tgt k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt itr_tgt (msim_gettid_tgt k_tgt) fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt (msim_gettid_tgt k_tgt)
              (msim_roll contextual fl_src fl_tgt Ist ((@msim_srelC «Σ») r)
                RR true pt (ktr_tgt x) (msim_gettid_tgt k_tgt) fmr
                (SELF EQ))
        | srel_def_get_tid ktr_src ktr_tgt SRELGETTID SELF =>
            unfold msim_gettid_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_call_cris_eq] at HOBS
            have HOBS' : (fun tid : EventNat.{u+1} => k_src tid) = ktr_src := by
              funext tid
              exact (congrFun HOBS tid).symm
            cases HOBS'
            exact _msim'.msim_gettid MSIM_GETTID (p || ps) pt fmr
              ktr_tgt k_tgt
              (fun tid =>
                K tid (ktr_tgt tid)
                  (srel_upaco_bot false (k_src tid) (ktr_tgt tid) (SELF tid)))
        | _ =>
            exfalso
            unfold msim_gettid_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_call_none MSIM_CALL_NONE ps pt fmr fn varg k_src itr_tgt CLOSED FUN =>
      apply srel_source_ind («Σ» := «Σ») (msim_call_src fn varg k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret x _ =>
            unfold msim_call_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_call_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_call fn0 varg0 ktr_src ktr_tgt SRELCALL SELF =>
            unfold msim_call_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_call_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            rcases HEV with ⟨rfl, rfl⟩
            exact _msim'.msim_call_none MSIM_CALL_NONE (p || ps) pt fmr
              fn0 varg0 ktr_tgt itr_tgt CLOSED FUN
        | _ =>
            exfalso
            unfold msim_call_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_spawn_none MSIM_SPAWN_NONE ps pt fmr fn varg k_src itr_tgt CLOSED FUN =>
      apply srel_source_ind («Σ» := «Σ») (msim_spawn_src fn varg k_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret x _ =>
            unfold msim_spawn_src at EQ
            exact False.elim (itree_bind_trigger_ne_ret _ _ EQ.symm)
        | srel_def_tau itr_src itr_tgt0 _ SELF =>
            unfold msim_spawn_src at EQ
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ.symm)
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_spawn fn0 varg0 ktr_src ktr_tgt SRELSPAWN SELF =>
            unfold msim_spawn_src at EQ
            repeat rw [bind_trigger_vis] at EQ
            have HOBS := congrArg observe EQ
            simp [itreeS.vis, Vis, subevent_call_cris_eq] at HOBS
            rcases HOBS with ⟨HEV, HKsrc⟩
            rcases HEV with ⟨rfl, rfl⟩
            exact _msim'.msim_spawn_none MSIM_SPAWN_NONE (p || ps) pt fmr
              fn0 varg0 ktr_tgt itr_tgt
              CLOSED FUN
        | _ =>
            exfalso
            unfold msim_spawn_src at EQ
            have HTAG := itree_bind_trigger_tag_eq («Σ» := «Σ») _ _ _ _ EQ
            simp [cris_event_tag, subevent_ag_cris_eq, subevent_call_cris_eq,
              subevent_pg_cris_eq, subevent_core_cris_eq] at HTAG
      · exact SREL
  | msim_inline_tgt MSIM_INLINE_TGT ps pt fmr fn f varg itr_rew k_tgt FUN K =>
      exact _msim'.msim_inline_tgt MSIM_INLINE_TGT ps pt fmr fn f varg
        itr_org k_tgt FUN (K itr_org SREL)
  | msim_tau_tgt MSIM_TAU_TGT ps pt fmr itr_rew itr_tgt K =>
      exact _msim'.msim_tau_tgt MSIM_TAU_TGT ps pt fmr itr_org itr_tgt
        (K itr_org SREL)
  | msim_choose_tgt MSIM_CHOOSE_TGT ps pt fmr X itr_rew k_tgt K =>
      exact _msim'.msim_choose_tgt MSIM_CHOOSE_TGT ps pt fmr X itr_org k_tgt
        (fun x => K x itr_org SREL)
  | msim_take_tgt MSIM_TAKE_TGT ps pt fmr X x itr_rew k_tgt K =>
      exact _msim'.msim_take_tgt MSIM_TAKE_TGT ps pt fmr X x itr_org k_tgt
        (K itr_org SREL)
  | msim_sput_tgt MSIM_SPUT_TGT ps pt fmr FMR itr_rew k_tgt k v v' CUR K =>
      exact _msim'.msim_sput_tgt MSIM_SPUT_TGT ps pt fmr FMR itr_org k_tgt
        k v v' CUR (fun fmr0 VALID NEW => K fmr0 VALID NEW itr_org SREL)
  | msim_sget_tgt MSIM_SGET_TGT ps pt fmr FMR itr_rew k_tgt k v CUR K =>
      exact _msim'.msim_sget_tgt MSIM_SGET_TGT ps pt fmr FMR itr_org k_tgt
        k v CUR (fun fmr0 VALID NEW => K fmr0 VALID NEW itr_org SREL)
  | msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps pt fmr FMR itr_rew k_tgt k v' CUR K =>
      exact _msim'.msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps pt fmr FMR
        itr_org k_tgt k v' CUR
        (fun fmr0 VALID NEW => K fmr0 VALID NEW itr_org SREL)
  | msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps pt fmr FMR itr_rew k_tgt k CUR K =>
      exact _msim'.msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps pt fmr FMR
        itr_org k_tgt k CUR
        (fun fmr0 VALID NEW => K fmr0 VALID NEW itr_org SREL)
  | msim_assume_tgt MSIM_ASSUME_TGT ps pt fmr iP itr_rew k_tgt FMR CUR K =>
      exact _msim'.msim_assume_tgt MSIM_ASSUME_TGT ps pt fmr iP itr_org
        k_tgt FMR CUR
        (fun fmr0 VALID NEW => K fmr0 VALID NEW itr_org SREL)
  | msim_assume_res_tgt MSIM_ASSUME_RES_TGT ps pt fmr res itr_rew k_tgt FMR CUR K =>
      exact _msim'.msim_assume_res_tgt MSIM_ASSUME_RES_TGT ps pt fmr res
        itr_org k_tgt FMR CUR
        (fun fmr0 VALID NEW => K fmr0 VALID NEW itr_org SREL)
  | msim_guarantee_tgt MSIM_GUARANTEE_TGT ps pt fmr iP itr_rew k_tgt FMR CUR K =>
      exact _msim'.msim_guarantee_tgt MSIM_GUARANTEE_TGT ps pt fmr iP itr_org
        k_tgt FMR CUR
        (fun fmr0 VALID NEW => K fmr0 VALID NEW itr_org SREL)
  | msim_tau_src MSIM_TAU_SRC ps pt fmr itr_src itr_tgt K =>
      apply srel_source_ind («Σ» := «Σ») (Tau itr_src)
        (fun p itr_org =>
          _msim' (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) ((@msim_srelC «Σ») r) RR
            (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR)
            (p || ps) pt itr_org itr_tgt fmr)
      · intro p itr_rew0 itr_org0 REL EQ
        cases REL with
        | srel_def_ret x _ =>
            exact False.elim (itree_ret_ne_tau EQ)
        | srel_def_tau itr_src0 itr_tgt0 SRELTAU SELF =>
            cases itree_tau_inj EQ
            exact _msim'.msim_tau_src MSIM_TAU_SRC (p || ps) pt fmr
              itr_tgt0 itr_tgt
              (K itr_tgt0 (srel_upaco_bot false itr_src itr_tgt0 SELF))
        | srel_def_tau_r _ itr_tgt0 SRELTAUR SELF =>
            exact _msim'.msim_tau_src SRELTAUR (p || ps) pt fmr itr_tgt0
              itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt itr_tgt0 itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_r _ _ ktr_tgt SRELCHOOSER SELF =>
            rcases SELF with ⟨x, SELF⟩
            exact _msim'.msim_choose_src SRELCHOOSER (p || ps) pt fmr _ x
              ktr_tgt itr_tgt (msim_roll contextual fl_src fl_tgt Ist
                ((@msim_srelC «Σ») r) RR true pt (ktr_tgt x) itr_tgt fmr
                (SELF EQ))
        | srel_def_choose_diff X ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_choose X ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_take X ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_io I O fn varg ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_assume P ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_assumeres res ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_guarantee P ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_call fn varg ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_spawn fn varg ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_yield tid ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_get_tid ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_sput k v ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
        | srel_def_sget k ktr_src ktr_tgt _ SELF =>
            exact False.elim (itree_bind_trigger_ne_tau _ _ EQ)
      · exact SREL
  | msim_progress MSIM_PROGRESS itr_rew itr_tgt fmr SIM =>
      exact _msim'.msim_progress MSIM_PROGRESS itr_org itr_tgt fmr
        (msim_srelC.msim_srelC_intro RR false false itr_rew itr_org
          itr_tgt fmr SREL SIM)

omit hsub hinv hcris hsch in
@[rocq_alias msim_srelC_compatible]
theorem msim_srelC_compatible
    (contextual : contextuality)
    (fl_src fl_tgt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ») :
    compatible8
      ((_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist)) :
        msim_rel.{u+1,u+2,u+2} «Σ» → msim_rel.{u+1,u+2,u+2} «Σ»)
      ((@msim_srelC «Σ») :
        msim_rel.{u+1,u+2,u+2} «Σ» → msim_rel.{u+1,u+2,u+2} «Σ») := by
  constructor
  · intro Rs Rt RR ps pt itr_src itr_tgt fmr r1 r2 PR LE
    exact msim_srelC_mon r1 r2 LE Rs Rt RR ps pt itr_src itr_tgt fmr PR
  · intro r Rs Rt RR ps pt itr_org itr_tgt fmr PR
    cases PR
    case msim_srelC_intro =>
      rename_i itr_rew SREL SIM
      let P : msim_type.{u+1,u+2,u+2} «Σ» Rs Rt :=
        fun ps pt itr_rew itr_tgt fmr =>
          ∀ itr_org, (@srel «Σ») Rs false itr_rew itr_org →
            _msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) ((@msim_srelC «Σ») r) RR
              ps pt itr_org itr_tgt fmr
      have HP : P ps pt itr_rew itr_tgt fmr := by
        refine _msim_tarski (ctx := contextual) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist) r RR P ?_
          ps pt itr_rew itr_tgt fmr SIM
        intro ps0 pt0 itr_rew0 itr_tgt0 fmr0 IN itr_org0 SREL0
        apply _msim_intro_hsupd (ctx := contextual) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist) ((@msim_srelC «Σ») r) RR
        intro NODFS NODFT
        exact hsupd_mon _ _ _ (IN NODFS NODFT) (by
          intro fmr1 STEP
          exact msim_srelC_step contextual fl_src fl_tgt Ist r RR
            ps0 pt0 itr_rew0 itr_tgt0 fmr1 STEP itr_org0 SREL0)
      exact HP itr_org SREL

omit hsub hinv hcris hsch in
@[rocq_alias msim_srelC_spec]
theorem msim_srelC_spec
    (contextual : contextuality)
    (fl_src fl_tgt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ») :
    ((@msim_srelC «Σ») :
        msim_rel.{u+1,u+2,u+2} «Σ» → msim_rel.{u+1,u+2,u+2} «Σ») <9=
      gupaco8
        ((_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist)) :
          msim_rel.{u+1,u+2,u+2} «Σ» → msim_rel.{u+1,u+2,u+2} «Σ»)
        (cpn8 ((_msim (ctx := contextual) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist)) :
          msim_rel.{u+1,u+2,u+2} «Σ» → msim_rel.{u+1,u+2,u+2} «Σ»)) := by
  intro r Rs Rt RR ps pt itr_src itr_tgt fmr PR
  let gf :=
    (_msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) :
      msim_rel.{u+1,u+2,u+2} «Σ» → msim_rel.{u+1,u+2,u+2} «Σ»)
  let clo :=
    ((@msim_srelC «Σ») :
      msim_rel.{u+1,u+2,u+2} «Σ» → msim_rel.{u+1,u+2,u+2} «Σ»)
  have gf_mon : Monotone8 gf :=
    _msim_mon (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist)
  have COMP : compatible8 gf clo :=
    msim_srelC_compatible (contextual := contextual) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist)
  have le_cpn : LeTrans8 clo (cpn8 gf) :=
    compatible'8_companion gf clo gf_mon (compat8_compatible' gf clo COMP)
  have hclo : clo (cpn8 gf r) Rs Rt RR ps pt itr_src itr_tgt fmr :=
    COMP.compat8_mon Rs Rt RR ps pt itr_src itr_tgt fmr r (cpn8 gf r) PR
      (cpn8_base gf gf_mon r)
  have hcpn : cpn8 gf r Rs Rt RR ps pt itr_src itr_tgt fmr :=
    cpn8_clo gf clo gf_mon r le_cpn Rs Rt RR ps pt itr_src itr_tgt fmr hclo
  exact gpaco8_clo gf (cpn8 gf) r r Rs Rt RR ps pt itr_src itr_tgt fmr hcpn

/-! ### Small SREL step helpers used by the scheduler-yield coinduction -/

omit hsub hinv hcris hsch in
private theorem srel_gupaco_tau_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ»)
    (itr_src itr_tgt : itree (crisE.{u+1} «Σ») R)
    (SELF : gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg R false
      itr_src itr_tgt) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (Tau itr_src) (Tau itr_tgt) := by
  gstep

omit hsub hinv hcris hsch in
private theorem srel_gupaco_choose_diff_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (X : Type (u+2)) (choose : X → X)
    (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
    (SELF : ∀ x_src, gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg
      R false (ktr_src x_src) (ktr_tgt (choose x_src))) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Choose X)) ;; ktr_src x)
      (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Choose X)) ;; ktr_tgt x) := by
  gstep

omit hsub hinv hcris hsch in
private theorem srel_gupaco_choose_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (X : Type (u+2))
    (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
    (SELF : ∀ x, gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg
      R false (ktr_src x) (ktr_tgt x)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Choose X)) ;; ktr_src x)
      (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Choose X)) ;; ktr_tgt x) := by
  gstep

omit hsub hinv hcris hsch in
private theorem srel_gupaco_call_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ»)
    (fn : String) (args : Any.t.{u+1})
    (ktr_src ktr_tgt : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R)
    (SELF : ∀ x, gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg
      R false (ktr_src x) (ktr_tgt x)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
          Any.t.{u+1} (callE.Call fn args)) ;; ktr_src x)
      (x <- (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
          Any.t.{u+1} (callE.Call fn args)) ;; ktr_tgt x) := by
  gstep

omit hsub hinv hcris hsch in
private theorem srel_gupaco_assume_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ»)
    (P : iProp «Σ»)
    (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
    (SELF : gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg
      R false (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
          EventUnit.{u+1} (agE.Assume P)) ;; ktr_src x)
      (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
          EventUnit.{u+1} (agE.Assume P)) ;; ktr_tgt x) := by
  gstep

omit hsub hinv hcris hsch in
private theorem srel_gupaco_guarantee_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ»)
    (P : iProp «Σ»)
    (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
    (SELF : gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg
      R false (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
          EventUnit.{u+1} (agE.Guarantee P)) ;; ktr_src x)
      (x <- (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
          EventUnit.{u+1} (agE.Guarantee P)) ;; ktr_tgt x) := by
  gstep

omit hsub hinv hcris hsch in
private theorem srel_gupaco_take_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (X : Type (u+2))
    (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
    (SELF : ∀ x, gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg
      R false (ktr_src x) (ktr_tgt x)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Take X)) ;; ktr_src x)
      (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Take X)) ;; ktr_tgt x) := by
  gstep

omit hsub hinv hcris hsch in
private theorem srel_gupaco_eq {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ»)
    (itr : itree (crisE.{u+1} «Σ») R) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p itr itr := by
  guclo srel_eqC_spec
  exact srel_eqC.srel_eqC_intro p itr

omit hsub hinv hcris hsch in
private def srel_yy_y_choose (x : SchOptBool.{u+1}) : SchOptBool.{u+1} :=
  ULift.up
    (match x.down with
    | none => some false
    | some b => some b)

private theorem srel_gupaco_sandbox_choose_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (msk : emask.{u+1} «Σ»)
    (X : Type (u+2)) (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
    (SELF : ∀ x, gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg
      R false (ktr_src x) (ktr_tgt x)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk
          (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Choose X))) ;; ktr_src x)
      (x <- (SB.sandbox msk
          (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Choose X))) ;; ktr_tgt x) := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  have hpass :
      (msk X (subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
            X (coreE.Choose X)) ||
        SB.msk_default X (subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
            X (coreE.Choose X))) = true := by
    simp [subevent_core_cris_eq, SB.msk_default]
  rw [hpass]
  simp only [Bool.cond_true, Bool.cond_false]
  rw [itreeS.bind_vis, itreeS.bind_vis]
  change gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
    (itreeS.vis (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») (coreE.Choose X)
      (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x))
    (itreeS.vis (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») (coreE.Choose X)
      (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x))
  rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») (coreE.Choose X)
    (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x)]
  rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») (coreE.Choose X)
    (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x)]
  apply srel_gupaco_choose_step (p := p) (rb := rb) (rg := rg)
  intro x
  rw [SBRed.ret]
  rw [itreeS.bind_ret_l]
  rw [itreeS.bind_ret_l]
  exact SELF x

private theorem srel_gupaco_sandbox_take_false_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ»)
    (ktr_src ktr_tgt : EventProp.{u+1} False → itree (crisE.{u+1} «Σ») R) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
          (EventProp.{u+1} False) (coreE.Take (EventProp.{u+1} False))) ;; ktr_src x)
      (x <- (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
          (EventProp.{u+1} False) (coreE.Take (EventProp.{u+1} False))) ;; ktr_tgt x) := by
  apply srel_gupaco_take_step (p := p) (rb := rb) (rg := rg)
  intro bad
  exact False.elim bad.down.down

private theorem srel_gupaco_sandbox_call_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (msk : emask.{u+1} «Σ»)
    (fn : String) (args : Any.t.{u+1})
    (ktr_src ktr_tgt : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R)
    (SELF : ∀ x, gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg
      R false (ktr_src x) (ktr_tgt x)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk
          (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (callE.Call fn args))) ;; ktr_src x)
      (x <- (SB.sandbox msk
          (trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
            Any.t.{u+1} (callE.Call fn args))) ;; ktr_tgt x) := by
  let ev : crisE.{u+1} «Σ» Any.t.{u+1} :=
    subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call fn args)
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  cases hpass : (msk Any.t.{u+1} ev || SB.msk_default Any.t.{u+1} ev) with
  | false =>
      simp [ev, hpass]
      simp only [Bool.cond_true, Bool.cond_false]
      rw [vis_bind, vis_bind]
      rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
        (coreE.Take (EventProp.{u+1} False))
        (fun bad : EventProp.{u+1} False =>
          x <- (False.elim bad.down.down : itree (crisE.{u+1} «Σ») Any.t.{u+1}) ;; ktr_src x)]
      rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
        (coreE.Take (EventProp.{u+1} False))
        (fun bad : EventProp.{u+1} False =>
          x <- (False.elim bad.down.down : itree (crisE.{u+1} «Σ») Any.t.{u+1}) ;; ktr_tgt x)]
      apply srel_gupaco_take_step (p := p) (rb := rb) (rg := rg)
      intro bad
      exact False.elim bad.down.down
  | true =>
      simp [ev, hpass]
      simp only [Bool.cond_true, Bool.cond_false]
      rw [itreeS.bind_vis, itreeS.bind_vis]
      change gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
        (itreeS.vis (E := callE.{u+1}) (F := crisE.{u+1} «Σ») (callE.Call fn args)
          (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x))
        (itreeS.vis (E := callE.{u+1}) (F := crisE.{u+1} «Σ») (callE.Call fn args)
          (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x))
      rw [vis_trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ») (callE.Call fn args)
        (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x)]
      rw [vis_trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ») (callE.Call fn args)
        (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x)]
      apply srel_gupaco_call_step (p := p) (rb := rb) (rg := rg)
      intro x
      rw [SBRed.ret]
      rw [itreeS.bind_ret_l]
      rw [itreeS.bind_ret_l]
      exact SELF x

private theorem srel_gupaco_sandbox_take_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (msk : emask.{u+1} «Σ»)
    (X : Type (u+2)) (ktr_src ktr_tgt : X → itree (crisE.{u+1} «Σ») R)
    (SELF : ∀ x, gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg
      R false (ktr_src x) (ktr_tgt x)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk
          (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Take X))) ;; ktr_src x)
      (x <- (SB.sandbox msk
          (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Take X))) ;; ktr_tgt x) := by
  let ev : crisE.{u+1} «Σ» X :=
    subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Take X)
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  cases hpass : (msk X ev || SB.msk_default X ev) with
  | false =>
      simp [ev, hpass]
      simp only [Bool.cond_true, Bool.cond_false]
      rw [vis_bind, vis_bind]
      rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
        (coreE.Take (EventProp.{u+1} False))
        (fun bad : EventProp.{u+1} False =>
          x <- (False.elim bad.down.down : itree (crisE.{u+1} «Σ») X) ;; ktr_src x)]
      rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
        (coreE.Take (EventProp.{u+1} False))
        (fun bad : EventProp.{u+1} False =>
          x <- (False.elim bad.down.down : itree (crisE.{u+1} «Σ») X) ;; ktr_tgt x)]
      apply srel_gupaco_take_step (p := p) (rb := rb) (rg := rg)
      intro bad
      exact False.elim bad.down.down
  | true =>
      simp [ev, hpass]
      simp only [Bool.cond_true, Bool.cond_false]
      rw [itreeS.bind_vis, itreeS.bind_vis]
      change gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
        (itreeS.vis (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») (coreE.Take X)
          (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x))
        (itreeS.vis (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») (coreE.Take X)
          (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x))
      rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») (coreE.Take X)
        (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x)]
      rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») (coreE.Take X)
        (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x)]
      apply srel_gupaco_take_step (p := p) (rb := rb) (rg := rg)
      intro x
      rw [SBRed.ret]
      rw [itreeS.bind_ret_l]
      rw [itreeS.bind_ret_l]
      exact SELF x

private theorem srel_gupaco_sandbox_guarantee_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (msk : emask.{u+1} «Σ»)
    (P : iProp «Σ»)
    (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
    (SELF : gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg R false
      (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk
          (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Guarantee P))) ;; ktr_src x)
      (x <- (SB.sandbox msk
          (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Guarantee P))) ;; ktr_tgt x) := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  have hpass :
      (msk EventUnit.{u+1}
          (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Guarantee P)) ||
        SB.msk_default EventUnit.{u+1}
          (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Guarantee P))) = true := by
    simp [subevent_ag_cris_eq, SB.msk_default]
  rw [hpass]
  simp only [Bool.cond_true, Bool.cond_false]
  rw [itreeS.bind_vis, itreeS.bind_vis]
  change gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
    (itreeS.vis (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») (agE.Guarantee P)
      (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x))
    (itreeS.vis (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») (agE.Guarantee P)
      (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x))
  rw [vis_trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») (agE.Guarantee P)
    (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x)]
  rw [vis_trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») (agE.Guarantee P)
    (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x)]
  apply srel_gupaco_guarantee_step (p := p) (rb := rb) (rg := rg)
  rw [SBRed.ret]
  rw [itreeS.bind_ret_l]
  rw [itreeS.bind_ret_l]
  exact SELF

private theorem srel_gupaco_sandbox_assume_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (msk : emask.{u+1} «Σ»)
    (P : iProp «Σ»)
    (ktr_src ktr_tgt : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R)
    (SELF : gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg R false
      (ktr_src PUnit.unit) (ktr_tgt PUnit.unit)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk
          (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Assume P))) ;; ktr_src x)
      (x <- (SB.sandbox msk
          (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1} (agE.Assume P))) ;; ktr_tgt x) := by
  let ev : crisE.{u+1} «Σ» EventUnit.{u+1} :=
    subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
      EventUnit.{u+1} (agE.Assume P)
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  cases hpass : (msk EventUnit.{u+1} ev || SB.msk_default EventUnit.{u+1} ev) with
  | false =>
      simp [ev, hpass]
      simp only [Bool.cond_true, Bool.cond_false]
      rw [vis_bind, vis_bind]
      rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
        (coreE.Take (EventProp.{u+1} False))
        (fun bad : EventProp.{u+1} False =>
          x <- (False.elim bad.down.down : itree (crisE.{u+1} «Σ») EventUnit.{u+1}) ;; ktr_src x)]
      rw [vis_trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
        (coreE.Take (EventProp.{u+1} False))
        (fun bad : EventProp.{u+1} False =>
          x <- (False.elim bad.down.down : itree (crisE.{u+1} «Σ») EventUnit.{u+1}) ;; ktr_tgt x)]
      apply srel_gupaco_take_step (p := p) (rb := rb) (rg := rg)
      intro bad
      exact False.elim bad.down.down
  | true =>
      simp [ev, hpass]
      simp only [Bool.cond_true, Bool.cond_false]
      rw [itreeS.bind_vis, itreeS.bind_vis]
      change gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
        (itreeS.vis (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») (agE.Assume P)
          (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x))
        (itreeS.vis (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») (agE.Assume P)
          (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x))
      rw [vis_trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») (agE.Assume P)
        (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_src x)]
      rw [vis_trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») (agE.Assume P)
        (fun x => x <- (SB.sandbox msk (Ret x)) ;; ktr_tgt x)]
      apply srel_gupaco_assume_step (p := p) (rb := rb) (rg := rg)
      rw [SBRed.ret]
      rw [itreeS.bind_ret_l]
      rw [itreeS.bind_ret_l]
      exact SELF

private theorem srel_gupaco_sandbox_triggerGuarantee_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (msk : emask.{u+1} «Σ»)
    (P : iProp «Σ») (ktr_src ktr_tgt : Unit → itree (crisE.{u+1} «Σ») R)
    (SELF : gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg R false
      (ktr_src ()) (ktr_tgt ())) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk (SModTr.triggerGuarantee («Σ» := «Σ») P)) ;; ktr_src x)
      (x <- (SB.sandbox msk (SModTr.triggerGuarantee («Σ» := «Σ») P)) ;; ktr_tgt x) := by
  unfold SModTr.triggerGuarantee
  rw [SBRed.bind]
  repeat rw [itreeS.bind_bind]
  apply srel_gupaco_sandbox_guarantee_step (p := p) (rb := rb) (rg := rg)
  rw [SBRed.ret]
  rw [itreeS.bind_ret_l]
  rw [itreeS.bind_ret_l]
  exact SELF

private theorem srel_gupaco_sandbox_triggerAssume_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (msk : emask.{u+1} «Σ»)
    (P : iProp «Σ») (ktr_src ktr_tgt : Unit → itree (crisE.{u+1} «Σ») R)
    (SELF : gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg R false
      (ktr_src ()) (ktr_tgt ())) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk (SModTr.triggerAssume («Σ» := «Σ») P)) ;; ktr_src x)
      (x <- (SB.sandbox msk (SModTr.triggerAssume («Σ» := «Σ») P)) ;; ktr_tgt x) := by
  unfold SModTr.triggerAssume
  rw [SBRed.bind]
  repeat rw [itreeS.bind_bind]
  apply srel_gupaco_sandbox_assume_step (p := p) (rb := rb) (rg := rg)
  rw [SBRed.ret]
  rw [itreeS.bind_ret_l]
  rw [itreeS.bind_ret_l]
  exact SELF

private theorem srel_gupaco_sandbox_HoareCall_step {R : Type (u+2)} (p : Bool)
    (rb rg : srel_type.{u+1,u+2} «Σ») (msk : emask.{u+1} «Σ»)
    (fspo : Option (fspec_rel.{u+1} «Σ»)) (fn : String) (varg : Any.t.{u+1})
    (ktr_src ktr_tgt : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R)
    (SELF : ∀ vret, gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg R false
      (ktr_src vret) (ktr_tgt vret)) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk
          (SModTr.HoareCall («Σ» := «Σ») fspo none fn varg)) ;; ktr_src x)
      (x <- (SB.sandbox msk
          (SModTr.HoareCall («Σ» := «Σ») fspo none fn varg)) ;; ktr_tgt x) := by
  unfold SModTr.HoareCall
  cases fspo with
  | none =>
      unfold SModTr.triggerCall
      exact srel_gupaco_sandbox_call_step (p := p) (rb := rb) (rg := rg)
        (msk := msk) (fn := fn) (args := varg) (ktr_src := ktr_src)
        (ktr_tgt := ktr_tgt) SELF
  | some fsp =>
      simp [SModTr.omask_check]
      rw [SBRed.bind]
      repeat rw [itreeS.bind_bind]
      apply srel_gupaco_sandbox_choose_step (p := p) (rb := rb) (rg := rg)
      intro PQ
      rw [SBRed.bind]
      repeat rw [itreeS.bind_bind]
      unfold SModTr.chooseAny
      apply srel_gupaco_sandbox_choose_step (p := false) (rb := rg) (rg := rg)
      intro arg
      rw [SBRed.bind]
      repeat rw [itreeS.bind_bind]
      apply srel_gupaco_sandbox_triggerGuarantee_step (p := false) (rb := rg) (rg := rg)
      rw [SBRed.bind]
      repeat rw [itreeS.bind_bind]
      unfold SModTr.triggerCall
      apply srel_gupaco_sandbox_call_step (p := false) (rb := rg) (rg := rg)
      intro ret
      rw [SBRed.bind]
      repeat rw [itreeS.bind_bind]
      unfold SModTr.takeAny
      apply srel_gupaco_sandbox_take_step (p := false) (rb := rg) (rg := rg)
      intro vret
      rw [SBRed.bind]
      repeat rw [itreeS.bind_bind]
      apply srel_gupaco_sandbox_triggerAssume_step (p := false) (rb := rg) (rg := rg)
      rw [SBRed.ret]
      rw [itreeS.bind_ret_l]
      rw [itreeS.bind_ret_l]
      exact SELF vret

omit hsch in
private theorem sandbox_trans_choose_optbool
    (msk : emask.{u+1} «Σ») (sp : specmap.{u+1} «Σ») :
    SB.sandbox msk
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
          (Sch.choose_optbool (E := crisE.{u+1} «Σ»))) =
      Sch.choose_optbool (E := crisE.{u+1} «Σ») := by
  unfold Sch.choose_optbool
  rw [SRed.core]
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq, SBRed.ret, itreeS.bind_ret_l]

omit hsch in
private theorem srel_gupaco_sandbox_trans_option_Guarantee_step {R : Type (u+2)}
    (p : Bool) (rb rg : srel_type.{u+1,u+2} «Σ»)
    (N : Namespace) (msk : emask.{u+1} «Σ») (sp : specmap.{u+1} «Σ»)
    (ktr_src ktr_tgt : Unit → itree (crisE.{u+1} «Σ») R)
    (SELF : gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg R false
      (ktr_src ()) (ktr_tgt ())) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N)))) ;; ktr_src x)
      (x <- (SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N)))) ;; ktr_tgt x) := by
  simp only [option_Guarantee]
  rw [SRed.bind, SBRed.bind]
  repeat rw [itreeS.bind_bind]
  rw [SRed.ag]
  apply srel_gupaco_sandbox_guarantee_step (p := p) (rb := rb) (rg := rg)
  rw [SRed.ret, SBRed.ret]
  repeat rw [itreeS.bind_ret_l]
  exact SELF

omit hsch in
private theorem srel_gupaco_sandbox_trans_option_Assume_step {R : Type (u+2)}
    (p : Bool) (rb rg : srel_type.{u+1,u+2} «Σ»)
    (N : Namespace) (msk : emask.{u+1} «Σ») (sp : specmap.{u+1} «Σ»)
    (ktr_src ktr_tgt : Unit → itree (crisE.{u+1} «Σ») R)
    (SELF : gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rg rg R false
      (ktr_src ()) (ktr_tgt ())) :
    gpaco4 (@_srel «Σ») (cpn4 (@_srel «Σ»)) rb rg R p
      (x <- (SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N)))) ;; ktr_src x)
      (x <- (SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N)))) ;; ktr_tgt x) := by
  simp only [option_Assume]
  rw [SRed.bind, SBRed.bind]
  repeat rw [itreeS.bind_bind]
  rw [SRed.ag]
  apply srel_gupaco_sandbox_assume_step (p := p) (rb := rb) (rg := rg)
  rw [SRed.ret, SBRed.ret]
  repeat rw [itreeS.bind_ret_l]
  exact SELF

omit hsch in
@[rocq_alias srel_yy_y]
theorem srel_yy_y {R : Type (u+2)}
    (itr : Unit → itree (crisE.{u+1} «Σ») R)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ») :
    (@srel «Σ») R false
      (x <- (x <- (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield (E := crisE.{u+1} «Σ»)))) ;; (fun _ =>
            SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield (E := crisE.{u+1} «Σ»)))) x
        ) ;; itr x)
      (x <- (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»)))) ;; itr x) := by
  let y : itree (crisE.{u+1} «Σ») Unit :=
    SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
      (Sch.yield (E := crisE.{u+1} «Σ»)))
  change (@srel «Σ») R false ((y ;;; y) >>= itr) (y >>= itr)
  ginit
  gcofix CIH with rr
  case a.l =>
    exact fun (R : Type (u+2)) (p : Bool)
      (src tgt : itree (crisE.{u+1} «Σ») R) =>
        ∃ (itr : Unit → itree (crisE.{u+1} «Σ») R)
          (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»),
          p = false ∧
          src =
            x <- (x <- (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield (E := crisE.{u+1} «Σ»)))) ;; (fun _ =>
                  SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                    (Sch.yield (E := crisE.{u+1} «Σ»)))) x
              ) ;; itr x ∧
          tgt =
            x <- (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield (E := crisE.{u+1} «Σ»)))) ;; itr x
  case a.a =>
    refine ⟨itr, msk_s, sp_s, rfl, ?_, ?_⟩ <;> rfl
  case a.obg =>
    intro R p src tgt Hrel
    rcases Hrel with ⟨itr, msk_s, sp_s, rfl, rfl, rfl⟩
    rw (occs := .pos [1, 3]) [yield_unfold (E := crisE.{u+1} «Σ»)]
    rw [SRed.tau, SBRed.tau]
    repeat rw [itreeS.bind_tau]
    apply srel_gupaco_tau_step (p := false) (rb := Bot4) (rg := rr)
    rw [SRed.bind, SBRed.bind]
    rw [sandbox_trans_choose_optbool (Γ := Γ) (α := α) (β := β) msk_s sp_s]
    repeat rw [itreeS.bind_bind]
    refine srel_gupaco_choose_diff_step (p := false) (rb := rr) (rg := rr)
      (X := SchOptBool.{u+1}) (choose := srel_yy_y_choose) ?_ ?_ ?_
    · intro x_src
      cases x_src with
      | up ob =>
          cases ob with
          | none =>
              simp [srel_yy_y_choose]
              rw [SRed.ret, SBRed.ret, itreeS.bind_ret_l]
              exact srel_gupaco_eq (p := false) (rb := rr) (rg := rr) _
          | some b =>
              cases b
              · simp [srel_yy_y_choose]
                rw [← itreeS.bind_bind]
                gbase
                exact CIH _ _ _ _ ⟨itr, msk_s, sp_s, rfl, rfl, rfl⟩
              · simp [srel_yy_y_choose]
                unfold Sch.yieldCall
                rw [SRed.bind, SRed.call]
                rw [SBRed.bind, SBRed.tau]
                repeat rw [itreeS.bind_tau]
                apply srel_gupaco_tau_step (p := false) (rb := rr) (rg := rr)
                repeat rw [itreeS.bind_bind]
                apply srel_gupaco_sandbox_HoareCall_step (p := false) (rb := rr) (rg := rr)
                intro _
                rw [← itreeS.bind_bind]
                gbase
                exact CIH _ _ _ _ ⟨itr, msk_s, sp_s, rfl, rfl, rfl⟩

omit hsch in
@[rocq_alias srel_yy_y_namespace]
theorem srel_yy_y_namespace (N : Option Namespace) {R : Type (u+2)}
    (itr : Unit → itree (crisE.{u+1} «Σ») R)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ») :
    (@srel «Σ») R false
      (x <- (x <- (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ») (α := α)
              (β := β) N))) ;; (fun _ =>
            SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ») (α := α)
                (β := β) N))) x
        ) ;; itr x)
      (x <- (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ») (α := α)
            (β := β) N))) ;; itr x) := by
  cases N with
  | none =>
      simpa [yield_namespace_yield] using
        (srel_yy_y (Γ := Γ) (α := α) (β := β) itr msk_s sp_s)
  | some N =>
      let y : itree (crisE.{u+1} «Σ») Unit :=
        SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ») (α := α)
            (β := β) (some N)))
      change (@srel «Σ») R false ((y ;;; y) >>= itr) (y >>= itr)
      ginit
      gcofix CIH with rr
      case a.l =>
        exact fun (R : Type (u+2)) (p : Bool)
          (src tgt : itree (crisE.{u+1} «Σ») R) =>
          ∃ (itr : Unit → itree (crisE.{u+1} «Σ») R)
            (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»),
            p = false ∧
            src =
              x <- (x <- (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                    (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                      (α := α) (β := β) (some N)))) ;; (fun _ =>
                    SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                      (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) (some N)))) x
                ) ;; itr x ∧
            tgt =
              x <- (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) (some N)))) ;; itr x
      case a.a =>
        refine ⟨itr, msk_s, sp_s, rfl, ?_, ?_⟩ <;> rfl
      case a.obg =>
        intro R p src tgt Hrel
        rcases Hrel with ⟨itr, msk_s, sp_s, rfl, rfl, rfl⟩
        rw (occs := .pos [1, 3])
          [yield_namespace_unfold (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N)]
        rw [SRed.tau, SBRed.tau]
        repeat rw [itreeS.bind_tau]
        apply srel_gupaco_tau_step (p := false) (rb := Bot4) (rg := rr)
        rw [SRed.bind, SBRed.bind]
        rw [sandbox_trans_choose_optbool (Γ := Γ) (α := α) (β := β) msk_s sp_s]
        repeat rw [itreeS.bind_bind]
        refine srel_gupaco_choose_diff_step (p := false) (rb := rr) (rg := rr)
          (X := SchOptBool.{u+1}) (choose := srel_yy_y_choose) ?_ ?_ ?_
        · intro x_src
          cases x_src with
          | up ob =>
              cases ob with
              | none =>
                  simp [srel_yy_y_choose]
                  rw [SRed.ret, SBRed.ret, itreeS.bind_ret_l]
                  exact srel_gupaco_eq (p := false) (rb := rr) (rg := rr) _
              | some b =>
                  cases b
                  · simp [srel_yy_y_choose]
                    rw [← itreeS.bind_bind]
                    gbase
                    exact CIH _ _ _ _ ⟨itr, msk_s, sp_s, rfl, rfl, rfl⟩
                  · simp [srel_yy_y_choose]
                    repeat rw [SRed.bind]
                    repeat rw [SBRed.bind]
                    repeat rw [itreeS.bind_bind]
                    apply srel_gupaco_sandbox_trans_option_Guarantee_step
                      (p := false) (rb := rr) (rg := rr) (N := N)
                      (msk := msk_s) (sp := sp_s)
                    unfold Sch.yieldCall
                    rw [SRed.call, SBRed.tau]
                    repeat rw [itreeS.bind_tau]
                    apply srel_gupaco_tau_step (p := false) (rb := rr) (rg := rr)
                    repeat rw [itreeS.bind_bind]
                    apply srel_gupaco_sandbox_HoareCall_step
                      (p := false) (rb := rr) (rg := rr)
                    intro _
                    apply srel_gupaco_sandbox_trans_option_Assume_step
                      (p := false) (rb := rr) (rg := rr) (N := N)
                      (msk := msk_s) (sp := sp_s)
                    rw [← itreeS.bind_bind]
                    gbase
                    exact CIH _ _ _ _ ⟨itr, msk_s, sp_s, rfl, rfl, rfl⟩

omit hsch in
@[rocq_alias isim_yy_y]
theorem isim_yy_y
    (contextual : contextuality)
    (fl_src : GMap fname (Option (fbody.{u+1} «Σ»)))
    (fl_tgt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (g : isim_rel.{u+1,u+2,u+2} «Σ»)
    (ps pt : Bool)
    {Rs : Type (u+2)} {Rt : Type (u+2)}
    (RR : retr_type.{u+1,u+2,u+2} «Σ» Rs Rt)
    (k_src : Unit → itree (crisE.{u+1} «Σ») Rs)
    (i_tgt : itree (crisE.{u+1} «Σ») Rt)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ») :
    isim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) g RR ps pt
      (((SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»)))) ;;;
        (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))))) >>= k_src)
      i_tgt ⊢
    isim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) g RR ps pt
      ((SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
        (Sch.yield (E := crisE.{u+1} «Σ»)))) >>= k_src)
      i_tgt := by
  intro fmr _WF SIM
  unfold isim at SIM ⊢
  guclo (msim_srelC_spec (contextual := contextual) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist))
  exact msim_srelC.msim_srelC_intro RR ps pt _ _ i_tgt fmr
    (srel_yy_y k_src msk_s sp_s) SIM

omit hsch in
@[rocq_alias wsim_yy_y]
theorem wsim_yy_y
    (fl_src : GMap fname (Option (fbody.{u+1} «Σ»)))
    (fl_tgt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    {Rs : Type (u+2)} {Rt : Type (u+2)}
    (RR : retr_type.{u+1,u+2,u+2} «Σ» Rs Rt)
    (E F : CoPset)
    (g : isim_rel.{u+1,u+2,u+2} «Σ»)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (k_s : Unit → itree (crisE.{u+1} «Σ») Rs)
    (i_t : itree (crisE.{u+1} «Σ») Rt) :
    wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist (E, F)
      g Rs Rt RR ps pt
      (((SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»)))) ;;;
        (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))))) >>= k_s)
      i_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist (E, F)
      g Rs Rt RR ps pt
      ((SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
        (Sch.yield (E := crisE.{u+1} «Σ»)))) >>= k_s)
      i_t := by
  rw [wsim_eq]
  iintro SIM W
  iapply (isim_yy_y (contextual := contextuality.open) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) g ps pt RR k_s i_t msk_s sp_s)
  iapply SIM
  iexact W

omit hsch in
@[rocq_alias wsim_yy_y_namespace]
theorem wsim_yy_y_namespace
    (N : Option Namespace)
    (fl_src : GMap fname (Option (fbody.{u+1} «Σ»)))
    (fl_tgt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    {Rs : Type (u+2)} {Rt : Type (u+2)}
    (RR : retr_type.{u+1,u+2,u+2} «Σ» Rs Rt)
    (E F : CoPset)
    (g : isim_rel.{u+1,u+2,u+2} «Σ»)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (k_s : Unit → itree (crisE.{u+1} «Σ») Rs)
    (i_t : itree (crisE.{u+1} «Σ») Rt) :
    wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist (E, F)
      g Rs Rt RR ps pt
      (((SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N))) ;;;
        (SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N)))) >>= k_s)
      i_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist (E, F)
      g Rs Rt RR ps pt
      ((SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
        (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
          (α := α) (β := β) N))) >>= k_s)
      i_t := by
  let y : itree (crisE.{u+1} «Σ») Unit :=
    SB.sandbox msk_s (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
      (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
        (α := α) (β := β) N))
  change
    wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist (E, F)
      g Rs Rt RR ps pt ((y ;;; y) >>= k_s) i_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist (E, F)
      g Rs Rt RR ps pt (y >>= k_s) i_t
  iintro SIM
  iapply (wsim_unfold (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_src) (fl_t := fl_tgt) (Ist := Ist)
    (R_s := Rs) (R_t := Rt) (g := g) (RR := RR) (ps := ps) (pt := pt)
    E F)
  iintro W
  ihave SIM0 :
      wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
        ((∅, ∅) : CoPset × CoPset) g Rs Rt RR ps pt
        ((y ;;; y) >>= k_s) i_t $$ [W SIM]
  · iapply (wsim_fold (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_src) (fl_t := fl_tgt) (Ist := Ist)
      (R_s := Rs) (R_t := Rt) (g := g) (RR := RR) (ps := ps) (pt := pt)
      E F)
    isplitl [W]
    · iexact W
    · iexact SIM
  ihave ISIM := (wsim_isim (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_src) (fl_t := fl_tgt) (Ist := Ist)
    (R_s := Rs) (R_t := Rt) (g := g) (RR := RR) (ps := ps) (pt := pt)) $$ SIM0
  iapply (isim_wsim (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_src) (fl_t := fl_tgt) (Ist := Ist)
    (R_s := Rs) (R_t := Rt) (g := g) (RR := RR) (ps := ps) (pt := pt))
  iintro W0
  ihave SIM1 := ISIM $$ W0
  istop
  intro fmr _WF Hsim
  unfold isim at Hsim ⊢
  guclo (msim_srelC_spec (contextual := contextuality.open)
    (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
  exact msim_srelC.msim_srelC_intro RR ps pt _ _ i_t fmr
    (srel_yy_y_namespace N k_s msk_s sp_s) Hsim

#rocq_ignore wsim_lat_real_both
  "Not an active baseline declaration: the Coq RealLAT section containing this lemma is inside a block comment."
#rocq_ignore wsim_lat_real_tgt
  "Not an active baseline declaration: the Coq RealLAT section containing this lemma is inside a block comment."

/-!
Rocq's six `tac_wsim_yield_*` lemmas are stated over Iris's term-level `envs`.
Lean's proof mode represents that environment only in the elaborator, so its
term-level boundary is the corresponding semantic rule; the metaprogram below
performs the Rocq lemmas' environment lookup, framing, and replacement steps.
Keep the Rocq names as theorem aliases (and hence irreducible declarations) so downstream code can refer to
the same public proof-rule family.
-/

@[rocq_alias tac_wsim_yield_r_r]
alias tac_wsim_yield_r_r := wsim_yield_tgt_rr

@[rocq_alias tac_wsim_yield_N_r]
alias tac_wsim_yield_N_r := wsim_yield_namespace_ir

@[rocq_alias tac_wsim_yield_i_r]
alias tac_wsim_yield_i_r := wsim_yield_tgt_ir

@[rocq_alias tac_wsim_yield_N_N]
alias tac_wsim_yield_N_N := wsim_yield_namespace_N_N

@[rocq_alias tac_wsim_yield_i_N]
alias tac_wsim_yield_i_N := wsim_yield_namespace_i_N

@[rocq_alias tac_wsim_yield_i_i]
alias tac_wsim_yield_i_i := wsim_yield_i_i

/-! ## Scheduler proof-mode tactics -/

public meta section

open Lean Elab Tactic Meta

inductive SchedulerYieldShape where
  | plainPlain
  | namespacePlain
  | plainNamespace
  | namespaceNamespace

def schedulerHeadAction (prog : Expr) : Expr :=
  (penultimateArg? prog).getD prog

def schedulerYieldKind? (prog : Expr) : Option Bool :=
  let action := schedulerHeadAction prog
  if containsConst ``Sch.yield_namespace action then
    some true
  else if containsConst ``Sch.yield action then
    some false
  else
    none

meta def schedulerYieldShape? : TacticM (Option SchedulerYieldShape) := do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "sYield: no goals"
  let (pmGoal, irisGoal) ← Iris.ProofMode.startProofMode main
  if pmGoal != main then
    replaceMainGoal (pmGoal :: rest)
  pmGoal.withContext do
    let goal ← instantiateMVars irisGoal.goal
    let (srcIdx, tgtIdx) ← cNormSimArgIndices goal
    let args := goal.consumeMData.getAppArgs
    let srcProg := args[srcIdx]!
    let tgtProg := args[tgtIdx]!
    let some srcNamespace := schedulerYieldKind? srcProg | return none
    let some tgtNamespace := schedulerYieldKind? tgtProg | return none
    let shape := match srcNamespace, tgtNamespace with
      | false, false => SchedulerYieldShape.plainPlain
      | true, false => SchedulerYieldShape.namespacePlain
      | false, true => SchedulerYieldShape.plainNamespace
      | true, true => SchedulerYieldShape.namespaceNamespace
    return some shape

macro "_sYieldFinish" : tactic =>
  `(tactic|
    first
    | assumption
    | rfl
    | set_solver
    | (simp [PartialMap.get?, msk_scp, msk_true, msk_real,
        SB.msk_default, subevent_call_cris_eq] <;> done)
    | (iframe ∗ % <;>
        first
        | iintro HST HTID
        | iintro HST
        | iintro %_ %_ HST
        | skip))

macro "_sYieldRR" : tactic =>
  `(tactic| (iapply tac_wsim_yield_r_r <;> _sYieldFinish))

macro "_sYieldIR" : tactic =>
  `(tactic| (iapply tac_wsim_yield_i_r <;> _sYieldFinish))

macro "_sYieldII" : tactic =>
  `(tactic| (iapply tac_wsim_yield_i_i <;> _sYieldFinish))

macro "_sYieldNamespaceIR" : tactic =>
  `(tactic| (iapply tac_wsim_yield_N_r <;> _sYieldFinish))

macro "_sYieldNamespaceIN" : tactic =>
  `(tactic| (iapply tac_wsim_yield_i_N <;> _sYieldFinish))

macro "_sYieldNamespaceNN" : tactic =>
  `(tactic| (iapply tac_wsim_yield_N_N <;> _sYieldFinish))

meta def schedulerGoalsAreSim : TacticM Bool := do
  for goal in ← getUnsolvedGoals do
    let isSim ← goal.withContext do
      let target ← instantiateMVars (← goal.getType)
      let some irisGoal := Iris.ProofMode.parseIrisGoal? target |
        return false
      return (← cNormSimArgIndices? (← instantiateMVars irisGoal.goal)).isSome
    unless isSim do
      return false
  return true

meta def schedulerTryCandidates
    (candidates : Array (TSyntax `tactic)) : TacticM Unit := do
  let start ← saveState
  let mut lastError? : Option Exception := none
  for candidate in candidates do
    start.restore
    try
      evalTac candidate
      unless ← schedulerGoalsAreSim do
        throwError "sYield: candidate left a non-simulation side goal"
      return
    catch ex =>
      lastError? := some ex
  start.restore
  match lastError? with
  | some ex => throw ex
  | none => throwError "sYield: no proof rule for the current scheduler yields"

meta def sYieldCore : TacticM Bool := do
  let start ← saveState
  try
    evalTac (← `(tactic| (cNormS; cStepsT)))
  catch _ =>
    start.restore
    return false
  if (← getUnsolvedGoals).isEmpty then
    return true
  let shape? ← try
    schedulerYieldShape?
  catch _ =>
    start.restore
    return false
  try
    match shape? with
    | some .plainPlain =>
        schedulerTryCandidates #[← `(tactic| _sYieldRR), ← `(tactic| _sYieldIR),
          ← `(tactic| _sYieldII)]
    | some .namespacePlain =>
        schedulerTryCandidates #[← `(tactic| _sYieldNamespaceIR)]
    | some .plainNamespace =>
        schedulerTryCandidates #[← `(tactic| _sYieldNamespaceIN)]
    | some .namespaceNamespace =>
        schedulerTryCandidates #[← `(tactic| _sYieldNamespaceNN)]
    | none =>
        schedulerTryCandidates #[← `(tactic| _sYieldRR), ← `(tactic| _sYieldIR),
          ← `(tactic| _sYieldII), ← `(tactic| _sYieldNamespaceIR),
          ← `(tactic| _sYieldNamespaceIN), ← `(tactic| _sYieldNamespaceNN)]
  catch _ =>
    start.restore
    return false
  if (← getUnsolvedGoals).isEmpty then
    return true
  try
    evalTac (← `(tactic| cNormT))
    return true
  catch ex =>
    start.restore
    throw ex

/-- Simulate one source/target scheduler-yield pair. -/
elab "sYield" : tactic => do
  unless ← sYieldCore do
    throwError "sYield: the current programs do not start with scheduler yields"

partial def sYieldsCore : Nat → TacticM Unit
  | 0 => throwError "sYields: exceeded the 256-step progress bound"
  | fuel + 1 => do
      if ← sYieldCore then
        sYieldsCore fuel
      else
        return

/-- Simulate scheduler-yield pairs until neither side starts with a matching pair. -/
elab "sYields" : tactic => sYieldsCore 256

/-- Remove one scheduler yield from the source only. -/
elab "sYieldS" : tactic => do
  let start ← saveState
  try
    evalTac (← `(tactic|
      (cNormS
       first
       | iapply wsim_yield_namespace_src
       | iapply wsim_yield_src)))
  catch ex =>
    start.restore
    throw ex

end

end
end CRIS
