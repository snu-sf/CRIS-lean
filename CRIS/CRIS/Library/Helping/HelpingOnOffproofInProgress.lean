/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofPending
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off in-progress client cases

Coq branch from `library/helping/HelpingOnOffproof.v`, line 1576:
`{ (* 2. InProgress client *) ... }`.
-/

namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped CRIS
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace HelpingOnOff

universe g
universe r

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ] [hsch : schGS Γ «Σ» α]
variable [hhelp : helpingGS.{g} «Σ»]

variable (mn : String) (msk : GSet String)
variable (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))

/-!
Coq proof structure for the in-progress self-job subcase:

1. expose matching `helpee_inprogress_s`/`helpee_inprogress_t` programs;
2. synchronize option-assume and the scheduler yield;
3. run the current job loop on both sides under the same scheduler choices;
4. when the job returns, publish `Done ret` through the helping resource;
5. after a yield/scheduler switch, re-enter the Paco invariant through the
   tagged continuation with either `InProgress` or untagged `none`.
-/
theorem helping_onoff_case_inprogress_self_job
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (WF : Mod.wf
      (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (WFS : Mod.wf
      (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (ps pt : smj) (rt rs : GRAUR «Σ»)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g})
    (itr_s itr_tgt0 : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (arg : SAny.t.{g}) (N : Option Namespace) (rid : Nat)
    (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
    (HCIH :
      helpingOnOffRel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs)
        (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2) ctx rs_t rs_s <7= rr)
    (Hstid_cur_length : stid < tl.length)
    (Hlookup :
      ∀ (i : Nat) (old_s old_t :
          Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
        (old_tag : HelpThreadTag.{g}),
        tl[i]? = some ((old_s, old_t), old_tag) →
          help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) jobs old_s old_t old_tag ∧
          match old_tag with
          | some (Sum.inl (_, help_state.Pend _ _, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | some (Sum.inl (_, help_state.InProgress, _)) =>
              ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
                ths[mtid_i]? = some (i, ro_i)
          | _ => True)
    (Hst_src :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldSrcState ths mtid st_ctx))
    (Hst_tgt :
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
        v.isSome = true) (yieldTgtState ths mtid st_ctx))
    (Hres : HelpingResources.res_rel (hhelp := hhelp) reqmap rt rs)
    (Htl :
      tl[stid]? =
        some ((itr_s, itr_tgt0),
          some (Sum.inl (rid, help_state.InProgress, none))))
    (Hreqmap : reqmap_rel tl reqmap)
    (Hextra :
      ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
        ths[mtid_i]? = some (stid, ro_i))
    (Htid_src :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_s)
    (Htid_tgt :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? = some itr_tgt0)
    (Hsrc_eq :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N arg ktr_s)
    (Htgt_eq :
      itr_tgt0 = helpee_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N arg rid ktr_t)
    (Hkont :
      ∀ ret : Any.t.{g+1},
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
          (mn := mn) (msk := msk) jobs
          (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) ps pt
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (yieldSrcState ths mtid st_ctx, rs))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))
        (yieldTgtState ths mtid st_ctx, rt)) := by
  -- Coq branch `{ (* 2. InProgress client / 2.1 self job *) ... }`.
  have Hrs : ✓ rs := Hres.1
  have Hr : (Own rs : iProp «Σ») ⊢
      iprop(|==> (Own rt ∗ HelpingResources.HelpAuth reqmap ∗
        HelpingResources.HelpRun reqmap)) := Hres.2
  have Hcontinue_tag_active :=
    helping_onoff_continue_tag_active
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) (jobs := jobs)
      (rr := rr) ctx rs_t rs_s tl mtid stid ths st_ctx
      HCIH Hstid_cur_length Hlookup Hst_src
  rw [Hsrc_eq] at Htid_src
  rw [Htgt_eq] at Htid_tgt
  refine gsim_tau_src (Hi := by
    simpa [helpee_inprogress_s] using Htid_src) ?_
  refine gsim_tau_tgt (Hi := by
    simpa [helpee_inprogress_t] using Htid_tgt) ?_
  let afterAssume_s : Unit →
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    fun _ =>
      ret <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            ret <- SB.sandbox (msk_pure («Σ» := «Σ»))
              (jobs arg) ;;
            ret <- match ret with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β)
                      N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg)) arg1)
              | Sum.inr ret =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret)) ;;
      ktr_s (Any.upcast (T := SAny.t.{g}) ret)
  let afterAssume_t : Unit →
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    fun _ =>
      ret <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            ret <- SB.sandbox (msk_pure («Σ» := «Σ»))
              (jobs arg) ;;
            ret <- match ret with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β)
                      N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg)) arg1)
              | Sum.inr ret =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret ;;
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume
                (HelpingResources.HelpDone rid ret)) ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret)) ;;
      ktr_t (Any.upcast (T := SAny.t.{g}) ret)
  let current_s : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
    ⇓cris (ret <- ⇓sb(msk_scp (HelpingOff.scopes mn)
      msk_true)
        (option_Assume (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) N ;;;
          SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace
                (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
              ret <- SB.sandbox
                (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
              ret <- match ret with
                | Sum.inl arg1 =>
                    Tau (ITree.iter (fun arg =>
                      Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        N ;;;
                      SB.sandbox (msk_pure («Σ» := «Σ»))
                        (jobs arg)) arg1)
                | Sum.inr ret =>
                    Ret (E := crisE.{g+1} «Σ»)
                      (R := SAny.t.{g}) ret ;;
              Sch.yield_namespace
                (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := SAny.t.{g}) ret)) ;;
      ktr_s (Any.upcast (T := SAny.t.{g}) ret))
  let current_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
    ⇓cris (ret <- ⇓sb(msk_scp (HelpingOff.scopes mn)
      msk_true)
        (option_Assume (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) N ;;;
          SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace
                (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
              ret <- SB.sandbox
                (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
              ret <- match ret with
                | Sum.inl arg1 =>
                    Tau (ITree.iter (fun arg =>
                      Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β)
                        N ;;;
                      SB.sandbox (msk_pure («Σ» := «Σ»))
                        (jobs arg)) arg1)
                | Sum.inr ret =>
                    Ret (E := crisE.{g+1} «Σ»)
                      (R := SAny.t.{g}) ret ;;
              trigger (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume
                  (HelpingResources.HelpDone rid ret)) ;;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := SAny.t.{g}) ret)) ;;
      ktr_t (Any.upcast (T := SAny.t.{g}) ret))
  have Hstid_src_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  have Hstid_tgt_map_length :
      stid < (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).length := by
    simpa [List.length_map] using Hstid_cur_length
  refine gsim_option_Assume_both_view (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) (r := Bot7) (g := rr)
    (iprop(HelpingResources.HelpAuth reqmap ∗
      HelpingResources.HelpRun reqmap) : iProp «Σ»)
    N
    (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
      ret_src.2 = ret_tgt.2)
    smj_top smj_top
    (yieldSrcState ths mtid st_ctx)
    (yieldTgtState ths mtid st_ctx)
    (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn msk jobs ctx rs_s)
    (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn msk jobs ctx rs_t)
    stid stid
    ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
      (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
      current_s)
    ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
      (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
      current_t)
    (HelpingOff.scopes mn) afterAssume_s afterAssume_t
    rt rs ?_ ?_ Hrs Hr ?_
  · simp [List.getElem?_set_self Hstid_src_map_length,
      current_s, afterAssume_s, SBRed.bind, SRed.bind,
      itreeS.bind_bind]
  · simp [List.getElem?_set_self Hstid_tgt_map_length,
      current_t, afterAssume_t, SBRed.bind, SRed.bind,
      itreeS.bind_bind]
  · intro rt1 rs1 Hrs1 Hr1
    rw [List.set_set, List.set_set]
    let afterYield_s :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      ret <- ⇓sb(msk_scp (HelpingOff.scopes mn)
        msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (ret <- SB.sandbox
            (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
            ret <- match ret with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α) (β := β)
                      N ;;;
                    SB.sandbox (msk_pure («Σ» := «Σ»))
                      (jobs arg)) arg1)
              | Sum.inr ret =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret)) ;;
      ktr_s (Any.upcast (T := SAny.t.{g}) ret)
    let afterYield_t :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
        msk_true)
        (SModTr.trans (Γ := Γ) (α := α)
          (β := β) (∅ : specmap.{g+1} «Σ»)
          (ret <- SB.sandbox (msk_pure («Σ» := «Σ»))
            (jobs arg) ;;
            ret <- ITree.on_left ret (fun arg =>
              Tau (ITree.iter (fun arg =>
                Sch.yield_namespace
                  (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  N ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arg)) arg)) ;;
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume
                (HelpingResources.HelpDone rid ret)) ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret))) ;;
      ktr_t x
    refine gsim_Yield_tgt (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β)
      (τ := τ) (mn := mn) (msk := msk)
      (jobs := jobs) (r := Bot7) (g := rr)
      (iprop(HelpingResources.HelpAuth reqmap ∗
        HelpingResources.HelpRun reqmap) : iProp «Σ»)
      N
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2)
      smj_top smj_top stid stid
      ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).set stid
        (⇓cris (afterAssume_s ())))
      ((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).set stid
        (⇓cris (afterAssume_t ())))
      (HelpingOff.scopes mn) afterYield_s afterYield_t
      ctx st_ctx rs_t rs_s ths mtid mtid rt1 rs1 WFS WF
      Hst_src Hst_tgt Hrs1 Hr1 ?_ ?_ ?_ ?_
    · simp [List.getElem?_set_self Hstid_src_map_length,
        afterAssume_s, afterYield_s, SBRed.bind,
        SRed.bind, itreeS.bind_bind]
    · simp [List.getElem?_set_self Hstid_tgt_map_length,
        afterAssume_t, afterYield_t, SBRed.bind,
        SRed.bind, itreeS.bind_bind]
      simp [SRed.bind, SRed.ret, SBRed.bind, SBRed.ret,
        itreeS.bind_bind, itreeS.bind_ret_l,
        ITree.on_left]
      congr
      funext _
      congr
      funext _
      congr
      rename_i _ ret
      cases ret <;> rfl
    · rw [List.set_set, List.set_set]
      let yieldBody :
          itree (crisE.{g+1} «Σ») Unit :=
        b <- Sch.choose_optbool
          (E := crisE.{g+1} «Σ») ;;
        match b.down with
        | none =>
            Ret (E := crisE.{g+1} «Σ») (R := Unit)
              ()
        | some false =>
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N
        | some true =>
            option_Guarantee (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N
      let afterTau_s_direct :
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ») yieldBody) ;;;
        afterYield_s
      have Htid_s_tau_direct :
          (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set
              stid
              (⇓cris ((⇓sb(msk_scp
                (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β) (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N))) ;;; afterYield_s))))[stid]? =
            some (⇓cris (Tau afterTau_s_direct)) := by
        simp only [List.getElem?_set_self
          Hstid_src_map_length, Option.some.injEq]
        rw [yield_namespace_unfold]
        simp only [SRed.tau, SBRed.tau,
          itreeS.bind_tau, yieldBody,
          afterTau_s_direct]
        rfl
      refine gsim_tau_src (k := afterTau_s_direct)
        (Hi := Htid_s_tau_direct) ?_
      rw [List.set_set]
      let k_choose_s_direct (b : SchOptBool.{g+1}) :
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (match b.down with
            | none =>
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Unit) ()
            | some false =>
                Sch.yield_namespace
                  (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  N
            | some true =>
                option_Guarantee (Γ := Γ)
                  («Σ» := «Σ») (α := α) (β := β)
                  N ;;;
                Sch.yieldCall
                  (E := crisE.{g+1} «Σ») ;;;
                option_Assume (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) N ;;;
                Sch.yield_namespace
                  (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  N)) ;;;
        afterYield_s
      have Htid_s_choose_direct :
          (((tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»))).set
              stid
              (⇓cris afterTau_s_direct))[stid]?) =
            some (⇓cris
              (crisChoose SchOptBool.{g+1}
                k_choose_s_direct)) := by
        simp only [List.getElem?_set_self
          Hstid_src_map_length, Option.some.injEq,
          afterTau_s_direct, yieldBody,
          k_choose_s_direct, Sch.choose_optbool,
          itreeS.trigger, ITree.trigger]
        rw [SRed.bind]
        rw [SRed.vis_coreE]
        rw [SBRed.bind]
        rw [SBRed.vis]
        simp only [subevent_core_cris_eq, msk_scp,
          msk_true, SB.msk_default, Bool.true_or,
          Bool.cond_true, crisChoose, crisCore, SRed.ret,
          SBRed.ret, itreeS.bind_bind,
          itreeS.bind_ret_l]
        rfl
      refine gsim_Choose_src
        (X := SchOptBool.{g+1})
        (k := k_choose_s_direct)
        (Hi := Htid_s_choose_direct) ?_
      refine ⟨ULift.up (none : Option Bool), ?_⟩
      rw [List.set_set]
      have Hsrc_none_direct :
          k_choose_s_direct
            (ULift.up (none : Option Bool)) =
            afterYield_s := by
        simp [k_choose_s_direct, SRed.ret,
          SBRed.ret, itreeS.bind_ret_l]
      rw [Hsrc_none_direct]
      let jobK_s_direct
          (ret : SAny.t.{g} ⊕ SAny.t.{g}) :
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        ret' <- ⇓sb(msk_scp
          (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α)
            (β := β) (∅ : specmap.{g+1} «Σ»)
            (ret' <- match ret with
              | Sum.inl arg1 =>
                  Tau (ITree.iter (fun arg =>
                    Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α)
                      (β := β) N ;;;
                    SB.sandbox
                      (msk_pure («Σ» := «Σ»))
                      (jobs arg)) arg1)
              | Sum.inr ret =>
                  Ret (E := crisE.{g+1} «Σ»)
                    (R := SAny.t.{g}) ret ;;
            Sch.yield_namespace
              (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := SAny.t.{g}) ret')) ;;
        ktr_s (Any.upcast (T := SAny.t.{g}) ret')
      let jobK_t_direct
          (ret : SAny.t.{g} ⊕ SAny.t.{g}) :
          Citree.{g+1} (crisE.{g+1} «Σ»)
            Any.t.{g+1} :=
        x <- ⇓sb(msk_scp
          (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α)
            (β := β) (∅ : specmap.{g+1} «Σ»)
            (ret' <- ITree.on_left ret (fun arg =>
              Tau (ITree.iter (fun arg =>
                Sch.yield_namespace
                  (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  N ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arg)) arg)) ;;
            trigger (E := agE.{g+1} «Σ»)
              (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume
                (HelpingResources.HelpDone rid ret')) ;;;
            Ret (E := crisE.{g+1} «Σ»)
              (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret'))) ;;
        ktr_t x
      have Hsrc_job_direct :
          afterYield_s =
            (x <- ⇓sb(msk_scp
              (HelpingOn.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arg))) ;;
            jobK_s_direct x) := by
        simp [afterYield_s, jobK_s_direct,
          HelpingOn.scopes, HelpingOff.scopes,
          SRed.bind, SRed.ret, SBRed.bind,
          SBRed.ret, Red.bind, itreeS.bind_bind,
          itreeS.bind_ret_l, ITree.on_left]
      have Htgt_job_direct :
          afterYield_t =
            (x <- ⇓sb(msk_scp
              (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (SB.sandbox (msk_pure («Σ» := «Σ»))
                  (jobs arg))) ;;
            jobK_t_direct x) := by
        simp [afterYield_t, jobK_t_direct,
          HelpingOn.scopes, HelpingOff.scopes,
          SRed.bind, SRed.ret, SBRed.bind,
          SBRed.ret, Red.bind, itreeS.bind_bind,
          itreeS.bind_ret_l, ITree.on_left]
      rw [Hsrc_job_direct, Htgt_job_direct]
      refine GSimAux.gsim_flag (p_s1 := smj_bot)
        (p_t1 := smj_bot) (p_s := smj_top)
        (p_t := smj_top)
        (smj_le_bot smj_top)
        (smj_le_bot smj_top) ?_
      refine gsim_jobs_both_view (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) (r := Bot7) (g := rr)
        (iprop(HelpingResources.HelpAuth reqmap ∗
          HelpingResources.HelpRun reqmap) : iProp «Σ»)
        (job := jobs arg)
        (RR := fun ret_src ret_tgt :
          threadRet.{g+1} «Σ» =>
          ret_src.2 = ret_tgt.2)
        (st_s := yieldSrcState ths mtid st_ctx)
        (st_t := yieldTgtState ths mtid st_ctx)
        (prog_s := prog_s (Γ := Γ) (α := α)
          (β := β) (τ := τ) mn msk jobs ctx rs_s)
        (prog_t := prog_t (Γ := Γ) (α := α)
          (β := β) (τ := τ) mn msk jobs ctx rs_t)
        (tid_s := stid) (tid_t := stid)
        (tp_s := tl.map
          (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»)))
        (tp_t := tl.map
          (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»)))
        (sp := (∅ : specmap.{g+1} «Σ»))
        (k_s := jobK_s_direct)
        (k_t := jobK_t_direct)
        (res_t := rt1) (res_s := rs1) (mn := mn)
        Hstid_src_map_length Hstid_tgt_map_length
        Hrs1 Hr1 ?_
      intro rt3 rs3 ret Hrs3 Hr3
      let progS : lmodProg.{g+1} «Σ» :=
        prog_s (Γ := Γ) (α := α) (β := β)
          (τ := τ) mn msk jobs ctx rs_s
      let progT : lmodProg.{g+1} «Σ» :=
        prog_t (Γ := Γ) (α := α) (β := β)
          (τ := τ) mn msk jobs ctx rs_t
      let tpS : List (lmodThread.{g+1} «Σ») :=
        tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»))
      let tpT : List (lmodThread.{g+1} «Σ») :=
        tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»))
      have Hinprogress0 : PartialMap.get? reqmap rid =
          some help_state.InProgress := by
        exact reqmap_rel_Some reqmap rid tl stid
          (itr_s, itr_tgt0) help_state.InProgress none
          Htl Hreqmap
      have Hfinish : ∀ (rt1 rs1 : GRAUR «Σ»)
          (ret1 : SAny.t.{g}), ✓ rs1 →
          ((Own rs1 : iProp «Σ») ⊢
            iprop(|==> (Own rt1 ∗
              HelpingResources.HelpAuth reqmap ∗
              HelpingResources.HelpRun reqmap))) →
          gpaco7 (@_gsim.{g+1,g+2,g+2})
            (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
            (threadRet.{g+1} «Σ»)
            (threadRet.{g+1} «Σ»)
            (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
              ret_src.2 = ret_tgt.2)
            smj_bot smj_bot
            (interpThread progS stid
              (tpS.set stid (⇓cris
                (jobK_s_direct (Sum.inr ret1))))
              (yieldSrcState ths mtid st_ctx, rs1))
            (interpThread progT stid
              (tpT.set stid (⇓cris
                (jobK_t_direct (Sum.inr ret1))))
              (yieldTgtState ths mtid st_ctx, rt1)) := by
        intro rt1 rs1 ret1 Hrs1 Hr1
        let cont_s_done :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          ktr_s (Any.upcast (T := SAny.t.{g}) ret1)
        refine gsim_yield_namespace_src_none
          (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) (r := Bot7) (gp := rr) N
          (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
            ret_src.2 = ret_tgt.2)
          smj_bot smj_bot
          (yieldSrcState ths mtid st_ctx)
          progS stid
          (tpS.set stid (⇓cris
            (jobK_s_direct (Sum.inr ret1))))
          (HelpingOff.scopes mn) cont_s_done rs1
          (interpThread progT stid
            (tpT.set stid (⇓cris
              (jobK_t_direct (Sum.inr ret1))))
            (yieldTgtState ths mtid st_ctx, rt1))
          (by
            simp [List.getElem?_set_self
              Hstid_src_map_length, tpS,
              jobK_s_direct, cont_s_done,
              SRed.bind, SRed.ret, SBRed.bind,
              SBRed.ret, itreeS.bind_bind,
              itreeS.bind_ret_l]) ?_
        rw [List.set_set]
        rcases HelpingResources.res_rel_publish
            reqmap rt1 rs1 rid ret1 Hinprogress0
            ⟨Hrs1, Hr1⟩ with
          ⟨rt2, Hrt2, Hupd2, Hres2⟩
        let k_done (_ : Unit) :
            Citree.{g+1} (crisE.{g+1} «Σ»)
              Any.t.{g+1} :=
          ktr_t (Any.upcast (T := SAny.t.{g}) ret1)
        refine gsim_Assume_tgt
          (P := HelpingResources.HelpDone rid ret1)
          (k := k_done)
          (Hi := by
            simp only [List.getElem?_set_self
              Hstid_tgt_map_length, Option.some.injEq,
              tpT, jobK_t_direct, k_done,
              ITree.on_left, itreeS.trigger,
              ITree.trigger, SRed.ret, SBRed.ret,
              itreeS.bind_ret_l]
            rw [SRed.bind]
            rw [SBRed.bind]
            rw [SRed.vis_agE]
            rw [SBRed.vis]
            simp only [subevent_ag_cris_eq, msk_scp,
              msk_true, SB.msk_default, Bool.true_or,
              Bool.cond_true, crisAssume, SRed.ret, SBRed.ret,
              itreeS.bind_bind, itreeS.bind_ret_l]
            rfl) ?_
        refine ⟨rt2, Hrt2, Hupd2, ?_⟩
        rw [List.set_set]
        let new_s :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
              Any.t.{g+1} :=
          ⇓cris (ktr_s
            (Any.upcast (T := SAny.t.{g}) ret1))
        let new_t :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
              Any.t.{g+1} :=
          ⇓cris (ktr_t
            (Any.upcast (T := SAny.t.{g}) ret1))
        have Hrel_new :
            help_rel (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk)
              jobs new_s new_t none := by
          simpa [new_s, new_t] using
            Hkont (Any.upcast (T := SAny.t.{g}) ret1)
        let reqmap_done : GMap Nat help_state.{g} :=
          PartialMap.insert reqmap rid
            (help_state.Done ret1)
        have Hreqmap_new :
            reqmap_rel
              (tl.set stid ((new_s, new_t), none))
              reqmap_done := by
          exact reqmap_rel_done_2 tl stid rid
            help_state.InProgress (itr_s, itr_tgt0)
            (new_s, new_t) reqmap ret1 Htl Hreqmap
        have Hres_done : HelpingResources.res_rel
            (hhelp := hhelp) reqmap_done rt2 rs1 := by
          simpa [reqmap_done] using Hres2
        simpa [progS, progT, tpS, tpT, new_s,
          new_t, k_done] using
          Hcontinue_tag_active rt2 rs1 reqmap_done
            Hres_done Hst_tgt new_s new_t none Hrel_new
            Hreqmap_new trivial mtid stid
      cases ret with
      | inl arg1 =>
          let jobLoop_s (argj : SAny.t.{g}) :
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
            r <- ⇓sb(msk_scp (HelpingOff.scopes mn)
              msk_true)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (ITree.iter (fun arg =>
                  Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N ;;;
                  SB.sandbox
                    (msk_pure («Σ» := «Σ»))
                    (jobs arg)) argj)) ;;
            (⇓sb(msk_scp (HelpingOff.scopes mn)
              msk_true)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (Sch.yield_namespace
                  (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  N))) ;;;
            ktr_s (Any.upcast (T := SAny.t.{g}) r)
          let jobLoop_t (argj : SAny.t.{g}) :
              Citree.{g+1} (crisE.{g+1} «Σ»)
                Any.t.{g+1} :=
            x <- ⇓sb(msk_scp (HelpingOff.scopes mn)
              msk_true)
              (SModTr.trans (Γ := Γ) (α := α)
                (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (ret' <- ITree.iter (fun arg =>
                  Sch.yield_namespace
                    (E := crisE.{g+1} «Σ»)
                    («Σ» := «Σ») (α := α) (β := β)
                    N ;;;
                  SB.sandbox
                    (msk_pure («Σ» := «Σ»))
                    (jobs arg)) argj ;;
                trigger (E := agE.{g+1} «Σ»)
                  (F := crisE.{g+1} «Σ»)
                  EventUnit.{g+1}
                  (agE.Assume
                    (HelpingResources.HelpDone rid ret')) ;;;
                Ret (E := crisE.{g+1} «Σ»)
                  (R := Any.t.{g+1})
                  (Any.upcast
                    (T := SAny.t.{g}) ret'))) ;;
            ktr_t x
          let jobLoopRel :
              GSimRel.{g+1,g+2,g+2} :=
            fun R_src R_tgt RR' ps pt itr_src
                itr_tgt =>
              ∃ hRsrc : R_src =
                  threadRet.{g+1} «Σ»,
              ∃ hRtgt : R_tgt =
                  threadRet.{g+1} «Σ»,
              HEq RR'
                (fun ret_src ret_tgt :
                  threadRet.{g+1} «Σ» =>
                  ret_src.2 = ret_tgt.2) ∧
              ∃ (rtj rsj : GRAUR «Σ»)
                (argj : SAny.t.{g}),
                ps = smj_bot ∧ pt = smj_bot ∧
                HEq itr_src
                  (interpThread
                    progS stid
                    (tpS.set stid
                      (⇓cris (jobLoop_s argj)))
                    (yieldSrcState ths mtid st_ctx,
                      rsj)) ∧
                HEq itr_tgt
                  (interpThread
                    progT stid
                    (tpT.set stid
                      (⇓cris (jobLoop_t argj)))
                    (yieldTgtState ths mtid st_ctx,
                      rtj)) ∧
                ✓ rsj ∧
                ((Own rsj : iProp «Σ») ⊢
                  iprop(|==> (Own rtj ∗
                    HelpingResources.HelpAuth reqmap ∗
                    HelpingResources.HelpRun reqmap)))
          refine gsim_tau_src (k := jobLoop_s arg1)
            (Hi := by
              simp [List.getElem?_set_self
                Hstid_src_map_length, tpS,
                jobLoop_s, jobK_s_direct, SRed.bind,
                SRed.tau, SRed.ret, SBRed.bind,
                SBRed.tau, SBRed.ret,
                itreeS.bind_tau, itreeS.bind_bind,
                itreeS.bind_ret_l, ITree.on_left]) ?_
          refine gsim_tau_tgt (k := jobLoop_t arg1)
            (Hi := by
              simp [List.getElem?_set_self
                Hstid_tgt_map_length, tpT,
                jobLoop_t, jobK_t_direct, SRed.bind,
                SRed.tau, SRed.ret, SBRed.bind,
                SBRed.tau, SBRed.ret,
                itreeS.bind_tau, itreeS.bind_bind,
                itreeS.bind_ret_l, ITree.on_left]) ?_
          rw [List.set_set, List.set_set]
          refine GSimAux.gsim_flag
            (p_s1 := smj_bot) (p_t1 := smj_bot)
            (p_s := smj_top) (p_t := smj_top)
            (smj_le_bot smj_top)
            (smj_le_bot smj_top) ?_
          gcofix CIH2 using
            (Paco.gpaco7_cofix (gf_mon := gsim_mon)) with rr2
          case l =>
            exact jobLoopRel
          case a =>
            refine ⟨rfl, rfl, HEq.rfl, rt3, rs3,
              arg1, rfl, rfl, HEq.rfl, HEq.rfl,
              Hrs3, Hr3⟩
          case obg =>
            rename_i LEg
            intro R_src R_tgt RR' ps' pt' itr_src'
              itr_tgt' Hrel_loop
            rcases Hrel_loop with
              ⟨hRsrc, hRtgt, hRR, rtj, rsj, argj,
                hps, hpt, hsrc, htgt, Hrsj, Hrj⟩
            cases hRsrc
            cases hRtgt
            cases hRR
            cases hps
            cases hpt
            cases hsrc
            cases htgt
            let loopAfterTau_s :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} := jobLoop_s argj
            let loopAfterTau_t :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} := jobLoop_t argj
            let loopAfterYield_s :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              ret' <- ⇓sb(msk_scp
                (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (SB.sandbox
                    (msk_pure («Σ» := «Σ»))
                    (jobs argj))) ;;
              jobK_s_direct ret'
            let loopAfterYield_t :
                Citree.{g+1} (crisE.{g+1} «Σ»)
                  Any.t.{g+1} :=
              ret' <- ⇓sb(msk_scp
                (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α)
                  (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (SB.sandbox
                    (msk_pure («Σ» := «Σ»))
                    (jobs argj))) ;;
              jobK_t_direct ret'
            refine gsim_Yield_tgt (Γ := Γ) («Σ» := «Σ»)
              (α := α)
              (β := β) (τ := τ) (mn := mn)
              (msk := msk) (jobs := jobs)
              (r := Bot7) (g := rr2)
              (iprop(HelpingResources.HelpAuth reqmap ∗
                HelpingResources.HelpRun reqmap) : iProp «Σ»)
              N
              (fun ret_src ret_tgt :
                threadRet.{g+1} «Σ» =>
                ret_src.2 = ret_tgt.2)
              smj_bot smj_bot stid stid
              (tpS.set stid (⇓cris loopAfterTau_s))
              (tpT.set stid (⇓cris loopAfterTau_t))
              (HelpingOff.scopes mn)
              loopAfterYield_s loopAfterYield_t
              ctx st_ctx rs_t rs_s ths mtid mtid rtj rsj
              WFS WF Hst_src Hst_tgt Hrsj Hrj ?_ ?_ ?_ ?_
            · rw [List.getElem?_set_self
                Hstid_src_map_length]
              simp only [Option.some.injEq,
                loopAfterTau_s]
              change ⇓cris (jobLoop_s argj) =
                ⇓cris ((⇓sb(msk_scp
                  (HelpingOff.scopes mn) msk_true)
                  (SModTr.trans (Γ := Γ) (α := α)
                    (β := β)
                    (∅ : specmap.{g+1} «Σ»)
                    (Sch.yield_namespace
                      (E := crisE.{g+1} «Σ»)
                      («Σ» := «Σ») (α := α)
                      (β := β) N))) ;;;
                  loopAfterYield_s)
              dsimp [jobLoop_s, loopAfterYield_s]
              rw [itreeS.unfold_iter]
              simp [SRed.bind, SRed.ret, SBRed.bind,
                SBRed.ret, Red.bind,
                itreeS.bind_bind,
                itreeS.bind_ret_l, ITree.on_left,
                match_sum_eq_on_left, Bind.bind,
                jobK_s_direct]
              convert rfl
              rename_i lr
              cases lr <;> rfl
            · rw [List.getElem?_set_self
                Hstid_tgt_map_length]
              dsimp [loopAfterTau_t, loopAfterYield_t,
                jobLoop_t, jobK_t_direct]
              rw [itreeS.unfold_iter]
              simp [SRed.bind, SRed.ret, SBRed.bind,
                SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l, ITree.on_left]
            · rw [List.set_set, List.set_set]
              refine gsim_yield_namespace_src_none
                (Γ := Γ) (α := α) (β := β)
                (τ := τ) (r := Bot7) (gp := rr2)
                N
                (fun ret_src ret_tgt :
                  threadRet.{g+1} «Σ» =>
                  ret_src.2 = ret_tgt.2)
                smj_top smj_top
                (yieldSrcState ths mtid st_ctx)
                progS stid
                (tpS.set stid (⇓cris
                  ((⇓sb(msk_scp
                    (HelpingOff.scopes mn) msk_true)
                    (SModTr.trans (Γ := Γ) (α := α)
                      (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace
                        (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α)
                        (β := β) N))) ;;;
                    loopAfterYield_s)))
                (HelpingOff.scopes mn)
                loopAfterYield_s rsj
                (interpThread progT stid
                  (tpT.set stid
                    (⇓cris loopAfterYield_t))
                  (yieldTgtState ths mtid st_ctx, rtj)) ?_ ?_
              · rw [List.getElem?_set_self
                  Hstid_src_map_length]
              · rw [List.set_set]
                have Hsrc_loop_job :
                    loopAfterYield_s =
                      (r <- ⇓sb(msk_scp
                        (HelpingOn.scopes mn)
                        msk_true)
                        (SModTr.trans (Γ := Γ)
                          (α := α) (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (SB.sandbox
                            (msk_pure («Σ» := «Σ»))
                            (jobs argj))) ;;
                      jobK_s_direct r) := by
                  simp [loopAfterYield_s,
                    jobK_s_direct,
                    HelpingOn.scopes,
                    HelpingOff.scopes, SRed.bind,
                    SRed.ret, SBRed.bind,
                    SBRed.ret, Red.bind,
                    itreeS.bind_bind,
                    itreeS.bind_ret_l,
                    ITree.on_left]
                have Htgt_loop_job :
                    loopAfterYield_t =
                      (r <- ⇓sb(msk_scp
                        (HelpingOff.scopes mn)
                        msk_true)
                        (SModTr.trans (Γ := Γ)
                          (α := α) (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (SB.sandbox
                            (msk_pure («Σ» := «Σ»))
                            (jobs argj))) ;;
                      jobK_t_direct r) := by
                  simp [loopAfterYield_t,
                    jobK_t_direct,
                    HelpingOn.scopes,
                    HelpingOff.scopes, SRed.bind,
                    SRed.ret, SBRed.bind,
                    SBRed.ret, Red.bind,
                    itreeS.bind_bind,
                    itreeS.bind_ret_l,
                    ITree.on_left]
                rw [Hsrc_loop_job, Htgt_loop_job]
                refine GSimAux.gsim_flag
                  (p_s1 := smj_bot)
                  (p_t1 := smj_bot)
                  (p_s := smj_top)
                  (p_t := smj_top)
                  (smj_le_bot smj_top)
                  (smj_le_bot smj_top) ?_
                refine gsim_jobs_both_view (Γ := Γ)
                  («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                  (r := Bot7) (g := rr2)
                  (iprop(HelpingResources.HelpAuth reqmap ∗
                    HelpingResources.HelpRun reqmap) : iProp «Σ»)
                  (job := jobs argj)
                  (RR := fun ret_src ret_tgt :
                    threadRet.{g+1} «Σ» =>
                    ret_src.2 = ret_tgt.2)
                  (st_s := yieldSrcState ths mtid
                    st_ctx)
                  (st_t := yieldTgtState ths mtid st_ctx)
                  (prog_s := progS) (prog_t := progT)
                  (tid_s := stid) (tid_t := stid)
                  (tp_s := tpS) (tp_t := tpT)
                  (sp := (∅ : specmap.{g+1} «Σ»))
                  (k_s := jobK_s_direct)
                  (k_t := jobK_t_direct)
                  (res_t := rtj) (res_s := rsj) (mn := mn)
                  Hstid_src_map_length
                  Hstid_tgt_map_length Hrsj Hrj ?_
                intro rt4 rs4 ret4 Hrs4 Hr4
                cases ret4 with
                | inl arg4 =>
                    let loopAfterTau_s4 :
                        Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1} :=
                      r <- ⇓sb(msk_scp
                        (HelpingOff.scopes mn)
                        msk_true)
                        (SModTr.trans (Γ := Γ)
                          (α := α) (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (ITree.iter (fun arg =>
                            Sch.yield_namespace
                              (E := crisE.{g+1} «Σ»)
                              («Σ» := «Σ») (α := α)
                              (β := β) N ;;;
                            SB.sandbox
                              (msk_pure («Σ» := «Σ»))
                              (jobs arg)) arg4)) ;;
                      (⇓sb(msk_scp
                        (HelpingOff.scopes mn)
                        msk_true)
                        (SModTr.trans (Γ := Γ)
                          (α := α) (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (Sch.yield_namespace
                            (E := crisE.{g+1} «Σ»)
                            («Σ» := «Σ») (α := α)
                            (β := β) N))) ;;;
                      ktr_s (Any.upcast
                        (T := SAny.t.{g}) r)
                    let loopAfterTau_t4 :
                        Citree.{g+1}
                          (crisE.{g+1} «Σ»)
                          Any.t.{g+1} :=
                      x <- ⇓sb(msk_scp
                        (HelpingOff.scopes mn)
                        msk_true)
                        (SModTr.trans (Γ := Γ)
                          (α := α) (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (ret' <- ITree.iter (fun arg =>
                            Sch.yield_namespace
                              (E := crisE.{g+1} «Σ»)
                              («Σ» := «Σ») (α := α)
                              (β := β) N ;;;
                            SB.sandbox
                              (msk_pure («Σ» := «Σ»))
                              (jobs arg)) arg4 ;;
                          trigger (E := agE.{g+1} «Σ»)
                            (F := crisE.{g+1} «Σ»)
                            EventUnit.{g+1}
                            (agE.Assume
                              (HelpingResources.HelpDone
                                rid ret')) ;;;
                          Ret (E := crisE.{g+1} «Σ»)
                            (R := Any.t.{g+1})
                            (Any.upcast
                              (T := SAny.t.{g})
                              ret'))) ;;
                      ktr_t x
                    refine gsim_tau_src
                      (k := loopAfterTau_s4)
                      (Hi := by
                        simp [List.getElem?_set_self
                          Hstid_src_map_length, tpS,
                          loopAfterTau_s4,
                          jobK_s_direct, SRed.bind,
                          SRed.tau, SRed.ret,
                          SBRed.bind, SBRed.tau,
                          SBRed.ret,
                          itreeS.bind_tau,
                          itreeS.bind_bind,
                          itreeS.bind_ret_l,
                          ITree.on_left]) ?_
                    refine gsim_tau_tgt
                      (k := loopAfterTau_t4)
                      (Hi := by
                        simp [List.getElem?_set_self
                          Hstid_tgt_map_length, tpT,
                          loopAfterTau_t4,
                          jobK_t_direct, SRed.bind,
                          SRed.tau, SRed.ret,
                          SBRed.bind, SBRed.tau,
                          SBRed.ret,
                          itreeS.bind_tau,
                          itreeS.bind_bind,
                          itreeS.bind_ret_l,
                          ITree.on_left]) ?_
                    rw [List.set_set, List.set_set]
                    apply Paco.gpaco7_step
                      (gf_mon := gsim_mon)
                    apply _gsim.gsim_progress
                      (ps0 := smj_bot)
                      (pt0 := smj_bot)
                    · gbase
                      apply CIH2
                      refine ⟨rfl, rfl, HEq.rfl,
                        rt4, rs4, arg4, rfl, rfl,
                        HEq.rfl, HEq.rfl, Hrs4, Hr4⟩
                    · rfl
                    · rfl
                | inr ret4 =>
                    exact Paco.gpaco7_mon
                      (Hfinish rt4 rs4 ret4 Hrs4 Hr4)
                      (by
                        intro R0 R1 RR0 ps0 pt0 isrc itgt h
                        exact h)
                      LEg
            · intro Hmtid
              constructor
              · exact Hmtid
              · intro mtid_t1 stid_t1 Hmtid_t1
                refine ⟨mtid_t1, stid_t1,
                  Hmtid_t1, ?_⟩
                intro rt2 rs2 Hrs2 Hr2
                rw [List.set_set, List.set_set]
                let new_s :
                    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} :=
                  ⇓cris (Tau ((⇓sb(msk_scp
                    (HelpingOff.scopes mn)
                    msk_true)
                    (option_Assume (Γ := Γ)
                      («Σ» := «Σ») (α := α)
                      (β := β) N ;;;
                      SModTr.trans (Γ := Γ)
                        (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (Sch.yield_namespace
                          (E := crisE.{g+1} «Σ»)
                          («Σ» := «Σ») (α := α)
                          (β := β) N))) ;;;
                    loopAfterYield_s))
                let new_t :
                    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} :=
                  ⇓cris (Tau ((⇓sb(msk_scp
                    (HelpingOff.scopes mn)
                    msk_true)
                    (option_Assume (Γ := Γ)
                      («Σ» := «Σ») (α := α)
                      (β := β) N ;;;
                      SModTr.trans (Γ := Γ)
                        (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (Sch.yield_namespace
                          (E := crisE.{g+1} «Σ»)
                          («Σ» := «Σ») (α := α)
                          (β := β) N))) ;;;
                    loopAfterYield_t))
                have Hrel_new :
                    help_rel (Γ := Γ) (α := α)
                      (β := β) (τ := τ) (mn := mn)
                      (msk := msk) jobs new_s new_t
                      (some (Sum.inl (rid,
                        help_state.InProgress,
                        none))) := by
                  refine help_rel.help_rel_job_loop
                    (Γ := Γ) (α := α) (β := β)
                    (τ := τ) (mn := mn) (msk := msk)
                    (jobs := jobs) (arg := argj)
                    (N := N) (rid := rid)
                    (itr_s := new_s)
                    (itr_t := new_t)
                    (ktr_s := ktr_s) (ktr_t := ktr_t)
                    ?_ ?_ Hkont
                  · simp [new_s, loopAfterYield_s,
                      jobK_s_direct,
                      helpee_inprogress_s,
                      SRed.bind, SRed.ret,
                      SBRed.bind, SBRed.ret,
                      itreeS.bind_bind,
                      itreeS.bind_ret_l,
                      ITree.on_left]
                    rfl
                  · simp [new_t, loopAfterYield_t,
                      jobK_t_direct,
                      helpee_inprogress_t,
                      SRed.bind, SRed.ret,
                      SBRed.bind, SBRed.ret,
                      itreeS.bind_bind,
                      itreeS.bind_ret_l,
                      ITree.on_left]
                    congr
                    funext _
                    congr
                    funext _
                    congr
                    funext _
                    congr
                    rename_i _ _ ret
                    cases ret <;> rfl
                have Hreqmap_new :
                    reqmap_rel
                      (tl.set stid ((new_s, new_t),
                        some (Sum.inl (rid,
                          help_state.InProgress,
                          none))))
                      reqmap := by
                  exact reqmap_rel_id stid (itr_s, itr_tgt0)
                    (new_s, new_t)
                    (some (Sum.inl (rid,
                      help_state.InProgress, none)))
                    tl reqmap Htl Hreqmap
                exact Paco.gpaco7_mon
                  (Hcontinue_tag_active rt2 rs2 reqmap
                    ⟨Hrs2, Hr2⟩ Hst_tgt new_s new_t
                    (some (Sum.inl (rid,
                      help_state.InProgress, none)))
                    Hrel_new Hreqmap_new Hextra
                    mtid_t1 stid_t1)
                  (by
                    intro R0 R1 RR0 ps0 pt0 isrc
                      itgt h
                    exact h)
                  LEg
      | inr ret =>
          exact Hfinish rt3 rs3 ret Hrs3 Hr3
    · intro Hmtid
      constructor
      · exact Hmtid
      · intro mtid_t1 stid_t1 Hmtid_t1
        refine ⟨mtid_t1, stid_t1, Hmtid_t1, ?_⟩
        intro rt2 rs2 Hrs2 Hr2
        rw [List.set_set, List.set_set]
        let new_s :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          ⇓cris (Tau ((⇓sb(msk_scp
            (HelpingOff.scopes mn) msk_true)
            (option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
              SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (Sch.yield_namespace
                  (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  N))) ;;; afterYield_s))
        let new_t :
            Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
          ⇓cris (Tau ((⇓sb(msk_scp
            (HelpingOff.scopes mn) msk_true)
            (option_Assume (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) N ;;;
              SModTr.trans (Γ := Γ) (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ»)
                (Sch.yield_namespace
                  (E := crisE.{g+1} «Σ»)
                  («Σ» := «Σ») (α := α) (β := β)
                  N))) ;;; afterYield_t))
        have Hrel_new :
            help_rel (Γ := Γ) (α := α) (β := β)
              (τ := τ) (mn := mn) (msk := msk)
              jobs new_s new_t
              (some (Sum.inl (rid,
                help_state.InProgress, none))) := by
          refine help_rel.help_rel_job_loop
            (Γ := Γ) (α := α) (β := β) (τ := τ)
            (mn := mn) (msk := msk) (jobs := jobs)
            (arg := arg) (N := N) (rid := rid)
            (itr_s := new_s) (itr_t := new_t)
            (ktr_s := ktr_s) (ktr_t := ktr_t) ?_ ?_
            Hkont
          · simp [new_s, afterYield_s,
              helpee_inprogress_s, SRed.bind,
              SBRed.bind, itreeS.bind_bind,
              itreeS.bind_ret_l]
            rfl
          · simp [new_t, afterYield_t,
              helpee_inprogress_t, SRed.bind,
              SRed.ret, SBRed.bind, SBRed.ret,
              itreeS.bind_bind,
              itreeS.bind_ret_l, ITree.on_left]
            congr
            funext _
            congr
            funext _
            congr
            funext _
            congr
            rename_i _ _ ret
            cases ret <;> rfl
        have Hreqmap_new :
            reqmap_rel
              (tl.set stid ((new_s, new_t),
                some (Sum.inl (rid,
                  help_state.InProgress, none))))
              reqmap := by
          exact reqmap_rel_id stid (itr_s, itr_tgt0)
            (new_s, new_t)
            (some (Sum.inl (rid,
              help_state.InProgress, none)))
            tl reqmap Htl Hreqmap
        exact Hcontinue_tag_active rt2 rs2 reqmap
          ⟨Hrs2, Hr2⟩ Hst_tgt new_s new_t
          (some (Sum.inl (rid,
            help_state.InProgress, none)))
          Hrel_new Hreqmap_new Hextra mtid_t1
          stid_t1


end HelpingOnOff

end
end CRIS
