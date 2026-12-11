/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofTerminate
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off proof layer

Lean port of the definition surface from `library/helping/HelpingOnOffproof.v`.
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
Coq baseline proof structure for `helping_onoff_correct`.

The Coq proof has a short wrapper followed by one large coinduction:

1. prove the source module is well-formed from target well-formedness;
2. split on the context entry lookup and discharge the missing/disabled entry
   cases with the existing entry stubs;
3. compile the concrete entry body and start `gsim_adequacy`;
4. run one Paco coinduction over `helpingOnOffRel`, whose invariant records:
   the paired source/target thread list, scheduler state, target request map,
   `reqmap_rel`, per-thread `help_rel`, and state well-formedness;
5. follow the Coq case order inside the coinduction: no current thread,
   tagged helping states, ordinary context events/calls, exported helping and
   scheduler calls, and continuation states (`inner_spawn_pend`, `join_pend`,
   termination).

The Lean proof keeps this order.  The first structural coinduction cases are
named helper lemmas in `HelpingOnOffproofInitial.lean`; repeated Paco
continuations are in `HelpingOnOffproofContinue.lean`; named coinduction
branches are factored by Coq chunk boundary:

* `HelpingOnOffproofCases.lean`: return and done-client branches;
* `HelpingOnOffproofPending.lean`: Coq line 1359, pending client;
* `HelpingOnOffproofInProgress.lean`: Coq line 1526, in-progress self-job;
* `HelpingOnOffproofBeingHelped.lean`: Coq line 1526, being-helped client;
* `HelpingOnOffproofHelperThread.lean`: Coq line 1774, helper thread;
* `HelpingOnOffproofContext.lean`: Coq line 2078, ordinary context events;
* `HelpingOnOffproofCall*.lean`: Coq line 2447, ordinary calls split into
  run/help/scheduler subcases;
* `HelpingOnOffproofInnerSpawn.lean`: Coq line 3348, inner spawn;
* `HelpingOnOffproofJoin.lean`: Coq line 3420, join;
* `HelpingOnOffproofTerminate.lean`: Coq line 3519, terminate.

This file intentionally keeps only the wrapper/coinduction dispatcher.  The
large branch proofs live in the helper files above, matching the high-level
`{ ... }` chunks in the Coq proof.
-/
set_option maxHeartbeats 8000000 in
@[rocq_alias HelpingOnOff.helping_onoff_correct]
theorem helping_onoff_correct :
    Helping.exports mn ⊆ msk →
    help_erasure_init_cond (hhelp := hhelp) ⊢
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs)
        (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs) := by
  intro Hmsk
  iintro Hauth %ctx
  iapply (gsim_closed_adequacy
    (Γ := Γ) (α := α) (β := β)
    (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
    (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
  iapply (gsim_mod_intro
    (Γ := Γ) (α := α) (β := β)
    (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
    (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
    (help_erasure_init_cond (hhelp := hhelp)))
  · intro WF
    refine ⟨wf_src (Γ := Γ) (α := α) (β := β) (τ := τ)
      mn msk jobs ctx WF, ?_⟩
    intro rt rs Hval Hsplit
    have Hinit : (Own rs : iProp «Σ») ⊢
        iprop(|==> (Own rt ∗ help_erasure_init_cond (hhelp := hhelp))) := by
      iintro Hrs
      ihave ⟨Hrt, Hauth', _Hwinv⟩ := Hsplit $$ Hrs
      imodintro
      isplitl [Hrt]
      · iexact Hrt
      · iexact Hauth'
    have Hres0 := HelpingResources.res_rel_init
      (hhelp := hhelp) rt rs Hval Hinit
    let entryArg : Any.t.{g+1} :=
      Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())
    cases Hctx : PartialMap.get? (Mod.fnsems ctx) fname.entry with
    | none =>
        exact helping_entry_none_gsim (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rt rs entryArg WF Hctx
    | some opt =>
        cases opt with
        | none =>
            exact helping_entry_disabled_gsim (Γ := Γ) (α := α) (β := β)
              (τ := τ) mn msk jobs ctx rt rs entryArg WF Hctx
        | some sem =>
            rcases sem with ⟨mskctx, bd⟩
            let entryFn : Any.t.{g+1} → lmodThread.{g+1} «Σ» :=
              ModTr.trans_fnsem (SB.sandbox_body (mskctx, bd))
            have WFS :
                Mod.wf
                  (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                    ctx) :=
              wf_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx WF
            have Hsrc_mod :
                PartialMap.get?
                  (Mod.fnsems
                    (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                      ctx)) fname.entry =
                  some (some (mskctx, bd)) := by
              rw [lookup_fnsems_None_l
                (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs)
                ctx fname.entry WFS]
              · exact Hctx
              · exact mod_src_entry_none (Γ := Γ) (α := α) (β := β) (τ := τ)
                  mn msk jobs
            have Htgt_mod :
                PartialMap.get?
                  (Mod.fnsems
                    (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                      ctx)) fname.entry =
                  some (some (mskctx, bd)) := by
              rw [lookup_fnsems_None_l
                (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs)
                ctx fname.entry WF]
              · exact Hctx
              · exact mod_tgt_entry_none (Γ := Γ) (α := α) (β := β) (τ := τ)
                  mn msk jobs
            have Hsrc_lmod :
                PartialMap.get?
                  (LMod.fnsems
                    (Mod.to_lmod
                      (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                        ctx) rs)) fname.entry =
                  some entryFn := by
              rw [Mod.to_lmod_fnsems, Hsrc_mod]
              rfl
            have Htgt_lmod :
                PartialMap.get?
                  (LMod.fnsems
                    (Mod.to_lmod
                      (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★
                        ctx) rt)) fname.entry =
                  some entryFn := by
              rw [Mod.to_lmod_fnsems, Htgt_mod]
              rfl
            rw [compile_some_eq_thread
              (Mod.to_lmod
                (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
                rs) entryFn _ Hsrc_lmod]
            rw [compile_some_eq_thread
              (Mod.to_lmod
                (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)
                rt) entryFn _ Htgt_lmod]
            apply Paco.gpaco7_init (clo := Paco.cpn7 _)
              (gf_mon := gsim_mon)
              (wcom := Paco.cpn7_wcompat _ gsim_mon)
            apply Paco.gpaco7_uclo _ _ _ gsim_mon _ _ bindC_spec
            unfold bindC
            apply bindR.bindR_intro
              (RR := fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
                ret_src.2 = ret_tgt.2)
            · gcofix CIH using
                (Paco.gpaco7_cofix (gf_mon := gsim_mon)
                  (l := helpingOnOffRel (Γ := Γ) (α := α)
                    (β := β) (τ := τ) (mn := mn) (msk := msk) (jobs := jobs)
                    (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
                      ret_src.2 = ret_tgt.2) ctx rt rs)) with rr
              case obg =>
                intro R_src R_tgt RRrel ps pt itr_src itr_tgt Hrel
                rcases Hrel with
                  ⟨hRsrc, hRtgt, hRR, rt1, rs1, p_s, p_t, tl, mtid, stid, ths,
                    st_ctx, reqmap, hps, hpt, hsrc, htgt, Hreqmap,
                    Hlookup, Hst_src, Hst_tgt, Hres⟩
                cases hRsrc
                cases hRtgt
                cases hRR
                cases hps
                cases hpt
                cases hsrc
                cases htgt
                cases Htid :
                    (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                      (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? with
                | none =>
                    -- Coq no-current-thread branch: source scheduler reaches
                    -- the impossible `triggerUB` path immediately.
                    exact helping_onoff_case_no_current
                      (Γ := Γ) (α := α) (β := β) (τ := τ)
                      (mn := mn) (msk := msk) (jobs := jobs)
                      (RR := fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
                        ret_src.2 = ret_tgt.2)
                      (rr := rr) ctx rt rs ps pt rt1 rs1 stid mtid
                      tl ths st_ctx reqmap Htid
                | some itr_s =>
                    rw [List.getElem?_map] at Htid
                    cases Htl : tl[stid]? with
                    | none =>
                        rw [Htl] at Htid
                        simp at Htid
                    | some item =>
                        rcases item with ⟨⟨itr_src0, itr_tgt0⟩, no⟩
                        rw [Htl] at Htid
                        simp at Htid
                        subst itr_src0
                        have Htid_src :
                            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                              (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
                                some itr_s := by
                          rw [List.getElem?_map, Htl]
                          rfl
                        have Htid_tgt :
                            (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
                              (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
                                some itr_tgt0 := by
                          rw [List.getElem?_map, Htl]
                          rfl
                        have Hstid_cur_length : stid < tl.length :=
                          Iris.Std.List.lookup_lt_Some Htl
                        have Hlookup_stid := Hlookup stid itr_s itr_tgt0 no Htl
                        rcases Hlookup_stid with ⟨Hrel, Hextra⟩
                        cases Hrel with
                        | help_rel_ret ret =>
                            -- Coq ordinary-thread return branch.
                            exact helping_onoff_case_ret
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs ps pt rt1 rs1 stid mtid tl ths
                              st_ctx reqmap ret Htid_src Htid_tgt
                        | help_rel_eq _ _ ktr_s ktr_t itr msk' Hsrc_eq Htgt_eq
                            Hmskctx Hnot_ret Hkont =>
                            -- Coq branch `{ (* ctx event *) }`, line 2078.
                            exact helping_onoff_case_ctx_event
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 ktr_s ktr_t itr msk'
                              CIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
                              Hreqmap Htid_src Htid_tgt Hsrc_eq Htgt_eq Hmskctx
                              Hnot_ret Hkont
                        | help_rel_job_loop arg N rid _ _ ktr_s ktr_t Hsrc_eq
                            Htgt_eq Hkont =>
                            -- Coq branch `{ (* 2. InProgress client / 2.1 self job *) }`.
                            exact helping_onoff_case_inprogress_self_job
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 arg N rid ktr_s ktr_t
                              CIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
                              Hreqmap Hextra Htid_src Htid_tgt Hsrc_eq Htgt_eq Hkont
                        | help_rel_helpee_inprogress arg jobarg N rid _ _ ktr_s ktr_t
                            Hsrc_eq Htgt_eq Hkont =>
                            -- Coq branch `{ (* 2. InProgress client / 2.2 being helped *) }`.
                            exact helping_onoff_case_inprogress_being_helped
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 arg jobarg N rid ktr_s ktr_t
                              CIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
                              Hreqmap Hextra Htid_src Htid_tgt Hsrc_eq Htgt_eq Hkont
                        | help_rel_helper_inprogress arg N_helper N_helpee rid
                            _ _ ktr_s ktr_t Hsrc_eq Htgt_eq Hkont =>
                            -- Coq branch `{ (* 4. InProgress helper thread *) }`.
                            exact helping_onoff_case_helper_inprogress
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 arg N_helper N_helpee
                              rid ktr_s ktr_t CIH Hstid_cur_length Hlookup Hst_src
                              Hst_tgt Hres Htl Hreqmap Htid_src Htid_tgt Hsrc_eq
                              Htgt_eq Hkont
                        | help_rel_helpee_done N rid arg _ _ ktr_s ktr_t ret Htgt_eq
                            Hsrc_eq Hkont =>
                            -- Coq branch `{ (* 3. Done client *) }`.
                            have Hrel_done :
                                help_rel (Γ := Γ) (α := α) (β := β)
                                  (τ := τ) (mn := mn) (msk := msk) jobs
                                  itr_s itr_tgt0
                                  (some (Sum.inl (rid,
                                    help_state.Done ret, none))) :=
                              help_rel.help_rel_helpee_done
                                (Γ := Γ) (α := α) (β := β) (τ := τ)
                                (mn := mn) (msk := msk) (jobs := jobs)
                                (N := N) (rid := rid) (arg := arg)
                                (itr_s := itr_s) (itr_t := itr_tgt0)
                                (ktr_s := ktr_s) (ktr_t := ktr_t) (ret := ret)
                                Htgt_eq Hsrc_eq Hkont
                            exact helping_onoff_case_done_client
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 rid ret
                              CIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
                              Hreqmap Htid_src Htid_tgt Hrel_done
                        | help_rel_helpee_pend N reqid arg _ _ k_s k_t Hsrc_eq Htgt_eq
                            Hkont =>
                            -- Coq branch `{ (* 1. pending client *) }`, line 1359.
                            exact helping_onoff_case_pending_client
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 N reqid arg k_s k_t
                              CIH Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
                              Hreqmap Hextra Htid_src Htid_tgt Hsrc_eq Htgt_eq Hkont
                        | help_rel_call _ _ ktr_t ktr_s ctx_call rs_s_call rs_t_call fn arg
                            Hfn Hwf Hsrc_eq Htgt_eq Hkont =>
                            -- Coq branch `{ (* call *) }`, line 2447.
                            exact helping_onoff_case_call
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 ktr_t ktr_s ctx_call
                              rs_s_call rs_t_call
                              fn arg CIH Hstid_cur_length Hlookup Hst_src Hst_tgt
                              Hres Htl Hreqmap Htid_src Htid_tgt Hfn Hwf Hsrc_eq
                              Htgt_eq Hkont
                        | help_rel_inner_spawn _ _ arg ktr_s ktr_t Htgt_eq
                            Hsrc_eq Hkont =>
                            -- Coq branch `{ (* inner spawn *) }`, line 3348.
                            exact helping_onoff_case_inner_spawn
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 arg ktr_s ktr_t CIH
                              Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
                              Hreqmap Htid_src Htid_tgt Htgt_eq Hsrc_eq Hkont
                        | help_rel_join _ _ arg ktr_s ktr_t tid Htgt_eq Hsrc_eq Hkont =>
                            -- Coq branch `{ (* join *) }`, line 3420.
                            exact helping_onoff_case_join
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 arg ktr_s ktr_t tid CIH
                              Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
                              Hreqmap Htid_src Htid_tgt Htgt_eq Hsrc_eq Hkont
                        | help_rel_terminate _ _ ktr_s ktr_t Hsrc_eq Htgt_eq Hkont =>
                            -- Coq branch `{ (* terminate *) }`, line 3519.
                            exact helping_onoff_case_terminate
                              (Γ := Γ) (α := α) (β := β) (τ := τ)
                              (mn := mn) (msk := msk) (jobs := jobs)
                              (rr := rr) ctx rt rs WF WFS ps pt rt1 rs1 tl mtid stid ths
                              st_ctx reqmap itr_s itr_tgt0 ktr_s ktr_t CIH
                              Hstid_cur_length Hlookup Hst_src Hst_tgt Hres Htl
                              Hreqmap Htid_src Htid_tgt Hsrc_eq Htgt_eq Hkont
              case a =>
                -- Coq initial invariant branch: singleton entry thread,
                -- empty request map, and scheduler initial state.
                exact helping_onoff_initial_rel
                  (Γ := Γ) (α := α) (β := β) (τ := τ)
                  (mn := mn) (msk := msk) (jobs := jobs)
                  (RR := fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
                    ret_src.2 = ret_tgt.2)
                  ctx rt rs mskctx bd WF WFS Hctx Hres0
            · intro ret_src ret_tgt SIM
              apply Paco.gpaco7_step (gf_mon := gsim_mon)
              exact _gsim.gsim_ret smj_bot smj_bot ret_src.2 ret_tgt.2 SIM
  · iexact Hauth

end HelpingOnOff

end
end CRIS
