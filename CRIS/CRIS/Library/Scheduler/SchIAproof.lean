/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.SchA
public import CRIS.IrisSystem.Lib.GhostMap
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public import Iris.BI.BigOp.BigSepList
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract-to-concrete scheduler proof

Lean port of `library/scheduler/SchIAproof.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac Agree
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace SchIA

attribute [local instance_reducible] SchA.TidAuth SchA.TidFrag SchA.JoinAuth SchA.JoinFrag Sch.yieldArg

universe g r s

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α] [hcris : crisG Γ «Σ» α β τ]
variable [hsch : schGS Γ «Σ» α]

local instance cMaskPass_msk_scp_true_call (scp : List String)
    {X : Type (g+2)} (ev : callE.{g+1} X) :
    CMaskPass (msk_scp scp msk_true)
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ») X ev) where
  eq := by
    cases ev <;>
      simp [msk_scp, msk_true, SB.msk_default, subevent_call_cris_eq]

abbrev cMaskPass_msk_scp_true_pg_sget
    (scp : List String) (k : key) (h : k.scope ∈ scp) :
    CMaskPass (msk_scp scp msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet k)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, h]
    exact bool_decide_eq_true_2 True True.intro

abbrev cMaskPass_msk_scp_true_pg_sput
    (scp : List String) (k : key) (v : Any.t.{g+1}) (h : k.scope ∈ scp) :
    CMaskPass (msk_scp scp msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut k v)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, h]
    exact bool_decide_eq_true_2 True True.intro

local instance cMaskPass_msk_scp_true_core_choose
    (scp : List String) (X : Type (g+2)) :
    CMaskPass (msk_scp scp msk_true)
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
        (coreE.Choose X)) where
  eq := by
    simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq]

local instance (priority := default + 20) cMaskPass_msk_scp_schA_v_ths_sget :
    CMaskPass (msk_scp SchA.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SchA.v_ths)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, SchA.scopes, SchA.v_ths, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_schA_v_ths_sget_raw :
    CMaskPass (msk_scp SchA.scopes msk_true)
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SGet SchA.v_ths))) :
        crisE.{g+1} «Σ» Any.t.{g+1}) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, SchA.scopes, SchA.v_ths, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_schA_v_tid_sget :
    CMaskPass (msk_scp SchA.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SchA.v_tid)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, SchA.scopes, SchA.v_tid, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_schA_v_tid_sget_raw :
    CMaskPass (msk_scp SchA.scopes msk_true)
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SGet SchA.v_tid))) :
        crisE.{g+1} «Σ» Any.t.{g+1}) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, SchA.scopes, SchA.v_tid, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_schA_v_ths_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_scp SchA.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SchA.v_ths v)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, SchA.scopes, SchA.v_ths, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_schA_v_ths_sput_raw
    (v : Any.t.{g+1}) :
    CMaskPass (msk_scp SchA.scopes msk_true)
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SPut SchA.v_ths v))) :
        crisE.{g+1} «Σ» EventUnit.{g+1}) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, SchA.scopes, SchA.v_ths, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_schA_v_tid_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_scp SchA.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SchA.v_tid v)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, SchA.scopes, SchA.v_tid, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_schA_v_tid_sput_raw
    (v : Any.t.{g+1}) :
    CMaskPass (msk_scp SchA.scopes msk_true)
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SPut SchA.v_tid v))) :
        crisE.{g+1} «Σ» EventUnit.{g+1}) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, SchA.scopes, SchA.v_tid, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance cMaskPass_msk_real_scp_true_call (scp : List String)
    {X : Type (g+2)} (ev : callE.{g+1} X) :
    CMaskPass (msk_real (msk_scp scp msk_true))
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ») X ev) where
  eq := by
    cases ev <;>
      simp [msk_real, msk_scp, msk_true, SB.msk_default, subevent_call_cris_eq]

local instance cMaskPass_msk_real_scp_true_call_raw (scp : List String)
    {X : Type (g+2)} (ev : callE.{g+1} X) :
    CMaskPass (msk_real (msk_scp scp msk_true))
      (sum1.inr1 (sum1.inl1 ev) : crisE.{g+1} «Σ» X) where
  eq := by
    cases ev <;>
      simp [msk_real, msk_scp, msk_true, SB.msk_default]

abbrev cMaskPass_msk_real_scp_true_pg_sget
    (scp : List String) (k : key) (h : k.scope ∈ scp) :
    CMaskPass (msk_real (msk_scp scp msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet k)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq, h]
    exact bool_decide_eq_true_2 True True.intro

abbrev cMaskPass_msk_real_scp_true_pg_sput
    (scp : List String) (k : key) (v : Any.t.{g+1}) (h : k.scope ∈ scp) :
    CMaskPass (msk_real (msk_scp scp msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut k v)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq, h]
    exact bool_decide_eq_true_2 True True.intro

local instance cMaskPass_msk_real_scp_true_core_choose
    (scp : List String) (X : Type (g+2)) :
    CMaskPass (msk_real (msk_scp scp msk_true))
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
        (coreE.Choose X)) where
  eq := by
    simp [msk_real, msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq]

local instance cMaskPass_msk_real_scp_true_core_choose_raw
    (scp : List String) (X : Type (g+2)) :
    CMaskPass (msk_real (msk_scp scp msk_true))
      (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Choose X))) :
        crisE.{g+1} «Σ» X) where
  eq := by
    simp [msk_real, msk_scp, msk_true, SB.msk_default]

local instance (priority := default + 20) cMaskPass_msk_real_scp_schI_v_ths_sget :
    CMaskPass (msk_real (msk_scp SchI.scopes msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SchI.v_ths)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq, SchI.scopes,
      SchI.v_ths, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_real_scp_schI_v_ths_sget_raw :
    CMaskPass (msk_real (msk_scp SchI.scopes msk_true))
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SGet SchI.v_ths))) :
        crisE.{g+1} «Σ» Any.t.{g+1}) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, SchI.scopes, SchI.v_ths, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_real_scp_schI_v_tid_sget :
    CMaskPass (msk_real (msk_scp SchI.scopes msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SchI.v_tid)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq, SchI.scopes,
      SchI.v_tid, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_real_scp_schI_v_tid_sget_raw :
    CMaskPass (msk_real (msk_scp SchI.scopes msk_true))
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SGet SchI.v_tid))) :
        crisE.{g+1} «Σ» Any.t.{g+1}) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, SchI.scopes, SchI.v_tid, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_real_scp_schI_v_ths_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_real (msk_scp SchI.scopes msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SchI.v_ths v)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq, SchI.scopes,
      SchI.v_ths, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_real_scp_schI_v_ths_sput_raw
    (v : Any.t.{g+1}) :
    CMaskPass (msk_real (msk_scp SchI.scopes msk_true))
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SPut SchI.v_ths v))) :
        crisE.{g+1} «Σ» EventUnit.{g+1}) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, SchI.scopes, SchI.v_ths, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_real_scp_schI_v_tid_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_real (msk_scp SchI.scopes msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SchI.v_tid v)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq, SchI.scopes,
      SchI.v_tid, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_real_scp_schI_v_tid_sput_raw
    (v : Any.t.{g+1}) :
    CMaskPass (msk_real (msk_scp SchI.scopes msk_true))
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SPut SchI.v_tid v))) :
        crisE.{g+1} «Σ» EventUnit.{g+1}) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, SchI.scopes, SchI.v_tid, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 10) cProgNormS_bind_msim_sget_src
    {R : Type r} {S : Type s}
    (k : key) (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormS (ITree.bind (msim_sget_src k ktr) h)
      (msim_sget_src k (fun v => ITree.bind (ktr v) h)) where
  eq := by
    unfold msim_sget_src
    rw [itreeS.bind_bind]

private theorem bind_msim_sget_src_eq
    {R : Type r} {S : Type s}
    (k : key) (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    ITree.bind (msim_sget_src k ktr) h =
      msim_sget_src k (fun v => ITree.bind (ktr v) h) := by
  unfold msim_sget_src
  rw [itreeS.bind_bind]

local instance (priority := default + 10) cProgNormT_bind_msim_sget_tgt
    {R : Type r} {S : Type s}
    (k : key) (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormT (ITree.bind (msim_sget_tgt k ktr) h)
      (msim_sget_tgt k (fun v => ITree.bind (ktr v) h)) where
  eq := by
    unfold msim_sget_tgt
    rw [itreeS.bind_bind]

private theorem bind_msim_sget_tgt_eq
    {R : Type r} {S : Type s}
    (k : key) (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    ITree.bind (msim_sget_tgt k ktr) h =
      msim_sget_tgt k (fun v => ITree.bind (ktr v) h) := by
  unfold msim_sget_tgt
  rw [itreeS.bind_bind]

local instance (priority := default + 10) cProgNormS_bind_msim_sput_src
    {R : Type r} {S : Type s}
    (k : key) (v : Any.t.{g+1})
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormS (ITree.bind (msim_sput_src k v ktr) h)
      (msim_sput_src k v (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_sput_src
    rw [itreeS.bind_bind]

private theorem bind_msim_sput_src_eq
    {R : Type r} {S : Type s}
    (k : key) (v : Any.t.{g+1})
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    ITree.bind (msim_sput_src k v ktr) h =
      msim_sput_src k v (fun u => ITree.bind (ktr u) h) := by
  unfold msim_sput_src
  rw [itreeS.bind_bind]

local instance (priority := default + 10) cProgNormT_bind_msim_sput_tgt
    {R : Type r} {S : Type s}
    (k : key) (v : Any.t.{g+1})
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormT (ITree.bind (msim_sput_tgt k v ktr) h)
      (msim_sput_tgt k v (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_sput_tgt
    rw [itreeS.bind_bind]

private theorem bind_msim_sput_tgt_eq
    {R : Type r} {S : Type s}
    (k : key) (v : Any.t.{g+1})
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    ITree.bind (msim_sput_tgt k v ktr) h =
      msim_sput_tgt k v (fun u => ITree.bind (ktr u) h) := by
  unfold msim_sput_tgt
  rw [itreeS.bind_bind]

private theorem sandbox_event_pass
    {E : iEvent.{g+1}} [E -< crisE.{g+1} «Σ»]
    (msk : emask.{g+1} «Σ») {R : Type r} {V : Type (g+2)}
    (ev : E V) (ktr : V → itree (crisE.{g+1} «Σ») R)
    (Hpass :
      (msk V (subevent (E := E) (F := crisE.{g+1} «Σ») V ev) ||
        SB.msk_default V (subevent (E := E) (F := crisE.{g+1} «Σ») V ev)) =
        true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := E) (F := crisE.{g+1} «Σ») V ev) ktr) =
      ITree.bind (trigger (E := E) (F := crisE.{g+1} «Σ») V ev)
        (fun x => SB.sandbox msk (ktr x)) := by
  rw [SBRed.bind]
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  rw [Hpass]
  simp [SBRed.ret, itreeS.bind_vis, itreeS.bind_ret_l]

private theorem sandbox_ag_guarantee_src
    (msk : emask.{g+1} «Σ») {R : Type r} (P : iProp «Σ»)
    (it : itree (crisE.{g+1} «Σ») R) :
    SB.sandbox msk
        (trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
          EventUnit.{g+1} (agE.Guarantee P) ;;;
        it) =
      msim_guarantee_src (P := P) (fun _ => SB.sandbox msk it) := by
  have Hpass :
      (msk EventUnit.{g+1}
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Guarantee P)) ||
        SB.msk_default EventUnit.{g+1}
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Guarantee P))) = true := by
    simp [SB.msk_default, subevent_ag_cris_eq]
  rw [sandbox_event_pass msk (agE.Guarantee P) (fun _ : EventUnit.{g+1} => it)
    Hpass]
  unfold msim_guarantee_src
  rfl

private theorem sandbox_triggerGuarantee_nested_bind_src
    (msk : emask.{g+1} «Σ») {A : Type (g+2)} {R : Type r} (P : iProp «Σ»)
    (body : Unit → itree (crisE.{g+1} «Σ») A)
    (ktr : A → itree (crisE.{g+1} «Σ») R) :
    SB.sandbox msk
        (x <- (u <- SModTr.triggerGuarantee («Σ» := «Σ») P ;; body u) ;;
        ktr x) =
      msim_guarantee_src (P := P)
        (fun _ : EventUnit.{g+1} =>
          SB.sandbox msk (x <- body () ;; ktr x)) := by
  unfold SModTr.triggerGuarantee
  rw [itreeS.bind_bind, itreeS.bind_bind]
  simp [itreeS.bind_ret_l]
  exact sandbox_ag_guarantee_src msk P (x <- body () ;; ktr x)

private theorem bind_msim_guarantee_src_eq
    {R : Type r} {S : Type s} (P : iProp «Σ»)
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    (x <- msim_guarantee_src (P := P) ktr ;; h x) =
      msim_guarantee_src (P := P) (fun u => x <- ktr u ;; h x) := by
  unfold msim_guarantee_src
  rw [itreeS.bind_bind]

private theorem bind_sandbox_triggerGuarantee_nested_bind_src
    (msk : emask.{g+1} «Σ») {A : Type (g+2)} {R : Type r} {S : Type s}
    (P : iProp «Σ») (body : Unit → itree (crisE.{g+1} «Σ») A)
    (ktr : A → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    (x <- SB.sandbox msk
        (y <- (u <- SModTr.triggerGuarantee («Σ» := «Σ») P ;; body u) ;;
        ktr y) ;;
      h x) =
      msim_guarantee_src (P := P)
        (fun _ : EventUnit.{g+1} =>
          x <- SB.sandbox msk (y <- body () ;; ktr y) ;;
          h x) := by
  rw [sandbox_triggerGuarantee_nested_bind_src]
  rw [bind_msim_guarantee_src_eq]

private theorem bind_sandbox_ag_guarantee_src
    (msk : emask.{g+1} «Σ») {R : Type r} {S : Type s} (P : iProp «Σ»)
    (it : itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    (x <- SB.sandbox msk
        (trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
          EventUnit.{g+1} (agE.Guarantee P) ;;;
        it) ;;
      h x) =
      msim_guarantee_src (P := P)
        (fun _ : EventUnit.{g+1} => x <- SB.sandbox msk it ;; h x) := by
  rw [sandbox_ag_guarantee_src]
  rw [bind_msim_guarantee_src_eq]

abbrev ThreadEntry : Type (g+2) :=
  (Nat × Option (SAny.t.{g} × SAny.t.{g})) × SchPost.{g} α

def srcThread (e : ThreadEntry (α := α)) : Nat × Option SAny.t.{g} :=
  (e.1.1, e.1.2.map Prod.fst)

def tgtThread (e : ThreadEntry (α := α)) : Nat × Option SAny.t.{g} :=
  (e.1.1, e.1.2.map Prod.snd)

@[instance_reducible] def srcThreadPool (ths : List (ThreadEntry (α := α))) : thpool.{g} :=
  ths.map (srcThread (α := α))

@[instance_reducible] def tgtThreadPool (ths : List (ThreadEntry (α := α))) : thpool.{g} :=
  ths.map (tgtThread (α := α))

@[instance_reducible] def joinAuthMap (ths : List (ThreadEntry (α := α))) :
    GMap Nat (Agree (SchPost.{g} α)) :=
  FinMap.list_to_map
    (List.imap (fun i e => (i, Agree.toAgree e.2)) ths)

@[instance_reducible] def tidAuthMap (ths : List (ThreadEntry (α := α))) : GMap Nat Nat :=
  FinMap.list_to_map
    (List.imap (fun i e => (i, e.1.1)) ths)

private theorem joinAuthMap_lookup_length_none
    (ths : List (ThreadEntry (α := α))) :
    PartialMap.get? (joinAuthMap (α := α) ths) ths.length = none := by
  cases hlookup : PartialMap.get? (joinAuthMap (α := α) ths) ths.length with
  | none => rfl
  | some postA =>
      have hmem :
          (ths.length, postA) ∈
            List.imap (fun i e => (i, Agree.toAgree e.2)) ths := by
        unfold joinAuthMap at hlookup
        exact elem_of_list_to_map_1 (M := GMap Nat) hlookup
      simp [Iris.Std.List.imap, List.mem_mapIdx] at hmem

private theorem tidAuthMap_lookup_length_none
    (ths : List (ThreadEntry (α := α))) :
    PartialMap.get? (tidAuthMap (α := α) ths) ths.length = none := by
  cases hlookup : PartialMap.get? (tidAuthMap (α := α) ths) ths.length with
  | none => rfl
  | some stid =>
      have hmem :
          (ths.length, stid) ∈ List.imap (fun i e => (i, e.1.1)) ths := by
        unfold tidAuthMap at hlookup
        exact elem_of_list_to_map_1 (M := GMap Nat) hlookup
      simp [Iris.Std.List.imap, List.mem_mapIdx] at hmem

private theorem joinAuth_alloc_BI
    (ths : List (ThreadEntry (α := α))) (postS : SchPost.{g} α) :
    SchA.JoinAuth (Γ := Γ) («Σ» := «Σ») (α := α) (joinAuthMap (α := α) ths) ⊢
      iprop(|==> (SchA.JoinAuth (Γ := Γ) («Σ» := «Σ») (α := α)
          (PartialMap.insert (joinAuthMap (α := α) ths) ths.length
            (Agree.toAgree postS)) ∗
        SchA.JoinFrag (Γ := Γ) («Σ» := «Σ») (α := α) (1 : Qp)
          ths.length postS)) := by
  unfold SchA.JoinAuth SchA.JoinFrag
  let γ := (inferInstance : schGS Γ «Σ» α).join_name
  have hupd := own_update («Σ» := «Σ») γ
    (GMapView.alloc
      (m := joinAuthMap (α := α) ths)
      (k := ths.length)
      (dq := Discrete.DFrac.own (1 : Qp))
      (v := Agree.toAgree postS)
      (joinAuthMap_lookup_length_none (α := α) ths)
      Discrete.DFrac.valid_own_one
      Iris.Agree.toAgree_valid)
  rw [own_op γ
    (GMapView.auth (F := Qp) (Discrete.DFrac.own (1 : Qp))
      (PartialMap.insert (joinAuthMap (α := α) ths) ths.length
        (Agree.toAgree postS)))
    (GMapView.frag (F := Qp) ths.length (Discrete.DFrac.own (1 : Qp))
      (Agree.toAgree postS))] at hupd
  exact hupd

private theorem tidAuth_alloc_BI
    (ths : List (ThreadEntry (α := α))) (stid : Nat) :
    SchA.TidAuth (Γ := Γ) («Σ» := «Σ») (α := α) (tidAuthMap (α := α) ths) ⊢
      iprop(|==> (SchA.TidAuth (Γ := Γ) («Σ» := «Σ») (α := α)
          (PartialMap.insert (tidAuthMap (α := α) ths) ths.length stid) ∗
        SchA.TidFrag (Γ := Γ) («Σ» := «Σ») (α := α) ths.length stid)) := by
  unfold SchA.TidAuth SchA.TidFrag
  let γ := (inferInstance : schGS Γ «Σ» α).tid_name
  let auth0 : GMapView.GMapViewUR Qp Nat (Agree Nat) :=
    GMapView.auth (F := Qp) (Discrete.DFrac.own (1 : Qp))
      (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) (tidAuthMap (α := α) ths))
  let auth1 : GMapView.GMapViewUR Qp Nat (Agree Nat) :=
    GMapView.auth (F := Qp) (Discrete.DFrac.own (1 : Qp))
      (PartialMap.insert
        (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) (tidAuthMap (α := α) ths))
        ths.length (Agree.toAgree stid))
  let frag1 : GMapView.GMapViewUR Qp Nat (Agree Nat) :=
    GMapView.frag (F := Qp) ths.length (Discrete.DFrac.own (1 : Qp))
      (Agree.toAgree stid)
  have hfresh :
      PartialMap.get?
          (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) (tidAuthMap (α := α) ths))
          ths.length = none := by
    rw [lookup_fmap]
    rw [tidAuthMap_lookup_length_none (α := α) ths]
    rfl
  have halloc : auth0 ~~>₀ auth1 • frag1 := by
    dsimp [auth0, auth1, frag1]
    exact GMapView.alloc
      (m := Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) (tidAuthMap (α := α) ths))
      (k := ths.length)
      (dq := Discrete.DFrac.own (1 : Qp))
      (v := Agree.toAgree stid)
      hfresh
      Discrete.DFrac.valid_own_one
      Iris.Agree.toAgree_valid
  have hallocLift : (ULift.up auth0 : newtidRA.{g}) ~~>₀
      (ULift.up (auth1 • frag1) : newtidRA.{g}) := by
    intro mz hvalid
    cases mz with
    | none =>
        change ✓ (auth1 • frag1)
        exact halloc none hvalid
    | some z =>
        change ✓ ((auth1 • frag1) • z.down)
        exact halloc (some z.down) hvalid
  have hupd := own_update («Σ» := «Σ») γ
    hallocLift
  rw [show
      Iris.Std.PartialMap.map (Agree.toAgree (α := Nat))
          (PartialMap.insert (tidAuthMap (α := α) ths) ths.length stid) =
        PartialMap.insert
          (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) (tidAuthMap (α := α) ths))
          ths.length (Agree.toAgree stid) from
      GMapHelpers.map_insert]
  change own γ (ULift.up auth0 : newtidRA.{g}) ⊢
      iprop(|==> own γ
        ((ULift.up auth1 : newtidRA.{g}) • (ULift.up frag1 : newtidRA.{g}))) at hupd
  rw [own_op γ
    (ULift.up auth1 : newtidRA.{g})
    (ULift.up frag1 : newtidRA.{g})] at hupd
  dsimp [auth0, auth1, frag1] at hupd
  exact hupd

private theorem tidAuthMap_lookup_some
    (ths : List (ThreadEntry (α := α))) {mtid stid : Nat} :
    PartialMap.get? (tidAuthMap (α := α) ths) mtid = some stid →
      ∃ ro : Option (SAny.t.{g} × SAny.t.{g}), ∃ postS : SchPost.{g} α,
        ths[mtid]? = some ((stid, ro), postS) := by
  intro hlookup
  have hmem :
      (mtid, stid) ∈ List.imap (fun i e => (i, e.1.1)) ths := by
    unfold tidAuthMap at hlookup
    exact elem_of_list_to_map_1 (M := GMap Nat) hlookup
  simp [Iris.Std.List.imap, List.mem_mapIdx] at hmem
  obtain ⟨hi, hstid⟩ := hmem
  refine ⟨(ths[mtid]).1.2, (ths[mtid]).2, ?_⟩
  rw [List.getElem?_eq_getElem hi]
  cases hentry : ths[mtid] with
  | mk p post =>
      cases p with
      | mk stid' ro =>
          simpa [hentry] using hstid

private theorem tidAuthMap_lookup_of_valid
    (ths : List (ThreadEntry (α := α))) (mtid stid : Nat)
    (hvalid :
      ✓ ((ULift.up
            (GMapView.auth (F := Qp) (Discrete.DFrac.own (1 : Qp))
              (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat))
                (tidAuthMap (α := α) ths))) : newtidRA.{g}) •
          (ULift.up
            (GMapView.frag (F := Qp) mtid (Discrete.DFrac.own (1 : Qp))
              (Agree.toAgree stid)) : newtidRA.{g}))) :
    PartialMap.get? (tidAuthMap (α := α) ths) mtid = some stid := by
  change ✓ ((GMapView.auth (F := Qp) (Discrete.DFrac.own (1 : Qp))
          (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat))
            (tidAuthMap (α := α) ths)) :
        GMapView.GMapViewUR Qp Nat (Agree Nat)) •
      GMapView.frag (F := Qp) mtid (Discrete.DFrac.own (1 : Qp))
        (Agree.toAgree stid)) at hvalid
  obtain ⟨av', _hdp, _hdq, Hav', _hv', Hincl⟩ :=
    GMapView.both_dfrac_valid_discrete_total
      (Discrete.DFrac.own (1 : Qp))
      (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat))
        (tidAuthMap (α := α) ths))
      mtid (Discrete.DFrac.own (1 : Qp)) (Agree.toAgree stid) hvalid
  rw [lookup_fmap] at Hav'
  cases hm : PartialMap.get? (tidAuthMap (α := α) ths) mtid with
  | none =>
      rw [hm] at Hav'
      cases Hav'
  | some stid' =>
      rw [hm] at Hav'
      injection Hav' with hav
      have hstid : stid = stid' :=
        Agree.toAgree_included_L (by simpa [hav] using Hincl)
      rw [hstid]

private theorem joinAuthMap_lookup_some
    (ths : List (ThreadEntry (α := α))) {mtid : Nat}
    {postA : Agree (SchPost.{g} α)} :
    PartialMap.get? (joinAuthMap (α := α) ths) mtid = some postA →
      ∃ stid : Nat, ∃ ro : Option (SAny.t.{g} × SAny.t.{g}),
        ∃ postS : SchPost.{g} α,
          ths[mtid]? = some ((stid, ro), postS) ∧
            postA = Agree.toAgree postS := by
  intro hlookup
  have hmem :
      (mtid, postA) ∈ List.imap (fun i e => (i, Agree.toAgree e.2)) ths := by
    unfold joinAuthMap at hlookup
    exact elem_of_list_to_map_1 (M := GMap Nat) hlookup
  simp [Iris.Std.List.imap, List.mem_mapIdx] at hmem
  obtain ⟨hi, hpost⟩ := hmem
  refine ⟨(ths[mtid]).1.1, (ths[mtid]).1.2, (ths[mtid]).2, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hi]
  · exact hpost.symm

private theorem Join_Auth_Join_lookup
    (m : GMap Nat (Agree (SchPost.{g} α))) (mtid : Nat) (dq : Qp)
    (postS : SchPost.{g} α) :
    iprop(SchA.JoinAuth (Γ := Γ) («Σ» := «Σ») (α := α) m ∗
      SchA.JoinFrag (Γ := Γ) («Σ» := «Σ») (α := α) dq mtid postS) ⊢
    iprop(⌜∃ postA : Agree (SchPost.{g} α),
      PartialMap.get? m mtid = some postA⌝ : iProp «Σ») := by
  unfold SchA.JoinAuth SchA.JoinFrag
  let γ := (inferInstance : schGS Γ «Σ» α).join_name
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (GMapView.auth (F := Qp) (Discrete.DFrac.own (1 : Qp)) m : joinRA α)
      (GMapView.frag (F := Qp) mtid (Discrete.DFrac.own dq)
        (Agree.toAgree postS) : joinRA α)) ?_
  apply pure_mono
  intro hv
  obtain ⟨postA, _hdp, _hdq, hlookup, _hpostAValid, _hincl⟩ :=
    GMapView.both_dfrac_valid_discrete_total
      (Discrete.DFrac.own (1 : Qp)) m mtid
      (Discrete.DFrac.own dq) (Agree.toAgree postS) hv
  exact ⟨postA, hlookup⟩

private theorem Join_Frag_Frag_valid
    (dq₁ dq₂ : Qp) (mtid : Nat) (post₁ post₂ : SchPost.{g} α) :
    iprop(SchA.JoinFrag (Γ := Γ) («Σ» := «Σ») (α := α) dq₁ mtid post₁ ∗
      SchA.JoinFrag (Γ := Γ) («Σ» := «Σ») (α := α) dq₂ mtid post₂) ⊢
    iprop(⌜✓ ((Discrete.DFrac.own dq₁ : DFrac Qp) • Discrete.DFrac.own dq₂) ∧
      post₁ = post₂⌝ : iProp «Σ») := by
  unfold SchA.JoinFrag
  let γ := (inferInstance : schGS Γ «Σ» α).join_name
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ
      (GMapView.frag (F := Qp) mtid (Discrete.DFrac.own dq₁)
        (Agree.toAgree post₁) : joinRA α)
      (GMapView.frag (F := Qp) mtid (Discrete.DFrac.own dq₂)
        (Agree.toAgree post₂) : joinRA α)) ?_
  apply pure_mono
  intro hv
  rw [GMapView.frag_op_valid] at hv
  exact ⟨hv.1, Agree.toAgree_op_valid_L.mp hv.2⟩

private theorem srcThreadPool_set_done
    (ths : List (ThreadEntry (α := α))) {tid stid : Nat}
    {ro : Option (SAny.t.{g} × SAny.t.{g})} {post : SchPost.{g} α}
    (hlookup : ths[tid]? = some ((stid, ro), post))
    (svret sret : SAny.t.{g}) :
    srcThreadPool (α := α) (ths.set tid ((stid, some (svret, sret)), post)) =
      (srcThreadPool (α := α) ths).set tid (stid, some svret) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i = tid
  · subst i
    have hlt : tid < ths.length := Iris.Std.List.lookup_lt_Some hlookup
    simp [srcThreadPool, srcThread, List.getElem?_set_self hlt]
  · simp [srcThreadPool, srcThread, List.getElem?_set, hi]

private theorem tgtThreadPool_set_done
    (ths : List (ThreadEntry (α := α))) {tid stid : Nat}
    {ro : Option (SAny.t.{g} × SAny.t.{g})} {post : SchPost.{g} α}
    (hlookup : ths[tid]? = some ((stid, ro), post))
    (svret sret : SAny.t.{g}) :
    tgtThreadPool (α := α) (ths.set tid ((stid, some (svret, sret)), post)) =
      (tgtThreadPool (α := α) ths).set tid (stid, some sret) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i = tid
  · subst i
    have hlt : tid < ths.length := Iris.Std.List.lookup_lt_Some hlookup
    simp [tgtThreadPool, tgtThread, List.getElem?_set_self hlt]
  · simp [tgtThreadPool, tgtThread, List.getElem?_set, hi]

private theorem joinAuthMap_set_done
    (ths : List (ThreadEntry (α := α))) {tid stid : Nat}
    {ro : Option (SAny.t.{g} × SAny.t.{g})} {post : SchPost.{g} α}
    (hlookup : ths[tid]? = some ((stid, ro), post))
    (svret sret : SAny.t.{g}) :
    joinAuthMap (α := α) (ths.set tid ((stid, some (svret, sret)), post)) =
      joinAuthMap (α := α) ths := by
  unfold joinAuthMap
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases hi : i = tid
  · subst i
    have hlt : tid < ths.length := Iris.Std.List.lookup_lt_Some hlookup
    simp only [Iris.Std.List.imap, List.getElem?_mapIdx, List.getElem?_set_self hlt,
      hlookup]
    rfl
  · have hne : tid ≠ i := fun h => hi h.symm
    simp [Iris.Std.List.imap, List.getElem?_set, hi, hne]

private theorem tidAuthMap_set_done
    (ths : List (ThreadEntry (α := α))) {tid stid : Nat}
    {ro : Option (SAny.t.{g} × SAny.t.{g})} {post : SchPost.{g} α}
    (hlookup : ths[tid]? = some ((stid, ro), post))
    (svret sret : SAny.t.{g}) :
    tidAuthMap (α := α) (ths.set tid ((stid, some (svret, sret)), post)) =
      tidAuthMap (α := α) ths := by
  unfold tidAuthMap
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases hi : i = tid
  · subst i
    have hlt : tid < ths.length := Iris.Std.List.lookup_lt_Some hlookup
    simp only [Iris.Std.List.imap, List.getElem?_mapIdx, List.getElem?_set_self hlt,
      hlookup]
    rfl
  · have hne : tid ≠ i := fun h => hi h.symm
    simp [Iris.Std.List.imap, List.getElem?_set, hi, hne]

private theorem stidList_set_done
    (ths : List (ThreadEntry (α := α))) {tid stid : Nat}
    {ro : Option (SAny.t.{g} × SAny.t.{g})} {post : SchPost.{g} α}
    (hlookup : ths[tid]? = some ((stid, ro), post))
    (svret sret : SAny.t.{g}) :
    (ths.set tid ((stid, some (svret, sret)), post)).map (fun e => e.1.1) =
      ths.map (fun e => e.1.1) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i = tid
  · subst i
    have hlt : tid < ths.length := Iris.Std.List.lookup_lt_Some hlookup
    simp only [List.getElem?_map, List.getElem?_set_self hlt, hlookup]
    rfl
  · have hne : tid ≠ i := fun h => hi h.symm
    simp [List.getElem?_set, hi, hne]

private theorem stidList_lookup_some
    (ths : List (ThreadEntry (α := α))) {tid stid : Nat}
    (hlookup : (List.map (fun e : ThreadEntry (α := α) => e.1.1) ths)[tid]? =
      some stid) :
    ∃ ro : Option (SAny.t.{g} × SAny.t.{g}), ∃ post : SchPost.{g} α,
      ths[tid]? = some ((stid, ro), post) := by
  cases hentry : ths[tid]? with
  | none =>
      simp [List.getElem?_map, hentry] at hlookup
  | some e =>
      rcases e with ⟨⟨stid', ro⟩, post⟩
      simp [List.getElem?_map, hentry] at hlookup
      subst stid'
      exact ⟨ro, post, rfl⟩

private theorem list_set_eq_self_of_getElem?_eq_some {A : Type _}
    (l : List A) (i : Nat) (x : A) (h : l[i]? = some x) :
    l.set i x = l := by
  induction l generalizing i with
  | nil =>
      cases i <;> simp at h
  | cons y ys IH =>
      cases i with
      | zero =>
          simp at h
          cases h
          simp [List.set]
      | succ i =>
          simp [List.set]
          exact IH i (by simpa using h)

private theorem srcThreadPool_snoc
    (ths : List (ThreadEntry (α := α))) (stid : Nat) (post : SchPost.{g} α) :
    srcThreadPool (α := α) (ths ++ [((stid, none), post)]) =
      srcThreadPool (α := α) ths ++ [(stid, none)] := by
  simp [srcThreadPool, srcThread]

private theorem tgtThreadPool_snoc
    (ths : List (ThreadEntry (α := α))) (stid : Nat) (post : SchPost.{g} α) :
    tgtThreadPool (α := α) (ths ++ [((stid, none), post)]) =
      tgtThreadPool (α := α) ths ++ [(stid, none)] := by
  simp [tgtThreadPool, tgtThread]

private theorem list_to_map_snoc_fresh_gmap
    {V : Type u} (l : List (Nat × V)) (k : Nat) (v : V)
    (hfresh : ∀ x, (k, x) ∉ l) :
    (FinMap.list_to_map (l ++ [(k, v)]) : GMap Nat V) =
      PartialMap.insert (FinMap.list_to_map l : GMap Nat V) k v := by
  induction l with
  | nil =>
      simp only [List.nil_append]
      rw [Iris.Std.list_to_map_cons]
  | cons h t ih =>
      rcases h with ⟨i, x⟩
      have hne : i ≠ k := by
        intro hEq
        exact hfresh x (by simp [hEq])
      rw [List.cons_append]
      rw [Iris.Std.list_to_map_cons]
      rw [Iris.Std.list_to_map_cons]
      rw [ih (by
        intro y hy
        exact hfresh y (by simp [hy]))]
      apply Std.ExtTreeMap.ext_getElem?_iff.mpr
      exact Iris.Std.insert_commute (M := GMap Nat) (K := Nat) (V := V)
        (m := FinMap.list_to_map t) (i := k) (j := i) (x := v) (y := x)
        (by
          intro h
          exact hne h.symm)

private theorem joinAuthMap_snoc
    (ths : List (ThreadEntry (α := α))) (stid : Nat) (post : SchPost.{g} α) :
    joinAuthMap (α := α) (ths ++ [((stid, none), post)]) =
      PartialMap.insert (joinAuthMap (α := α) ths) ths.length (Agree.toAgree post) := by
  unfold joinAuthMap
  simp [Iris.Std.List.imap]
  apply list_to_map_snoc_fresh_gmap
  intro postA hmem
  simp [List.mem_mapIdx] at hmem

private theorem tidAuthMap_snoc
    (ths : List (ThreadEntry (α := α))) (stid : Nat) (post : SchPost.{g} α) :
    tidAuthMap (α := α) (ths ++ [((stid, none), post)]) =
      PartialMap.insert (tidAuthMap (α := α) ths) ths.length stid := by
  unfold tidAuthMap
  simp [Iris.Std.List.imap]
  apply list_to_map_snoc_fresh_gmap
  intro stid' hmem
  simp [List.mem_mapIdx] at hmem

def retEntry (i : Nat) (e : ThreadEntry (α := α)) : iProp «Σ» :=
  match e.1.2 with
  | none => iprop(True)
  | some rv =>
      iprop(
        SchA.JoinFrag (Γ := Γ) («Σ» := «Σ») (α := α) ((3 : Qp) / 4) i e.2 ∗
            interp_cond («Σ» := «Σ») (α := α) (β := β) (e.2 rv.1 rv.2) ∨
          SchA.JoinFrag (Γ := Γ) («Σ» := «Σ») (α := α) (1 : Qp) i e.2)

def yieldEntry (tidCur : Nat) (i : Nat) (stid : Nat) : iProp «Σ» :=
  letI : concGS «Σ» := crisG_conc (Γ := Γ) (α := α) (β := β) (τ := τ)
  if i = tidCur then emp else YieldToken («Σ» := «Σ») stid

private theorem yieldEntries_rotate
    (stids : List Nat) {tidCur tidNext stidCur stidNext : Nat}
    (hcur : stids[tidCur]? = some stidCur)
    (hnext : stids[tidNext]? = some stidNext) :
    iprop(YieldToken («Σ» := «Σ») stidCur ∗
        ([∗list] i ↦ stid ∈ stids,
          yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) tidCur i stid)) ⊢
      iprop(YieldToken («Σ» := «Σ») stidNext ∗
        ([∗list] i ↦ stid ∈ stids,
          yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) tidNext i stid)) := by
  iintro H
  icases H with ⟨YCur, Ys⟩
  by_cases hsame : tidCur = tidNext
  · subst tidNext
    rw [hcur] at hnext
    injection hnext with hstid
    subst stidNext
    isplitl [YCur]
    · iexact YCur
    · iexact Ys
  · have hnext_ne : tidNext ≠ tidCur := by
      intro h
      exact hsame h.symm
    ihave HnextAcc :
        iprop(yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) tidCur tidNext stidNext ∗
          ([∗list] k ↦ z ∈ stids,
            if k = tidNext then emp else
              yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) tidCur k z)) $$ [Ys]
    · iapply (BigSepL.bigSepL_delete_cond
          (Φ := fun k z =>
            yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) tidCur k z) hnext).1
      iexact Ys
    icases HnextAcc with ⟨YNext, YsRest⟩
    ieval (simp [yieldEntry, hnext_ne]) in YNext
    isplitl [YNext]
    · iexact YNext
    · rw [equiv_iff.mpr (BigSepL.bigSepL_delete_cond
          (Φ := fun k z =>
            yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) tidNext k z) hcur)]
      isplitl [YCur]
      · unfold yieldEntry
        simp [hsame]
        iexact YCur
      · rw [BigSepL.bigSepL_eq (l := stids)
          (Φ := fun k z =>
            if k = tidCur then emp else
              yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) tidNext k z)
          (Ψ := fun k z =>
            if k = tidNext then emp else
              yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) tidCur k z)
          (by
            intro k z _hlookup
            by_cases hkcur : k = tidCur
            · subst k
              simp [yieldEntry, hsame]
            · by_cases hknext : k = tidNext
              · subst k
                simp [yieldEntry, hnext_ne]
              · simp [yieldEntry, hkcur, hknext])]
        iexact YsRest

@[rocq_alias SchIA.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(
    ∃ ths : List (ThreadEntry (α := α)), ∃ tid_cur : Nat, ∃ stid_cur : Nat,
      @points_to_src «Σ» STATE SchA.v_ths
          (Any.upcast (T := thpool.{g}) (srcThreadPool (α := α) ths)) ∗
      @points_to_src «Σ» STATE SchA.v_tid
          (Any.upcast (T := SchNat.{g}) (ULift.up tid_cur)) ∗
      @points_to_tgt «Σ» STATE SchI.v_ths
          (Any.upcast (T := thpool.{g}) (tgtThreadPool (α := α) ths)) ∗
      @points_to_tgt «Σ» STATE SchI.v_tid
          (Any.upcast (T := SchNat.{g}) (ULift.up tid_cur)) ∗
      ⌜∃ ro_cur : Option (SAny.t.{g} × SAny.t.{g}), ∃ post_cur : SchPost.{g} α,
          ths[tid_cur]? = some ((stid_cur, ro_cur), post_cur)⌝ ∗
      SchA.JoinAuth (Γ := Γ) («Σ» := «Σ») (α := α) (joinAuthMap (α := α) ths) ∗
      SchA.TidAuth (Γ := Γ) («Σ» := «Σ») (α := α) (tidAuthMap (α := α) ths) ∗
      ([∗list] i ↦ e ∈ ths, retEntry (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) i e) ∗
      ([∗list] i ↦ stid ∈ ths.map (fun e => e.1.1),
        yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          tid_cur i stid))

abbrev SchAMod (sp_user sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  letI : concGS «Σ» := crisG_conc (Γ := Γ) (α := α) (β := β) (τ := τ)
  SchA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_user sp

abbrev SchIMod : Mod.t.{g+1} «Σ» :=
  letI : concGS «Σ» := crisG_conc (Γ := Γ) (α := α) (β := β) (τ := τ)
  SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)

variable (sp sp_user : specmap.{g+1} «Σ»)

set_option maxHeartbeats 1600000 in
@[rocq_alias SchIA.simF_inner_spawn]
theorem simF_inner_spawn [STATE : stateGS «Σ»]
    (SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        sp_user (⊤ : CoPset) ⊆ sp)
    (FunInSp : sp_user ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (SchAMod (Γ := Γ) (α := α) (β := β) (τ := τ) sp_user sp)
      (SchIMod (Γ := Γ) (α := α) (β := β) (τ := τ))
      (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) STATE)
      (fname.funid (fn_name SchHdr._spawn.{g})) := by
  let ftSchI : fbody.{g+1} «Σ» :=
    SB.sandbox_body
      (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (msk_real (msk_scp SchI.scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») SchHdr._spawn.{g}
            (SchI.inner_spawn («Σ» := «Σ»)))))
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  simp [SchAMod, SchA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    SchA.smod, SchA.fnsems, sandbox_fnsemmap_lookup,
    cStart_lookup_extTreeMap_map, PartialMap.get?] at Hfs
  cases Hfs
  iexists ftSchI
  isplitl []
  · ipure_intro
    rw [sandbox_fnsemmap_lookup]
    simp [ftSchI, SchIMod, SchI.t, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, SchI.smod, cStart_lookup_extTreeMap_map]
    refine ⟨_, _, _, ?_, rfl⟩
    unfold SchI.fnsems
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_singleton]
  · dsimp only [ftSchI]
    letI cOptionNormEmpty (key : fname) :
        COptionNorm (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1) key) none :=
      ⟨by
        change PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»)) key = none
        exact Iris.Std.lookup_empty⟩
    _cStart_fun_body
    rename_i arg
    irename: (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) STATE) => HIST
    cStepS
    iintro %q
    cases q
    cStepsS
    iintro %varg
    cStepsS
    iintro ASM
    iunfold SchA.inner_spawn_spec, fspec_mk in ASM
    icases ASM with ⟨%stid, %pre, %postS, %fvarg, %farg, %fn, %mtid,
      Harg, Spawn, W, Tid, Pre, JoinFrag⟩
    icases Harg with %harg
    rcases harg with ⟨hvarg, harg⟩
    rw [hvarg, harg]
    unfold SchA.inner_spawn SchI.inner_spawn
    cStepsS
    cStepsT
    iunfold SchA.fn_spawnable in Spawn
    icases Spawn with ⟨%fsp, Hfind, SpawnBody⟩
    icases Hfind with %Hfind
    have Hfind_sp :
        PartialMap.get? sp.1
          (fname.funid (fn_name (fnsig fn (fntyp SAny.t.{g} SAny.t.{g})))) =
      some fsp := by
      simpa [fnsig, fn_name] using
        FunInSp.1 (fname.funid fn) fsp Hfind
    let schedFSpec : fspec.{g+1} «Σ» :=
      SchA.fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (hsub := hsub) (hcris := hcris) (hsch := hsch)
        (⊤ : CoPset)
        (fspec_mk («meta» := SchUnit.{g})
          (fun _ varg arg =>
            iprop(∃ svarg : SAny.t.{g}, ∃ sarg : SAny.t.{g},
              ⌜varg = (svarg↑) ∧ arg = (sarg↑)⌝ ∗ pre svarg sarg))
          (fun _ vret ret =>
            iprop(∃ svret : SAny.t.{g}, ∃ sret : SAny.t.{g},
              ⌜vret = (svret↑) ∧ ret = (sret↑)⌝ ∗
                interp_cond («Σ» := «Σ») (α := α) (β := β)
                  (postS svret sret))))
    let xmeta : schedFSpec.«meta» :=
      ((stid, mtid), (ULift.up () : SchUnit.{g}))
    iunfold SchA.fspec_spawnable, fspec_imply in SpawnBody
    ihave SpawnSpec := SpawnBody $$ %(schedFSpec.precond xmeta)
      %(schedFSpec.postcond xmeta)
    ihave SpawnSpecRel : iprop(∀ varg arg,
        schedFSpec.precond xmeta varg arg o==∗
          ∃ P0 Q0 : Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»,
            ⌜fsp P0 Q0⌝ ∧ P0 varg arg ∗
              ∀ vret ret, Q0 vret ret o==∗
                schedFSpec.postcond xmeta vret ret) $$ [SpawnSpec]
    · iapply SpawnSpec
      ipure_intro
      exact fspec_to_rel_satisfy schedFSpec xmeta
    ihave SPre : schedFSpec.precond xmeta (fvarg↑) (farg↑) $$ [W Tid Pre]
    · unfold schedFSpec xmeta SchA.fspec_sch fspec_winv
      isplitl [W]
      · iexact W
      · isplitl [Tid]
        · iexact Tid
        · iexists fvarg
          iexists farg
          isplitl []
          · ipure_intro
            constructor <;> rfl
          · iexact Pre
    ihave Hupd : iprop(o=> ∃ P0 Q0 : Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»,
        ⌜fsp P0 Q0⌝ ∧ P0 (fvarg↑) (farg↑) ∗
          ∀ vret ret, Q0 vret ret o==∗
            schedFSpec.postcond xmeta vret ret) $$ [SpawnSpecRel SPre]
    · iapply SpawnSpecRel $$ %(fvarg↑) %(farg↑)
      iexact SPre
    imod Hupd with ⟨%P0, %Q0, Hfsp, Pre0, Post0⟩
    icases Hfsp with %Hfsp
    rw [Hfind_sp]
    simp [PartialMap.get?]
    cStepsT
    cForceS (FSpec_mk P0 Q0 Hfsp)
    cForceS (farg↑)
    cForceS
    isplitl [Pre0]
    · iexact Pre0
    · cStepsS
      _wrewrite_t (apply CProgNormT.eq)
      cCall [HIST] as (ret) HIST
      cStepS
      iintro %vret
      cStepsS
      iintro ASM
      imod Post0 $$ ASM with HPost
      ieval (dsimp [schedFSpec, xmeta, SchA.fspec_sch, fspec_winv]) in HPost
      icases HPost with ⟨W2, Tid2, HRet⟩
      iunfold SchA.Tid in Tid2
      icases Tid2 with ⟨TidF, ⟨HTID, HYIELD⟩⟩
      icases HRet with ⟨%svret, %sret, HPureRet, Q⟩
      icases HPureRet with %hret
      rcases hret with ⟨hvret, hret⟩
      rw [hvret, hret]
      iunfold Ist in HIST
      icases HIST with ⟨%ths, %tid_cur, %stid_cur, THSS, TIDS, THST, TIDT,
        HPureIst, JoinA, TidA, «RET», Ys⟩
      icases HPureIst with %hIst
      rcases hIst with ⟨ro_cur, post_cur, Hmtid⟩
      cNormS
      cNormT
      iapply wsim_sget_src
      isplitl [THSS]
      · iexact THSS
      · iintro THSS
        simp only [Any.upcast_downcast]
        cNormT
        cStepsT
        iexists (Any.upcast (T := thpool.{g}) (tgtThreadPool (α := α) ths))
        isplitl [THST]
        · iexact THST
        · iintro THST
          cStepsT
          iexists (Any.upcast (T := SchNat.{g}) (ULift.up tid_cur))
          isplitl [TIDT]
          · iexact TIDT
          · iintro TIDT
            cNormS
            cStepsS
            iexists (Any.upcast (T := SchNat.{g}) (ULift.up tid_cur))
            isplitl [TIDS]
            · iexact TIDS
            · iintro TIDS
              cNormS
              cNormT
              simp [srcThreadPool, tgtThreadPool, srcThread, tgtThread, Hmtid]
              cNormS
              cNormT
              iunfold SchA.TidAuth in TidA
              iunfold SchA.TidFrag in TidF
              icombine TidA TidF gives %HTidValid
              have HTidLookup :
                  PartialMap.get? (tidAuthMap (α := α) ths) mtid = some stid :=
                tidAuthMap_lookup_of_valid (α := α) ths mtid stid HTidValid
              rcases tidAuthMap_lookup_some (α := α) ths HTidLookup with
                ⟨ro_mtid, post_mtid, Hmtid2⟩
              by_cases Hcur : tid_cur = mtid
              · subst mtid
                rw [Hmtid] at Hmtid2
                injection Hmtid2 with hentry_cur
                injection hentry_cur with hthread_cur hpost_cur
                injection hthread_cur with hstid_cur hro_cur
                subst stid_cur
                iunfold SchA.JoinAuth in JoinA
                iunfold SchA.JoinFrag in JoinFrag
                icombine JoinA JoinFrag gives %HJoinValid
                obtain ⟨postA, _hdpJ, _hdqJ, HjoinLookup, _hpostAValid, HjoinIncl⟩ :=
                  GMapView.both_dfrac_valid_discrete_total
                    (Discrete.DFrac.own (1 : Qp)) (joinAuthMap (α := α) ths) tid_cur
                    (Discrete.DFrac.own (((3 : Qp) / 4))) (Agree.toAgree postS)
                    HJoinValid
                rcases joinAuthMap_lookup_some (α := α) ths HjoinLookup with
                  ⟨stid_join, ro_join, post_join, Hmtid3, HpostA⟩
                rw [Hmtid] at Hmtid3
                injection Hmtid3 with hentry_join
                injection hentry_join with hthread_join hpost_join
                injection hthread_join with hstid_join hro_join
                rw [HpostA] at HjoinIncl
                rw [← hpost_join] at HjoinIncl
                have HpostS_cur : postS = post_cur :=
                  Agree.toAgree_included_L HjoinIncl
                subst postS
                let ths_done : List (ThreadEntry (α := α)) :=
                  ths.set tid_cur ((stid, some (svret, sret)), post_cur)
                ihave HRETAcc := Iris.BI.BigSepL.bigSepL_insert_acc
                  (Φ := fun i e =>
                    retEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) i e)
                  Hmtid $$ «RET»
                icases HRETAcc with ⟨RETold, RETback⟩
                ihave RETnewEntry :
                    iprop(retEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                      tid_cur ((stid, some (svret, sret)), post_cur)) $$ [JoinFrag Q]
                · unfold retEntry
                  ileft
                  isplitl [JoinFrag]
                  · iunfold SchA.JoinFrag
                    iexact JoinFrag
                  · iexact Q
                ihave RETdone := RETback $$ %(((stid, some (svret, sret)), post_cur))
                  RETnewEntry
                iapply wsim_sput_src
                isplitl [THSS]
                · iexact THSS
                · iintro THSS
                  iapply wsim_sput_tgt
                  isplitl [THST]
                  · iexact THST
                  · iintro THST
                    ihave IST :
                        iprop(Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) STATE) $$
                          [THSS TIDS THST TIDT JoinA TidA RETdone Ys]
                    · iunfold Ist
                      iexists ths_done
                      iexists tid_cur
                      iexists stid
                      isplitl [THSS]
                      · dsimp [ths_done]
                        rw [srcThreadPool_set_done (α := α) ths Hmtid svret sret]
                        iexact THSS
                      isplitl [TIDS]
                      · iexact TIDS
                      isplitl [THST]
                      · dsimp [ths_done]
                        rw [tgtThreadPool_set_done (α := α) ths Hmtid svret sret]
                        iexact THST
                      isplitl [TIDT]
                      · iexact TIDT
                      isplitl []
                      · ipure_intro
                        refine ⟨some (svret, sret), post_cur, ?_⟩
                        dsimp [ths_done]
                        exact List.getElem?_set_self (Iris.Std.List.lookup_lt_Some Hmtid)
                      isplitl [JoinA]
                      · dsimp [ths_done]
                        rw [joinAuthMap_set_done (α := α) ths Hmtid svret sret]
                        iunfold SchA.JoinAuth
                        iexact JoinA
                      isplitl [TidA]
                      · dsimp [ths_done]
                        rw [tidAuthMap_set_done (α := α) ths Hmtid svret sret]
                        iunfold SchA.TidAuth
                        iexact TidA
                      isplitl [RETdone]
                      · dsimp [ths_done]
                        iexact RETdone
                      · dsimp [ths_done]
                        rw [stidList_set_done (α := α) ths Hmtid svret sret]
                        iexact Ys
                    iclear RETold
                    clear ths_done xmeta hstid_join Hmtid HTidLookup HTidValid
                    iapply wsim_reset
                    cCoind CIH g LEg with (stid)
                    istart
                    iintro Hloop
                    icases Hloop with ⟨HY, ISTloop⟩
                    icases HY with ⟨HT, HYIELDloop⟩
                    icases HT with ⟨WTid, HTIDloop⟩
                    icases WTid with ⟨Wloop, TidFloop⟩
                    have HYieldSpBase :
                        PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) (τ := τ) sp_user (⊤ : CoPset)).1
                          (fname.funid (fn_name SchHdr.yield.{g})) =
                          some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) (⊤ : CoPset))) := by
                      unfold SchA.sp
                      rw [Iris.Std.LawfulPartialMap.ofList_cons]
                      rw [Iris.Std.lookup_insert_ne (by decide)]
                      rw [Iris.Std.LawfulPartialMap.ofList_cons]
                      rw [Iris.Std.lookup_insert_ne (by decide)]
                      rw [Iris.Std.LawfulPartialMap.ofList_cons]
                      rw [Iris.Std.lookup_insert]
                    have HYieldSp :
                        PartialMap.get? sp.1 (fname.funid (fn_name SchHdr.yield.{g})) =
                          some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) (⊤ : CoPset))) := by
                      exact SchInSp.1 _ _ HYieldSpBase
                    letI : COptionNorm
                        (PartialMap.get? sp.1 (fname.funid (fn_name SchHdr.yield.{g})))
                        (some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) (τ := τ) (⊤ : CoPset)))) := ⟨HYieldSp⟩
                    let yieldFSpec : fspec.{g+1} «Σ» :=
                      SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                        (τ := τ) (⊤ : CoPset)
                    let yieldMeta : yieldFSpec.meta :=
                      ((stid, tid_cur), (ULift.up () : SchUnit.{g}))
                    unfold Sch.terminate
                    rw [Seal.sealing_eq]
                    repeat rw [unfold_iterC]
                    cStepsS
                    unfold Sch.yieldCall
                    cStepsS
                    rw [HYieldSp]
                    cStepsS
                    cForceS yieldMeta
                    cForceS (((ULift.up () : SchUnit.{g})↑) : Any.t.{g+1})
                    cForceS
                    isplitl [Wloop TidFloop HTIDloop HYIELDloop]
                    · ieval (dsimp [yieldFSpec, yieldMeta, SchA.yield_spec,
                        SchA.fspec_sch, fspec_winv])
                      iunfold SchA.Tid, SchA.TidFrag
                      iframe
                      ipure_intro
                      constructor <;> rfl
                    · cStepsT
                      rw [(cOptionNormEmpty
                        (fname.funid (fn_name SchHdr.yield.{g}))).eq]
                      unfold SModTr.HoareCall
                      cNormT
                      simp only [Sch.yieldArg]
                      cCall [ISTloop] as (ret_loop) ISTloop2
                      cStepsS
                      iintro %vret_loop
                      cStepsS
                      have CIHloop := CIH
                      simp [Sch.terminate, Sch.yieldCall, trigger_vis, vis_bind,
                        Seal.sealing_eq, SRed.ret, SBRed.ret,
                        itreeS.bind_ret_l] at CIHloop
                      iintro ASM
                      ieval (dsimp [yieldFSpec, yieldMeta, SchA.yield_spec,
                        SchA.fspec_sch, fspec_winv]) in ASM
                      icases ASM with ⟨Wloop2, Tid2, HPureRet⟩
                      icases HPureRet with %hret_loop
                      rcases hret_loop with ⟨_hret_loop, hvret_loop⟩
                      rw [hvret_loop]
                      cStepsS
                      cStepsT
                      simp [ITree.on_left]
                      simp [SRed.ret, SBRed.ret, itreeS.bind_ret_l]
                      cByCoind CIHloop
                      iunfold SchA.Tid in Tid2
                      icases Tid2 with ⟨TidF2, HTID2, HYIELD2⟩
                      iframe
              · have HstidLookup :
                    (List.map (fun e : ThreadEntry (α := α) => e.1.1) ths)[mtid]? =
                      some stid := by
                  simp [Hmtid2]
                ihave HYieldAcc :
                    iprop(yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                        (τ := τ) tid_cur mtid stid ∗
                      (∀ y, yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) tid_cur mtid y -∗
                        [∗list] k ↦ z ∈
                          (List.map (fun e : ThreadEntry (α := α) => e.1.1) ths).set mtid y,
                          yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                            (τ := τ) tid_cur k z)) $$ [Ys]
                · iapply (BigSepL.bigSepL_lookup_acc HstidLookup).1
                  iexact Ys
                icases HYieldAcc with ⟨YIELD2, HYieldBack⟩
                have Hcur' : mtid ≠ tid_cur := by
                  intro h
                  exact Hcur h.symm
                ieval (simp [yieldEntry, Hcur']) in YIELD2
                ihave HYieldNe : iprop(⌜stid ≠ stid⌝ : iProp «Σ») $$ [HYIELD YIELD2]
                · iapply YieldToken_both
                  iframe
                icases HYieldNe with %HYieldNe
                exact False.elim (HYieldNe rfl)

set_option maxHeartbeats 1600000 in
@[rocq_alias SchIA.simF_spawn]
theorem simF_spawn [STATE : stateGS «Σ»]
    (SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        sp_user (⊤ : CoPset) ⊆ sp)
    (FunInSp : sp_user ⊆ sp)
    (ConcInSp : sp.2 = true) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (SchAMod (Γ := Γ) (α := α) (β := β) (τ := τ) sp_user sp)
      (SchIMod (Γ := Γ) (α := α) (β := β) (τ := τ))
      (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) STATE)
      (fname.funid (fn_name SchHdr.spawn.{g})) := by
  let ftSchI : fbody.{g+1} «Σ» :=
    SB.sandbox_body
      (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (msk_real (msk_scp SchI.scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») SchHdr.spawn.{g}
            (SchI.spawn («Σ» := «Σ»)))))
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  simp [SchAMod, SchA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    SchA.smod, SchA.fnsems, PartialMap.get?] at Hfs
  cases Hfs
  iexists ftSchI
  isplitl []
  · ipure_intro
    rw [sandbox_fnsemmap_lookup]
    simp [ftSchI, SchIMod, SchI.t, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, SchI.smod, cStart_lookup_extTreeMap_map]
    refine ⟨_, _, _, ?_, rfl⟩
    unfold SchI.fnsems
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert]
  · dsimp only [ftSchI]
    letI cOptionNormEmpty (key : fname) :
        COptionNorm (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1) key) none :=
      ⟨by
        change PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»)) key = none
        exact Iris.Std.lookup_empty⟩
    _cStart_fun_body
    rename_i arg
    irename: (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) STATE) => HIST
    cStepS
    iintro %q
    rcases q with ⟨user_pre, user_post⟩
    cStepsS
    iintro %varg
    cStepsS
    iintro ASM
    iunfold SchA.spawn_spec, fspec_mk in ASM
    icases ASM with ⟨%fvarg, %farg, %fn, HPureArg, Spawn, Pre⟩
    icases HPureArg with %harg
    rcases harg with ⟨hvarg, harg⟩
    rw [hvarg, harg]
    unfold SchA.spawn SchI.spawn
    cStepsS
    iunfold Ist in HIST
    icases HIST with ⟨%ths, %tid_cur, %stid_cur, THSS, TIDS, THST, TIDT,
      HPureIst, JoinA, TidA, «RET», Ys⟩
    icases HPureIst with %hIst
    rcases hIst with ⟨ro_cur, post_cur, Hmtid⟩
    iexists (Any.upcast (T := thpool.{g}) (srcThreadPool (α := α) ths))
    isplitl [THSS] <;> try iexact THSS
    iintro THSS
    cStepsT
    iexists (Any.upcast (T := thpool.{g}) (tgtThreadPool (α := α) ths))
    isplitl [THST] <;> try iexact THST
    iintro THST
    cStepsS
    cStepsT
    have HInnerSpBase :
        PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp_user (⊤ : CoPset)).1
          (fname.funid (fn_name SchHdr._spawn.{g})) =
          some (fspec_to_rel (SchA.inner_spawn_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) sp_user)) := by
      unfold SchA.sp
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    have HInnerSp :
        PartialMap.get? sp.1 (fname.funid (fn_name SchHdr._spawn.{g})) =
          some (fspec_to_rel (SchA.inner_spawn_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) sp_user)) := by
      exact SchInSp.1 _ _ HInnerSpBase
    letI : COptionNorm
        (PartialMap.get? sp.1 (fname.funid (fn_name SchHdr._spawn.{g})))
        (some (fspec_to_rel (SchA.inner_spawn_spec (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_user))) := ⟨HInnerSp⟩
    have HNoInnerSpecT :
        PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
          (fname.funid (fn_name SchHdr._spawn.{g})) = none := by
      exact Iris.Std.lookup_empty
    letI : COptionNorm
        (PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
          (fname.funid (fn_name SchHdr._spawn.{g}))) none := ⟨HNoInnerSpecT⟩
    rw [ConcInSp]
    rw [HInnerSp]
    simp only [SModTr.HoareSpawn, ↓reduceIte]
    cForceS ((fn, farg)↑)
    cStepsS
    cStepsT
    cSpawn as (tid_new)
    iapply wsim_sput_tgt
    isplitl [THST] <;> try iexact THST
    iintro THST
    cStepsS
    iintro HYIELDnew
    cStepsS
    simp [or_else]
    cForceS (ULift.up () : SchUnit.{g})
    cStepsS
    let mtid_new : Nat := ths.length
    imod (joinAuth_alloc_BI (Γ := Γ) («Σ» := «Σ») (α := α)
      (ths := ths) user_post) $$ JoinA with ⟨JoinA, JoinF⟩
    imod (tidAuth_alloc_BI (Γ := Γ) («Σ» := «Σ») (α := α)
      (ths := ths) tid_new.down) $$ TidA with ⟨TidA, TidF⟩
    ieval (unfold SchA.JoinFrag) in JoinF
    ieval (rewrite [← Qp.three_quarter_quarter]) in JoinF
    ieval (rewrite [← Agree.agree_idemp (Agree.toAgree user_post)]) in JoinF
    ieval (rewrite [GMapView.frag_add]) in JoinF
    ieval (rewrite [own_op]) in JoinF
    icases JoinF with ⟨JoinF1, JoinF2⟩
    cForceS
    isplitl [Spawn Pre JoinF1 TidF]
    · iintro HYIELDarg
      iintro HTIDarg
      iintro Wnew
      ieval (dsimp [SchA.inner_spawn_spec, fspec_mk])
      iexists tid_new.down
      iexists user_pre
      iexists user_post
      iexists fvarg
      iexists farg
      iexists fn
      iexists ths.length
      isplitl []
      · ipure_intro
        constructor <;> rfl
      isplitl [Spawn]
      · iexact Spawn
      isplitl [Wnew]
      · iexact Wnew
      isplitl [TidF HTIDarg HYIELDarg]
      · iunfold SchA.Tid
        iframe
      isplitl [Pre]
      · iexact Pre
      · iunfold SchA.JoinFrag
        iexact JoinF1
    ·
      iapply wsim_sput_src
      isplitl [THSS] <;> try iexact THSS
      iintro THSS
      have HlenS : (srcThreadPool (α := α) ths).length = ths.length := by
        simp [srcThreadPool]
      have HlenT : (tgtThreadPool (α := α) ths).length = ths.length := by
        simp [tgtThreadPool]
      rw [HlenS, HlenT]
      cForceS (((ULift.up ths.length : SchNat.{g})↑) : Any.t.{g+1})
      cForceS
      isplitl [JoinF2]
      · ieval (dsimp [SchA.spawn_spec])
        iexists ths.length
        isplitl []
        · ipure_intro
          constructor <;> rfl
        · iunfold SchA.JoinHandle
          iunfold SchA.JoinFrag
          iexact JoinF2
      · cStepsS
        cStepsT
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro
          rfl
        · iunfold Ist
          iexists (ths ++ [((tid_new.down, none), user_post)])
          iexists tid_cur
          iexists stid_cur
          isplitl [THSS]
          · rw [srcThreadPool_snoc (α := α) ths tid_new.down user_post]
            iexact THSS
          isplitl [TIDS]
          · iexact TIDS
          isplitl [THST]
          · rw [tgtThreadPool_snoc (α := α) ths tid_new.down user_post]
            iexact THST
          isplitl [TIDT]
          · iexact TIDT
          isplitl []
          · ipure_intro
            refine ⟨ro_cur, post_cur, ?_⟩
            rw [List.getElem?_append_left (Iris.Std.List.lookup_lt_Some Hmtid)]
            exact Hmtid
          isplitl [JoinA]
          · rw [joinAuthMap_snoc (α := α) ths tid_new.down user_post]
            iexact JoinA
          isplitl [TidA]
          · rw [tidAuthMap_snoc (α := α) ths tid_new.down user_post]
            iexact TidA
          isplitl [«RET»]
          · rw [equiv_iff.mpr (BigSepL.bigSepL_snoc (Φ :=
              fun i e => retEntry (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) i e))]
            isplitl [«RET»]
            · iexact «RET»
            · unfold retEntry
              ipure_intro
              trivial
          · simp only [List.map_append, List.map_cons, List.map_nil]
            rw [equiv_iff.mpr (BigSepL.bigSepL_snoc (Φ :=
              fun i stid => yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) tid_cur i stid))]
            isplitl [Ys]
            · iexact Ys
            · have HcurNew : ths.length ≠ tid_cur := by
                intro h
                have hlt : tid_cur < ths.length := Iris.Std.List.lookup_lt_Some Hmtid
                omega
              unfold yieldEntry
              simp [HcurNew]
              iexact HYIELDnew

@[rocq_alias SchIA.simF_yield]
theorem simF_yield [STATE : stateGS «Σ»]
    (SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        sp_user (⊤ : CoPset) ⊆ sp)
    (FunInSp : sp_user ⊆ sp)
    (ConcInSp : sp.2 = true) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (SchAMod (Γ := Γ) (α := α) (β := β) (τ := τ) sp_user sp)
      (SchIMod (Γ := Γ) (α := α) (β := β) (τ := τ))
      (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) STATE)
      (fname.funid (fn_name SchHdr.yield.{g})) := by
  let ftSchI : fbody.{g+1} «Σ» :=
    SB.sandbox_body
      (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (msk_real (msk_scp SchI.scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») SchHdr.yield.{g}
            (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))))
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  simp [SchAMod, SchA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    SchA.smod, SchA.fnsems, PartialMap.get?] at Hfs
  cases Hfs
  iexists ftSchI
  isplitl []
  · ipure_intro
    rw [sandbox_fnsemmap_lookup]
    simp [ftSchI, SchIMod, SchI.t, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, SchI.smod, cStart_lookup_extTreeMap_map]
    refine ⟨_, _, _, ?_, rfl⟩
    unfold SchI.fnsems
    rw [Iris.Std.lookup_insert_ne (by decide)]
    rw [Iris.Std.lookup_insert]
  · dsimp only [ftSchI]
    letI cOptionNormEmpty (key : fname) :
        COptionNorm (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1) key) none :=
      ⟨by
        change PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»)) key = none
        exact Iris.Std.lookup_empty⟩
    _cStart_fun_body
    rename_i arg
    irename: (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) STATE) => HIST
    cStepS
    iintro %q
    rcases q with ⟨⟨stid, mtid⟩, u⟩
    cStepsS
    iintro %varg
    cStepsS
    iintro ASM
    ieval (dsimp [SchA.yield_spec, SchA.fspec_sch, fspec_winv, fspec_mk]) in ASM
    icases ASM with ⟨W, Tid, HPureArg⟩
    iunfold SchA.Tid in Tid
    icases Tid with ⟨TidFrag, HTID, HYIELD⟩
    icases HPureArg with %harg
    rcases harg with ⟨harg, hvarg⟩
    rw [hvarg] at harg
    rw [harg, hvarg]
    unfold SchA.yield SchI.yield choose_index
    iunfold Ist in HIST
    icases HIST with ⟨%ths, %tid_cur, %stid_cur, THSS, TIDS, THST, TIDT,
      HPureIst, JoinA, TidA, «RET», Ys⟩
    icases HPureIst with %hIst
    rcases hIst with ⟨ro_cur, post_cur, Htid_cur⟩
    cStepsS
    iexists (Any.upcast (T := thpool.{g}) (srcThreadPool (α := α) ths))
    isplitl [THSS] <;> try iexact THSS
    iintro THSS
    cStepsT
    iexists (Any.upcast (T := thpool.{g}) (tgtThreadPool (α := α) ths))
    isplitl [THST] <;> try iexact THST
    iintro THST
    cNormS
    cNormT
    rw [ConcInSp]
    cStepsS
    unfold SModTr.HoareGetTid
    simp
    cForceS (ULift.up stid : EventNat.{g+1})
    cForceS
    iframe
    cStepsS
    cStepsT
    _wrewrite_s (apply CProgNormS.eq)
    _wrewrite_t (rw [wSandboxVisRetPass_eq])
    iapply wsim_gettid
    iintro %rtid
    cStepsS
    iintro ASM2
    icases ASM2 with ⟨HEqRtid, HTID⟩
    icases HEqRtid with %hRtid
    subst rtid
    cStepsS
    iexists (Any.upcast (T := SchNat.{g}) (ULift.up tid_cur))
    isplitl [TIDS] <;> try iexact TIDS
    iintro TIDS
    cStepsT
    iexists (Any.upcast (T := SchNat.{g}) (ULift.up tid_cur))
    isplitl [TIDT] <;> try iexact TIDT
    iintro TIDT
    cNormS
    cNormT
    ihave %HmtidLookup := SchA.Tid_Auth_Tid
      (m := tidAuthMap (α := α) ths) (mtid := mtid) (stid := stid) $$ [TidA TidFrag]
    · iframe
    rcases tidAuthMap_lookup_some (α := α) ths HmtidLookup with
      ⟨ro_mtid, post_mtid, Hmtid2⟩
    by_cases Hcur : tid_cur = mtid
    · subst mtid
      rw [Htid_cur] at Hmtid2
      injection Hmtid2 with hentry
      injection hentry with hthread hpost
      injection hthread with hstid_cur hro_cur
      subst stid_cur
      simp [srcThreadPool, tgtThreadPool, srcThread, tgtThread, Htid_cur]
      cStepsT
      iintro %q
      rcases q with ⟨⟨⟨tidn, stidn⟩, Htidn⟩⟩
      have HtidnSrc :
          (List.map Prod.fst (List.map (srcThread (α := α)) ths))[tidn]? =
            some stidn := by
        simpa [srcThread, tgtThread] using Htidn
      cForceS (ULift.up
        (⟨(tidn, stidn), HtidnSrc⟩ :
          { p : Nat × Nat //
              (List.map Prod.fst (List.map (srcThread (α := α)) ths))[p.1]? =
                some p.2 }))
      iapply wsim_sput_src
      isplitl [TIDS] <;> try iexact TIDS
      iintro TIDS
      cNormT
      iapply wsim_sput_tgt
      isplitl [TIDT] <;> try iexact TIDT
      iintro TIDT
      cStepsS
      have HstidCurLookup :
          (List.map (fun e : ThreadEntry (α := α) => e.1.1) ths)[tid_cur]? =
            some stid := by
        simp [Htid_cur]
      have HstidNextLookup :
          (List.map (fun e : ThreadEntry (α := α) => e.1.1) ths)[tidn]? =
            some stidn := by
        simpa [tgtThread] using Htidn
      ihave HYieldRot :
          iprop(YieldToken («Σ» := «Σ») stidn ∗
            ([∗list] i ↦ stid ∈
              (List.map (fun e : ThreadEntry (α := α) => e.1.1) ths),
              yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) tidn i stid)) $$ [HYIELD Ys]
      · iapply yieldEntries_rotate
          (stids := List.map (fun e : ThreadEntry (α := α) => e.1.1) ths)
          (hcur := HstidCurLookup) (hnext := HstidNextLookup)
        iframe
      icases HYieldRot with ⟨HYIELDN, YsNew⟩
      iapply wsim_unfold
      iintro WINV
      unfold SModTr.HoareYield
      rw [ConcInSp]
      simp
      cForceS (ULift.up stid : EventNat.{g+1})
      cForceS
      iframe
      cStepsS
      cNormT
      cStepsT
      simp [SModTr.HoareYield]
      cNormT
      _wrewrite_t (rw [wSandboxVisRetPass_eq])
      iapply wsim_yield
      rcases stidList_lookup_some (α := α) ths HstidNextLookup with
        ⟨ro_next, post_next, HtidnEntry⟩
      isplitl [THSS TIDS THST TIDT JoinA TidA «RET» YsNew]
      · iunfold Ist
        iexists ths
        iexists tidn
        iexists stidn
        isplitl [THSS]
        · iexact THSS
        isplitl [TIDS]
        · iexact TIDS
        isplitl [THST]
        · iexact THST
        isplitl [TIDT]
        · iexact TIDT
        isplitl []
        · ipure_intro
          exact ⟨ro_next, post_next, HtidnEntry⟩
        isplitl [JoinA]
        · iexact JoinA
        isplitl [TidA]
        · iexact TidA
        isplitl [«RET»]
        · iexact «RET»
        · iexact YsNew
      · iintro HIST2
        cStepsS
        iintro ASM3
        icases ASM3 with ⟨HTID2, HYIELD2, WFULL⟩
        cForcesS
        iframe
        isplitl [TidFrag HTID2 HYIELD2 WFULL]
        · dsimp [SchA.yield_spec, SchA.fspec_sch, fspec_winv, fspec_mk]
          isplitl [WFULL]
          · iexact WFULL
          · isplitl [TidFrag HTID2 HYIELD2]
            · iunfold SchA.Tid
              isplitl [TidFrag]
              · iexact TidFrag
              · isplitl [HTID2]
                · iexact HTID2
                · iexact HYIELD2
            · ipure_intro
              constructor
              · exact hvarg
              · rfl
        cStepsS
        cStepsT
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro
          exact hvarg
        · iexact HIST2
    · have HstidLookup :
          (List.map (fun e : ThreadEntry (α := α) => e.1.1) ths)[mtid]? =
            some stid := by
        simp [Hmtid2]
      ihave HYieldAcc :
          iprop(yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) tid_cur mtid stid ∗
            (∀ y, yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) tid_cur mtid y -∗
              [∗list] k ↦ z ∈
                (List.map (fun e : ThreadEntry (α := α) => e.1.1) ths).set mtid y,
                yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) tid_cur k z)) $$ [Ys]
      · iapply (BigSepL.bigSepL_lookup_acc HstidLookup).1
        iexact Ys
      icases HYieldAcc with ⟨YIELD2, HYieldBack⟩
      have Hcur' : mtid ≠ tid_cur := by
        intro h
        exact Hcur h.symm
      ieval (simp [yieldEntry, Hcur']) in YIELD2
      ihave HYieldNe : iprop(⌜stid ≠ stid⌝ : iProp «Σ») $$ [HYIELD YIELD2]
      · iapply YieldToken_both
        iframe
      icases HYieldNe with %HYieldNe
      exact False.elim (HYieldNe rfl)

set_option maxHeartbeats 1600000 in
@[rocq_alias SchIA.simF_join]
theorem simF_join [STATE : stateGS «Σ»]
    (SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        sp_user (⊤ : CoPset) ⊆ sp)
    (FunInSp : sp_user ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (SchAMod (Γ := Γ) (α := α) (β := β) (τ := τ) sp_user sp)
      (SchIMod (Γ := Γ) (α := α) (β := β) (τ := τ))
      (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) STATE)
      (fname.funid (fn_name SchHdr.join.{g})) := by
  let ftSchI : fbody.{g+1} «Σ» :=
    SB.sandbox_body
      (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (msk_real (msk_scp SchI.scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») SchHdr.join.{g}
            (SchI.join («Σ» := «Σ»)))))
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  simp [SchAMod, SchA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    SchA.smod, SchA.fnsems, PartialMap.get?] at Hfs
  cases Hfs
  iexists ftSchI
  isplitl []
  · ipure_intro
    rw [sandbox_fnsemmap_lookup]
    simp [ftSchI, SchIMod, SchI.t, SMod.to_mod, Mod.fnsems,
      SMod.fnsems, SchI.smod, cStart_lookup_extTreeMap_map]
    refine ⟨_, _, _, ?_, rfl⟩
    unfold SchI.fnsems
    rw [Iris.Std.lookup_insert]
  · dsimp only [ftSchI]
    letI cOptionNormEmpty (key : fname) :
        COptionNorm (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1) key) none :=
      ⟨by
        change PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»)) key = none
        exact Iris.Std.lookup_empty⟩
    _cStart_fun_body
    rename_i arg
    irename: (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) STATE) => HIST
    cStepS
    iintro %q
    rcases q with ⟨⟨stid, mtid⟩, postS⟩
    cStepsS
    iintro %varg
    cStepsS
    iintro ASM
    ieval (dsimp [SchA.join_spec, SchA.fspec_sch, fspec_winv, fspec_mk]) in ASM
    icases ASM with ⟨W, Tid, HPre⟩
    iunfold SchA.Tid in Tid
    icases Tid with ⟨TidFrag, HTID, HYIELD⟩
    icases HPre with ⟨%tid, HPureArg, JoinF⟩
    icases HPureArg with %harg
    rcases harg with ⟨harg, hvarg⟩
    rw [harg, hvarg]
    iunfold SchA.JoinHandle in JoinF
    cStepsT
    cStepsS
    clear harg hvarg arg varg
    iapply wsim_reset
    cCoind CIH g' LEg with (tid)
    istart
    iintro Hloop
    icases Hloop with ⟨Hloop, JoinF⟩
    icases Hloop with ⟨Hloop, HYIELD⟩
    icases Hloop with ⟨Hloop, HTID⟩
    icases Hloop with ⟨Hloop, TidFrag⟩
    icases Hloop with ⟨HIST, W⟩
    unfold SchA.join SchI.join
    repeat rw [unfold_iterC]
    iunfold Ist in HIST
    icases HIST with ⟨%ths, %tid_cur, %stid_cur, THSS, TIDS, THST, TIDT,
      HPureIst, JoinA, TidA, «RET», Ys⟩
    icases HPureIst with %hIst
    rcases hIst with ⟨ro_cur, post_cur, Htid_cur⟩
    cStepsS
    iexists (Any.upcast (T := thpool.{g}) (srcThreadPool (α := α) ths))
    isplitl [THSS] <;> try iexact THSS
    iintro THSS
    cStepsT
    iexists (Any.upcast (T := thpool.{g}) (tgtThreadPool (α := α) ths))
    isplitl [THST] <;> try iexact THST
    iintro THST
    cNormS
    cNormT
    cases Htid : ths[tid]? with
    | none =>
        simp [srcThreadPool, tgtThreadPool, Htid]
        ihave %HJoinLookupExists := Join_Auth_Join_lookup
          (m := joinAuthMap (α := α) ths) (mtid := tid)
          (dq := ((1 : Qp) / 4)) (postS := postS) $$ [JoinA JoinF]
        · iframe
        rcases HJoinLookupExists with ⟨postA, HjoinLookup⟩
        rcases joinAuthMap_lookup_some (α := α) ths HjoinLookup with
          ⟨stid0, ro0, post0, HtidSome, HpostA⟩
        rw [Htid] at HtidSome
        cases HtidSome
    | some e =>
        rcases e with ⟨⟨stid_join, ro_join⟩, post2⟩
        cases ro_join with
        | none =>
            simp [srcThreadPool, tgtThreadPool, srcThread, tgtThread, Htid]
            have HYieldSpBase :
                PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) sp_user (⊤ : CoPset)).1
                  (fname.funid (fn_name SchHdr.yield.{g})) =
                  some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) (τ := τ) (⊤ : CoPset))) := by
              unfold SchA.sp
              rw [Iris.Std.LawfulPartialMap.ofList_cons]
              rw [Iris.Std.lookup_insert_ne (by decide)]
              rw [Iris.Std.LawfulPartialMap.ofList_cons]
              rw [Iris.Std.lookup_insert_ne (by decide)]
              rw [Iris.Std.LawfulPartialMap.ofList_cons]
              rw [Iris.Std.lookup_insert]
            have HYieldSp :
                PartialMap.get? sp.1 (fname.funid (fn_name SchHdr.yield.{g})) =
                  some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) (τ := τ) (⊤ : CoPset))) := by
              exact SchInSp.1 _ _ HYieldSpBase
            letI : COptionNorm
                (PartialMap.get? sp.1 (fname.funid (fn_name SchHdr.yield.{g})))
                (some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ) (⊤ : CoPset)))) := ⟨HYieldSp⟩
            let yieldFSpec : fspec.{g+1} «Σ» :=
              SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) (⊤ : CoPset)
            let yieldMeta : yieldFSpec.meta :=
              ((stid, mtid), (ULift.up () : SchUnit.{g}))
            cStepsS
            rw [HYieldSp]
            cForceS yieldMeta
            cStepsS
            cForceS (((ULift.up () : SchUnit.{g})↑) : Any.t.{g+1})
            cForceS
            isplitl [W TidFrag HTID HYIELD]
            · ieval (dsimp [yieldFSpec, yieldMeta, SchA.yield_spec,
                SchA.fspec_sch, fspec_winv])
              iunfold SchA.Tid
              iframe
              ipure_intro
              constructor <;> rfl
            · cStepsT
              ihave HISTcall : Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) STATE $$
                  [THSS TIDS THST TIDT JoinA TidA «RET» Ys]
              · iunfold Ist
                iexists ths
                iexists tid_cur
                iexists stid_cur
                isplitl [THSS]
                · iexact THSS
                isplitl [TIDS]
                · iexact TIDS
                isplitl [THST]
                · iexact THST
                isplitl [TIDT]
                · iexact TIDT
                isplitl []
                · ipure_intro
                  exact ⟨ro_cur, post_cur, Htid_cur⟩
                isplitl [JoinA]
                · iexact JoinA
                isplitl [TidA]
                · iexact TidA
                isplitl [«RET»]
                · iexact «RET»
                · iexact Ys
              _wrewrite_t (apply CProgNormT.eq)
              cCall [HISTcall] as (ret_loop) HISTloop
              cStepsS
              iintro %vret_loop
              cStepsS
              iintro ASM
              ieval (dsimp [yieldFSpec, yieldMeta, SchA.yield_spec,
                SchA.fspec_sch, fspec_winv]) in ASM
              icases ASM with ⟨W2, Tid2, HPureRet⟩
              icases HPureRet with %hret_loop
              rcases hret_loop with ⟨hret_loop, hvret_loop⟩
              rw [hret_loop, hvret_loop]
              cStepsS
              cStepsT
              simp [ITree.on_left, Any.upcast_downcast]
              simp only [SRed.bind, SBRed.bind]
              simp only [SRed.ret, SBRed.ret, itreeS.bind_ret_l,
                itreeS.bind_ret_r,
                ITree.on_left]
              have CIHloop := CIH tid
              simp [SchA.join, SchI.join, SRed.bind, SBRed.bind, SRed.ret,
                SBRed.ret, itreeS.bind_ret_l, itreeS.bind_bind] at CIHloop
              cByCoind CIHloop
              iunfold SchA.Tid in Tid2
              icases Tid2 with ⟨TidF2, HTID2, HYIELD2⟩
              iframe
        | some rv =>
            rcases rv with ⟨svret, sret⟩
            simp [srcThreadPool, tgtThreadPool, srcThread, tgtThread, Htid]
            cStepsS
            cStepsT
            ihave HRETAcc :
                iprop(retEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    tid ((stid_join, some (svret, sret)), post2) ∗
                  (∀ y, retEntry (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) tid y -∗
                    [∗list] k ↦ z ∈ ths.set tid y,
                      retEntry (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) k z)) $$ [«RET»]
            · iapply (BigSepL.bigSepL_lookup_acc Htid).1
              iexact «RET»
            icases HRETAcc with ⟨J, RETback⟩
            ieval (unfold retEntry) in J
            icases J with (JDone | JoinFdone)
            · icases JDone with ⟨JoinF2, Post⟩
              ihave %HJoinDone := Join_Frag_Frag_valid
                (dq₁ := ((1 : Qp) / 4)) (dq₂ := ((3 : Qp) / 4))
                (mtid := tid) (post₁ := postS) (post₂ := post2) $$
                [JoinF JoinF2]
              · iframe
              rcases HJoinDone with ⟨_HfracDone, HpostEq⟩
              subst postS
              iunfold SchA.JoinFrag in JoinF
              iunfold SchA.JoinFrag in JoinF2
              ieval (dsimp) in JoinF2
              ihave JoinFfull :
                  iprop(own (schGS.join_name Γ «Σ» α)
                    (GMapView.frag tid (Discrete.DFrac.own (((1 : Qp) / 4)))
                        (Agree.toAgree post2) •
                      GMapView.frag tid (Discrete.DFrac.own (((3 : Qp) / 4)))
                        (Agree.toAgree post2))) $$ [JoinF JoinF2]
              · rw [own_op]
                isplitl [JoinF]
                · iexact JoinF
                · iexact JoinF2
              ieval (rewrite [← GMapView.frag_add]) in JoinFfull
              ieval (rewrite [Qp.quarter_three_quarter]) in JoinFfull
              ieval (rewrite [Agree.agree_idemp]) in JoinFfull
              ihave RETentry :
                  retEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    tid ((stid_join, some (svret, sret)), post2) $$
                  [JoinFfull]
              · unfold retEntry
                iright
                iunfold SchA.JoinFrag
                iexact JoinFfull
              ihave RETdone := RETback $$
                %(((stid_join, some (svret, sret)), post2)) RETentry
              have HsetSame :
                  ths.set tid ((stid_join, some (svret, sret)), post2) = ths :=
                list_set_eq_self_of_getElem?_eq_some ths tid
                  ((stid_join, some (svret, sret)), post2) Htid
              ieval (rewrite [HsetSame]) in RETdone
              simp [ITree.on_left]
              cStepsS
              cForceS (((some sret : Option SAny.t.{g})↑) : Any.t.{g+1})
              cForceS
              isplitl [W TidFrag HTID HYIELD Post]
              · dsimp [SchA.join_spec, SchA.fspec_sch, fspec_winv, fspec_mk]
                isplitl [W]
                · iexact W
                · isplitl [TidFrag HTID HYIELD]
                  · iunfold SchA.Tid
                    isplitl [TidFrag]
                    · iexact TidFrag
                    · isplitl [HTID]
                      · iexact HTID
                      · iexact HYIELD
                  · iexists svret
                    iexists sret
                    isplitl []
                    · ipure_intro
                      constructor <;> rfl
                    · iexact Post
              cStepsS
              cStepsT
              iapply wsim_ret
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                rfl
              · iunfold Ist
                iexists ths
                iexists tid_cur
                iexists stid_cur
                isplitl [THSS]
                · iexact THSS
                isplitl [TIDS]
                · iexact TIDS
                isplitl [THST]
                · iexact THST
                isplitl [TIDT]
                · iexact TIDT
                isplitl []
                · ipure_intro
                  exact ⟨ro_cur, post_cur, Htid_cur⟩
                isplitl [JoinA]
                · iexact JoinA
                isplitl [TidA]
                · iexact TidA
                isplitl [RETdone]
                · iexact RETdone
                · iexact Ys
            · ihave %HJoinBad := Join_Frag_Frag_valid
                (dq₁ := ((1 : Qp) / 4)) (dq₂ := (1 : Qp))
                (mtid := tid) (post₁ := postS) (post₂ := post2) $$
                [JoinF JoinFdone]
              · iframe
              rcases HJoinBad with ⟨HfracBad, _HpostBad⟩
              exact False.elim (Discrete.CMRA.exclusive_r
                (x := Discrete.DFrac.own (1 : Qp))
                (Discrete.DFrac.own (((1 : Qp) / 4))) HfracBad)

private theorem initial_Ist (STATE : stateGS «Σ») :
    SchA.init_cond (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ⊢@{iProp «Σ»}
      state_init_src (LawfulSet.ofList SchI.scopes : GSet String)
          (SchI.initial_st : initMap.{g+1}) STATE -∗
        state_init_tgt (LawfulSet.ofList SchI.scopes : GSet String)
            (SchI.initial_st : initMap.{g+1}) STATE -∗
          Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) STATE := by
  let postS : SchPost.{g} α :=
    fun _ _ => Sigma.mk 0 (SPropBi.syn_emp (τ := τ) (α := α) (n := 0))
  iintro INIT SRC TGT
  iunfold SchA.init_cond in INIT
  icases INIT with ⟨TidA, JoinA⟩
  iunfold state_init_src in SRC
  iunfold state_init_tgt in TGT
  have SL :
      state_slice (LawfulSet.ofList SchI.scopes : GSet String)
          (SchI.initial_st : initMap.{g+1}) =
        (PartialMap.insert
          (PartialMap.singleton SchI.v_tid
            (Any.upcast (T := SchNat.{g}) (ULift.up 0)))
          SchI.v_ths
            (Any.upcast (T := thpool.{g}) ([(0, none)] : thpool.{g}))
          : GMap key (Any.t.{g+1})) := by
    apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    rintro ⟨scope, field⟩
    change PartialMap.get? (state_slice
        (LawfulSet.ofList SchI.scopes : GSet String)
        (SchI.initial_st : initMap.{g+1})) (sf scope field) =
      PartialMap.get?
        (PartialMap.insert
          (PartialMap.singleton SchI.v_tid
            (Any.upcast (T := SchNat.{g}) (ULift.up 0)))
          SchI.v_ths
            (Any.upcast (T := thpool.{g}) ([(0, none)] : thpool.{g}))
          : GMap key (Any.t.{g+1})) (sf scope field)
    rw [state_slice_lookup]
    simp only [SchI.scopes, SchI.initial_st, SchI.v_ths, SchI.v_tid, sf,
      Iris.Std.LawfulPartialMap.get?_insert,
      Iris.Std.LawfulPartialMap.get?_singleton]
    by_cases hs : scope = SCH <;>
      by_cases hths : field = "ths" <;>
      by_cases htid : field = "tid" <;>
      simp [hs, hths, htid, eq_comm]
  ieval (rewrite [SL]) in SRC
  ieval (rewrite [SL]) in TGT
  icases SRC with ⟨SRC, _SRC⟩
  icases TGT with ⟨TGT, _TGT⟩
  have Hnone :
      PartialMap.get?
        (PartialMap.singleton SchI.v_tid
            (Any.upcast (T := SchNat.{g}) (ULift.up 0)) :
          GMap key (Any.t.{g+1})) SchI.v_ths = none := by
    apply Iris.Std.lookup_singleton_ne
    unfold SchI.v_tid SchI.v_ths sf
    simp
  ieval (rewrite [equiv_iff.mpr
    (Iris.BI.BigSepM.bigSepM_insert (Φ := fun k v => points_to_src k v)
      Hnone)]) in SRC
  ieval (rewrite [equiv_iff.mpr
    (Iris.BI.BigSepM.bigSepM_insert (Φ := fun k v => points_to_tgt k v)
      Hnone)]) in TGT
  icases SRC with ⟨THSS, TIDS⟩
  icases TGT with ⟨THST, TIDT⟩
  ieval (rewrite [equiv_iff.mpr
    (Iris.BI.BigSepM.bigSepM_singleton (Φ := fun k v => points_to_src k v))])
    in TIDS
  ieval (rewrite [equiv_iff.mpr
    (Iris.BI.BigSepM.bigSepM_singleton (Φ := fun k v => points_to_tgt k v))])
    in TIDT
  iunfold Ist
  iexists [((0, none), postS)]
  iexists 0
  iexists 0
  isplitl [THSS]
  · simp only [srcThreadPool, srcThread, SchA.v_ths, SchI.v_ths, List.map_cons, List.map_nil, Option.map_none]
    iexact THSS
  isplitl [TIDS]
  · simp only [SchA.v_tid, SchI.v_tid]
    iexact TIDS
  isplitl [THST]
  · simp only [tgtThreadPool, tgtThread, List.map_cons, List.map_nil, Option.map_none]
    iexact THST
  isplitl [TIDT]
  · iexact TIDT
  isplitl []
  · ipure_intro
    exact ⟨none, postS, rfl⟩
  isplitl [JoinA]
  · simp only [joinAuthMap, List.imap, List.mapIdx_cons, List.mapIdx_nil,
      FinMap.list_to_map, PartialMap.ofList, PartialMap.singleton, List.foldr_cons, List.foldr_nil, postS]
    iexact JoinA
  isplitl [TidA]
  · simp only [tidAuthMap, List.imap, List.mapIdx_cons, List.mapIdx_nil,
      FinMap.list_to_map, PartialMap.ofList, PartialMap.singleton, List.foldr_cons, List.foldr_nil]
    iexact TidA
  isplitl []
  · rw [equiv_iff.mpr (BigSepL.bigSepL_singleton (Φ :=
      fun i e => retEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) i e))]
    unfold retEntry
    ipure_intro
    trivial
  · simp only [List.map_cons, List.map_nil]
    rw [equiv_iff.mpr (BigSepL.bigSepL_singleton (Φ :=
      fun i stid => yieldEntry (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) 0 i stid))]
    unfold yieldEntry
    simp
    iemp_intro

set_option maxHeartbeats 2000000 in
@[rocq_alias SchIA.sim]
theorem sim
    (SchInSp : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        sp_user (⊤ : CoPset) ⊆ sp)
    (FunInSp : sp_user ⊆ sp)
    (ConcInSp : sp.2 = true) :
    SchA.init_cond (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (α := α) (β := β) contextuality.open
        (SchAMod (Γ := Γ) (α := α) (β := β) (τ := τ) sp_user sp)
        (SchIMod (Γ := Γ) (α := α) (β := β) (τ := τ)) := by
  iintro INIT
  unfold SchAMod SchIMod
  iunfold ISim.t
  iintro %STATE
  iexists (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) STATE)
  isplitl [INIT]
  · iunfold ISim.init_ist
    iintro %Hwf
    isplitl []
    · ipure_intro
      simpa [SchA.t, SchI.t, SMod.to_mod, Mod.scopes, SMod.scopes,
        SchA.smod, SchI.smod] using! List.Subperm.refl SchI.scopes
    · iintro SRC TGT
      isimp only [SchA.t, SchI.t, SMod.to_mod, Mod.scopes, Mod.initial_st, SMod.scopes,
        SchA.smod, SchI.smod, SchA.scopes, SchA.initial_st, SchI.scopes, SchI.initial_st,
        SchA.v_tid, SchA.v_ths, SchI.v_tid, SchI.v_ths] at SRC TGT
      ihave H := initial_Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) STATE $$ INIT
      isimp only [SchI.scopes, SchI.initial_st, SchI.v_tid, SchI.v_ths] at H
      ihave H := H $$ SRC TGT
      iexact H
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · intro k v Hlookup
        simp [SchA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          SchA.smod, SchA.fnsems, cStart_lookup_extTreeMap_map] at Hlookup
        rcases Hlookup with ⟨a, hget, hv⟩
        subst v
        cases a with
        | none =>
            simp [Iris.Std.lookup_insert_Some, Iris.Std.lookup_singleton_Some] at hget
        | some _ =>
            rfl
      · intro fn Hfn
        rw [Iris.Std.elem_of_dom] at Hfn ⊢
        simp [SchA.t, SchI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          SchA.smod, SchI.smod, SchA.fnsems, SchI.fnsems,
          cStart_lookup_extTreeMap_map] at Hfn ⊢
        by_cases hjoin : fname.funid (fn_name SchHdr.join.{g}) = fn
        · subst fn
          rw [Iris.Std.lookup_insert]
          rfl
        · rw [Iris.Std.lookup_insert_ne hjoin] at Hfn ⊢
          by_cases hyield : fname.funid (fn_name SchHdr.yield.{g}) = fn
          · subst fn
            rw [Iris.Std.lookup_insert]
            rfl
          · rw [Iris.Std.lookup_insert_ne hyield] at Hfn ⊢
            by_cases hspawn : fname.funid (fn_name SchHdr.spawn.{g}) = fn
            · subst fn
              rw [Iris.Std.lookup_insert]
              rfl
            · rw [Iris.Std.lookup_insert_ne hspawn] at Hfn ⊢
              by_cases hinner : fname.funid (fn_name SchHdr._spawn.{g}) = fn
              · subst fn
                rw [Iris.Std.lookup_singleton]
                rfl
              · rw [Iris.Std.lookup_singleton_ne hinner] at Hfn
                cases Hfn
    · iintro %fn %Hfn
      rw [Iris.Std.elem_of_dom] at Hfn
      simp [SchA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
        SchA.smod, SchA.fnsems, cStart_lookup_extTreeMap_map] at Hfn
      by_cases hjoin : fname.funid (fn_name SchHdr.join.{g}) = fn
      · rw [← hjoin]
        exact simF_join (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (sp := sp) (sp_user := sp_user) SchInSp FunInSp
      · rw [Iris.Std.lookup_insert_ne hjoin] at Hfn
        by_cases hyield : fname.funid (fn_name SchHdr.yield.{g}) = fn
        · rw [← hyield]
          exact simF_yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (sp := sp) (sp_user := sp_user) SchInSp FunInSp ConcInSp
        · rw [Iris.Std.lookup_insert_ne hyield] at Hfn
          by_cases hspawn : fname.funid (fn_name SchHdr.spawn.{g}) = fn
          · rw [← hspawn]
            exact simF_spawn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              (sp := sp) (sp_user := sp_user) SchInSp FunInSp ConcInSp
          · rw [Iris.Std.lookup_insert_ne hspawn] at Hfn
            by_cases hinner : fname.funid (fn_name SchHdr._spawn.{g}) = fn
            · rw [← hinner]
              exact simF_inner_spawn (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) (sp := sp) (sp_user := sp_user) SchInSp FunInSp
            · rw [Iris.Std.lookup_singleton_ne hinner] at Hfn
              cases Hfn

@[rocq_alias SchIA.ctxr]
theorem ctxr (sp sp_user : specmap.{g+1} «Σ»)
    (SchInGlobal : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        sp_user (⊤ : CoPset) ⊆ sp)
    (UserInGlobal : sp_user ⊆ sp)
    (ConcInGlobal : sp.2 = true) :
    SchA.init_cond (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ⊢@{iProp «Σ»}
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (SchIMod (Γ := Γ) (α := α) (β := β) (τ := τ))
        (SchAMod (Γ := Γ) (α := α) (β := β) (τ := τ) sp_user sp) := by
  iintro INIT
  iapply (main_adequacy (τ := τ)
    (SchIMod (Γ := Γ) (α := α) (β := β) (τ := τ))
    (SchAMod (Γ := Γ) (α := α) (β := β) (τ := τ) sp_user sp))
  iapply (sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (sp := sp) (sp_user := sp_user) SchInGlobal UserInGlobal ConcInGlobal)
  iexact INIT

end SchIA

end
end CRIS
