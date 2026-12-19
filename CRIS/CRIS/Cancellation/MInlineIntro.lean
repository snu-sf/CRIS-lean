/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.MInline
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.ISimFacts
public import CRIS.Simulations.CtxRefine.ClosedAdequacy
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Inlining introduction for cancellation (CRIS port)

Lean port of `theories/cancellation/MInlineIntro.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

noncomputable section

attribute [local instance_reducible] IstEq MInline.inline inline_fsem triggerUB unwrapU

universe g u

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable {α : GAT.t.{g+1}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{g+1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

private def inline_intro_mask_check (msk : emask.{g} «Σ») (X : Type (g+1))
    (ev : crisE.{g} «Σ» X) : Bool :=
  msk X ev || SB.msk_default X ev

private theorem inline_intro_sandbox_trigger_id {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {X : Type (g+1)} (ev : E X)
    (h :
      inline_intro_mask_check msk X
        (subevent (E := E) (F := crisE.{g} «Σ») X ev) = true) :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev) =
      trigger (E := E) (F := crisE.{g} «Σ») X ev := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp only [inline_intro_mask_check] at h
  simp [h, SBRed.ret]

private theorem inline_intro_vis_crisE_ag_assume_src
    (msk : emask.{g} «Σ») {R : Type r} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R) :
    (Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (agE.Assume P))
        (fun _ => SB.sandbox msk it)) =
      msim_assume_src (P := P)
        (fun _ => SB.sandbox msk it) := by
  simp only [msim_assume_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_vis_crisE_ag_assume_tgt
    (msk : emask.{g} «Σ») {R : Type r} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R) :
    (Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (agE.Assume P))
        (fun _ => SB.sandbox msk it)) =
      msim_assume_tgt (P := P)
        (fun _ => SB.sandbox msk it) := by
  simp only [msim_assume_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_ag_assume_true_src
    (msk : emask.{g} «Σ») {R : Type r} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (agE.Assume P)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (agE.Assume P)) (fun _ => it)) =
      msim_assume_src (P := P)
        (fun _ => SB.sandbox msk it) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  exact inline_intro_vis_crisE_ag_assume_src msk P it

private theorem inline_intro_sandbox_ag_assume_true_tgt
    (msk : emask.{g} «Σ») {R : Type r} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (agE.Assume P)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (agE.Assume P)) (fun _ => it)) =
      msim_assume_tgt (P := P)
        (fun _ => SB.sandbox msk it) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  exact inline_intro_vis_crisE_ag_assume_tgt msk P it

private theorem inline_intro_mask_check_ag_assume_res
    (msk : emask.{g} «Σ») (a : GRAUR «Σ») :
    inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (agE.AssumeRes a)) = true := by
  simp [inline_intro_mask_check, SB.msk_default, subevent_ag_cris_eq]

private theorem inline_intro_mask_check_ag_guarantee
    (msk : emask.{g} «Σ») (P : iProp «Σ») :
    inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (agE.Guarantee P)) = true := by
  simp [inline_intro_mask_check, SB.msk_default, subevent_ag_cris_eq]

private theorem inline_intro_sandbox_ag_assume_res_src
    (msk : emask.{g} «Σ») {R : Type _} (a : GRAUR «Σ»)
    (ktr : EventUnit.{g} →
      itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
            (EventUnit.{g}) (agE.AssumeRes a)) ktr) =
      msim_assume_res_src a
        (fun u => SB.sandbox msk (ktr u)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp [SB.msk_default, subevent_ag_cris_eq]
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_assume_res_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]
  congr with x

private theorem inline_intro_sandbox_ag_assume_res_tgt
    (msk : emask.{g} «Σ») {R : Type _} (a : GRAUR «Σ»)
    (ktr : EventUnit.{g} →
      itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
            (EventUnit.{g}) (agE.AssumeRes a)) ktr) =
      msim_assume_res_tgt a
        (fun u => SB.sandbox msk (ktr u)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp [SB.msk_default, subevent_ag_cris_eq]
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_assume_res_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]
  congr with x

private theorem inline_intro_sandbox_ag_guarantee_src
    (msk : emask.{g} «Σ») {R : Type r} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (agE.Guarantee P)) (fun _ => it)) =
      msim_guarantee_src P
        (fun _ => SB.sandbox msk it) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp [SB.msk_default, subevent_ag_cris_eq]
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_guarantee_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]
  rfl

private theorem inline_intro_sandbox_ag_guarantee_tgt
    (msk : emask.{g} «Σ») {R : Type r} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (agE.Guarantee P)) (fun _ => it)) =
      msim_guarantee_tgt P
        (fun _ => SB.sandbox msk it) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp [SB.msk_default, subevent_ag_cris_eq]
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_guarantee_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]
  rfl

private theorem inline_intro_sandbox_call_call_true_src
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} →
      itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (Any.t.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (Any.t.{g}) (callE.Call fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            (Any.t.{g}) (callE.Call fn arg)) ktr) =
      msim_call_src fn arg
        (fun v => SB.sandbox msk
          (ktr v)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_call_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_call_call_true_tgt
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} →
      itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (Any.t.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (Any.t.{g}) (callE.Call fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            (Any.t.{g}) (callE.Call fn arg)) ktr) =
      msim_call_tgt fn arg
        (fun v => SB.sandbox msk
          (ktr v)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_call_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_call_spawn_true_src
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventNat.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (EventNat.{g}) (callE.Spawn fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            (EventNat.{g}) (callE.Spawn fn arg)) ktr) =
      msim_spawn_src fn arg
        (fun tid => SB.sandbox msk
          (ktr tid)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_spawn_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_call_spawn_true_tgt
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventNat.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (EventNat.{g}) (callE.Spawn fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            (EventNat.{g}) (callE.Spawn fn arg)) ktr) =
      msim_spawn_tgt fn arg
        (fun tid => SB.sandbox msk
          (ktr tid)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_spawn_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_call_yield_true_src
    (msk : emask.{g} «Σ») {R : Type _} (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (callE.Yield tid)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            (EventUnit.{g}) (callE.Yield tid)) ktr) =
      msim_yield_src tid
        (fun u => SB.sandbox msk (ktr u)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_yield_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_call_yield_true_tgt
    (msk : emask.{g} «Σ») {R : Type _} (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (callE.Yield tid)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            (EventUnit.{g}) (callE.Yield tid)) ktr) =
      msim_yield_tgt tid
        (fun u => SB.sandbox msk (ktr u)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_yield_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_call_gettid_true_src
    (msk : emask.{g} «Σ») {R : Type _}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventNat.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (EventNat.{g}) callE.GetTid) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            (EventNat.{g}) callE.GetTid) ktr) =
      msim_gettid_src
        (fun tid => SB.sandbox msk
          (ktr tid)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_gettid_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_call_gettid_true_tgt
    (msk : emask.{g} «Σ») {R : Type _}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventNat.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (EventNat.{g}) callE.GetTid) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            (EventNat.{g}) callE.GetTid) ktr) =
      msim_gettid_tgt
        (fun tid => SB.sandbox msk
          (ktr tid)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_gettid_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_trigger_false
    (msk : emask.{g} «Σ») {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    {X : Type (g+1)} (ev : E X)
    (h : inline_intro_mask_check msk X
      (subevent (E := E) (F := crisE.{g} «Σ») X ev) = false) :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev) =
      impossibleU (E := crisE.{g} «Σ») (A := X) := by
  unfold itreeS.trigger ITree.trigger impossibleU
  rw [SBRed.vis]
  simp only [inline_intro_mask_check] at h
  rw [h]
  simp [itreeS.vis]
  rw [bind_trigger_vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
    (coreE.Take (EventProp.{g} False))
    (fun h : EventProp.{g} False =>
      (False.elim h.down.down : itree (crisE.{g} «Σ») X))]

private theorem inline_intro_inline_impossibleU
    (prog : String → fbody.{g} «Σ») {A : Type _} :
    inline_body prog (impossibleU (E := crisE.{g} «Σ») (A := A)) =
      impossibleU (E := crisE.{g} «Σ») (A := A) := by
  unfold impossibleU
  rw [MIRed.core (prog := prog) (ev := coreE.Take (EventProp.{g} False))
    (ktr := fun h : EventProp.{g} False =>
      (False.elim h.down.down : itree (crisE.{g} «Σ») A))]
  apply congrArg
  funext h
  exact False.elim h.down.down

private theorem inline_intro_sandbox_top_impossibleU
    (scp : List String) {A : Type _} :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (impossibleU (E := crisE.{g} «Σ») (A := A)) =
      impossibleU (E := crisE.{g} «Σ») (A := A) := by
  unfold impossibleU
  rw [SBRed.bind]
  rw [inline_intro_sandbox_trigger_id
    (msk_scp scp (msk_true («Σ» := «Σ»)))
    (coreE.Take (EventProp.{g} False))
    (by simp [inline_intro_mask_check, SB.msk_default, subevent_core_cris_eq])]
  apply congrArg
  funext h
  exact False.elim h.down.down

private theorem inline_intro_sandboxed_prog_lookup_none
    (md : Mod.t.{g} «Σ») (fn : String) (arg : Any.t.{g})
    (FIND : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = none) :
    sandboxed_prog md fn arg =
      impossibleU (E := crisE.{g} «Σ») (A := Any.t.{g}) := by
  unfold sandboxed_prog
  rw [lookup_omap_id, FIND]
  simp [unwrapU, impossibleU_bind]

private theorem inline_intro_sandboxed_prog_lookup_some_none
    (md : Mod.t.{g} «Σ») (fn : String) (arg : Any.t.{g})
    (FIND :
      PartialMap.get? (Mod.fnsems md) (fname.funid fn) =
        some (none : Option (mod_fnsem.{g} «Σ»))) :
    sandboxed_prog md fn arg =
      impossibleU (E := crisE.{g} «Σ») (A := Any.t.{g}) := by
  unfold sandboxed_prog
  rw [lookup_omap_id, FIND]
  simp [unwrapU, impossibleU_bind]

private theorem inline_intro_sandboxed_prog_lookup_some
    (md : Mod.t.{g} «Σ») (fn : String) (arg : Any.t.{g})
    (kb : mod_fnsem.{g} «Σ»)
    (FIND : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = some (some kb)) :
    sandboxed_prog md fn arg =
      SB.sandbox_body kb arg := by
  unfold sandboxed_prog
  rw [lookup_omap_id, FIND]
  simp [unwrapU, itreeS.bind_ret_l]

private theorem inline_intro_inline_sandbox_event_false_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») {X : Type (g+1)} {R : Type _}
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»] (ev : E X)
    (ktr : X → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk X
      (subevent (E := E) (F := crisE.{g} «Σ») X ev) = false) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := E) (F := crisE.{g} «Σ») X ev) ktr))) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) := by
  rw [SBRed.bind]
  rw [inline_intro_sandbox_trigger_false msk ev Hmask]
  rw [impossibleU_bind]
  rw [inline_intro_inline_impossibleU prog]
  rw [inline_intro_sandbox_top_impossibleU (scp := scp)]
  rfl

private theorem inline_intro_inline_sandbox_ag_assume_true_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (P : iProp «Σ»)
    (it : Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (agE.Assume P)) = true) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (agE.Assume P)) (fun _ => it)))) =
      msim_assume_src (P := P)
        (fun _ => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk it)))) := by
  rw [inline_intro_sandbox_ag_assume_true_src msk P it Hmask]
  unfold msim_assume_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
              (EventUnit.{g}) (agE.Assume P))
            (fun x : EventUnit.{g} =>
              (fun _ : EventUnit.{g} =>
                SB.sandbox msk it)
                  x))) =
      ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (agE.Assume P))
        (fun _ : EventUnit.{g} =>
          Tau
            (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
                (SB.sandbox msk it))))
  rw [MIRed.ag (prog := prog) (ev := agE.Assume P)
    (ktr := fun _ : EventUnit.{g} =>
      SB.sandbox msk it)]
  rw [inline_intro_sandbox_ag_assume_true_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) P
    (Tau (inline_body prog
      (SB.sandbox msk it)))]
  · unfold msim_assume_src
    rw [SBRed.tau]
  · rfl

private theorem inline_intro_inline_sandbox_ag_assume_res_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (a : GRAUR «Σ»)
    (ktr : EventUnit.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (agE.AssumeRes a)) ktr))) =
      msim_assume_res_src a
        (fun u => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk
        (ktr u))))) := by
  rw [inline_intro_sandbox_ag_assume_res_src msk a ktr]
  unfold msim_assume_res_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
              (EventUnit.{g}) (agE.AssumeRes a))
            (fun x : EventUnit.{g} =>
              (fun u : EventUnit.{g} =>
                SB.sandbox msk
                  (ktr u)) x))) =
      ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (agE.AssumeRes a))
        (fun u : EventUnit.{g} =>
          Tau
            (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
                (SB.sandbox msk
        (ktr u)))))
  rw [MIRed.ag (prog := prog) (ev := agE.AssumeRes a)
    (ktr := fun u : EventUnit.{g} =>
      SB.sandbox msk
        (ktr u))]
  rw [inline_intro_sandbox_ag_assume_res_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) a
    (fun u : EventUnit.{g} =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr u))))]
  unfold msim_assume_res_src
  simp only [SBRed.tau]

private theorem inline_intro_inline_sandbox_ag_guarantee_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (P : iProp «Σ»)
    (it : Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (agE.Guarantee P)) (fun _ => it)))) =
      msim_guarantee_src P
        (fun _ => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk it)))) := by
  rw [inline_intro_sandbox_ag_guarantee_src msk P it]
  unfold msim_guarantee_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
              (EventUnit.{g}) (agE.Guarantee P))
            (fun x : EventUnit.{g} =>
              (fun _ : EventUnit.{g} =>
                SB.sandbox msk it)
                  x))) =
      ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (agE.Guarantee P))
        (fun _ : EventUnit.{g} =>
          Tau
            (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
                (SB.sandbox msk it))))
  rw [MIRed.ag (prog := prog) (ev := agE.Guarantee P)
    (ktr := fun _ : EventUnit.{g} =>
      SB.sandbox msk it)]
  rw [inline_intro_sandbox_ag_guarantee_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) P
    (Tau (inline_body prog
      (SB.sandbox msk it)))]
  unfold msim_guarantee_src
  rw [SBRed.tau]

private theorem inline_intro_inline_sandbox_call_call_true_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (Any.t.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (Any.t.{g}) (callE.Call fn arg)) = true) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
                (Any.t.{g}) (callE.Call fn arg)) ktr))) =
      Tau (SB.sandbox
        (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (prog fn arg)
            (fun x : Any.t.{g} =>
              Tau (SB.sandbox msk
        (ktr x)))))) := by
  rw [inline_intro_sandbox_call_call_true_src msk fn arg ktr Hmask]
  unfold msim_call_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
              (Any.t.{g}) (callE.Call fn arg))
            (fun x : Any.t.{g} =>
              SB.sandbox msk
        (ktr x)))) =
      Tau (SB.sandbox
        (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (prog fn arg)
            (fun x : Any.t.{g} =>
              Tau (SB.sandbox msk
        (ktr x))))))
  rw [MIRed.call (prog := prog) (fn := fn) (arg := arg)
    (ktr := fun x : Any.t.{g} =>
      SB.sandbox msk
        (ktr x))]
  rw [SBRed.tau]

private theorem inline_intro_inline_sandbox_call_spawn_true_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (EventNat.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (EventNat.{g}) (callE.Spawn fn arg)) = true) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
                (EventNat.{g}) (callE.Spawn fn arg)) ktr))) =
      msim_spawn_src fn arg
        (fun tid => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk
        (ktr tid))))) := by
  rw [inline_intro_sandbox_call_spawn_true_src msk fn arg ktr Hmask]
  unfold msim_spawn_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
              (EventNat.{g}) (callE.Spawn fn arg))
            (fun x : EventNat.{g} =>
              (fun x : EventNat.{g} =>
                SB.sandbox msk
                  (ktr x)) x))) =
      ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) (callE.Spawn fn arg))
        (fun x : EventNat.{g} =>
          Tau
            (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
                (SB.sandbox msk
        (ktr x)))))
  rw [MIRed.spawn (prog := prog) (fn := fn) (args := arg)
    (ktr := fun x : EventNat.{g} =>
      SB.sandbox msk
        (ktr x))]
  rw [inline_intro_sandbox_call_spawn_true_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) fn arg
    (fun x : EventNat.{g} =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr x))))]
  · unfold msim_spawn_src
    simp [SBRed.tau]
  · simp only [inline_intro_mask_check, msk_scp, msk_true, subevent_call_cris_eq]

private theorem inline_intro_sandbox_pg_sput_true_src
    (msk : emask.{g} «Σ») {R : Type _}
    (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (pgE.SPut k v)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
            (EventUnit.{g}) (pgE.SPut k v)) ktr) =
      msim_sput_src k v
        (fun u => SB.sandbox msk (ktr u)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_sput_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_pg_sput_true_tgt
    (msk : emask.{g} «Σ») {R : Type _}
    (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (pgE.SPut k v)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
            (EventUnit.{g}) (pgE.SPut k v)) ktr) =
      msim_sput_tgt k v
        (fun u => SB.sandbox msk (ktr u)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_sput_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_pg_sget_true_src
    (msk : emask.{g} «Σ») {R : Type _} (k : key)
    (ktr : Any.t.{g} →
      itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (Any.t.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (Any.t.{g}) (pgE.SGet k)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
            (Any.t.{g}) (pgE.SGet k)) ktr) =
      msim_sget_src k
        (fun v => SB.sandbox msk
          (ktr v)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_sget_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_pg_sget_true_tgt
    (msk : emask.{g} «Σ») {R : Type _} (k : key)
    (ktr : Any.t.{g} →
      itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (Any.t.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (Any.t.{g}) (pgE.SGet k)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
            (Any.t.{g}) (pgE.SGet k)) ktr) =
      msim_sget_tgt k
        (fun v => SB.sandbox msk
          (ktr v)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_sget_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_core_choose_src
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
            X (coreE.Choose X)) ktr) =
      msim_choose_src (X := X)
        (fun x => SB.sandbox msk
          (ktr x)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_choose_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]
  rw [subevent_core_cris_eq]

private theorem inline_intro_sandbox_core_choose_tgt
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
            X (coreE.Choose X)) ktr) =
      msim_choose_tgt (X := X)
        (fun x => SB.sandbox msk
          (ktr x)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_choose_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]
  rw [subevent_core_cris_eq]

private theorem inline_intro_sandbox_core_take_true_src
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk X
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X
        (coreE.Take X)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
            X (coreE.Take X)) ktr) =
      msim_take_src (X := X)
        (fun x => SB.sandbox msk
          (ktr x)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_take_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_core_take_true_tgt
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk X
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X
        (coreE.Take X)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
            X (coreE.Take X)) ktr) =
      msim_take_tgt (X := X)
        (fun x => SB.sandbox msk
          (ktr x)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_take_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_core_io_true_src
    (msk : emask.{g} «Σ») {R : Type _} {O I : Type (g+1)}
    (fn : String) (arg : O)
    (ktr : I → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (I)
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (I) (coreE.IO (O := O) (I := I) fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
            (I) (coreE.IO (O := O) (I := I) fn arg)) ktr) =
      msim_io_src (I := O) (O := I) fn arg
        (fun v => SB.sandbox msk
          (ktr v)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_io_src, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_core_io_true_tgt
    (msk : emask.{g} «Σ») {R : Type _} {O I : Type (g+1)}
    (fn : String) (arg : O)
    (ktr : I → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk (I)
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (I) (coreE.IO (O := O) (I := I) fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
            (I) (coreE.IO (O := O) (I := I) fn arg)) ktr) =
      msim_io_tgt (I := O) (O := I) fn arg
        (fun v => SB.sandbox msk
          (ktr v)) := by
  rw [SBRed.bind]
  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
  simp only [inline_intro_mask_check] at Hmask
  rw [Hmask]
  simp
  simp only [itreeS.bind_vis, itreeS.bind_ret_l, SBRed.ret]
  simp only [msim_io_tgt, itreeS.trigger, ITree.trigger, itreeS.bind_vis,
    itreeS.bind_ret_l]

private theorem inline_intro_sandbox_bind_event_false_src
    (msk : emask.{g} «Σ») {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    {X : Type (g+1)} {R : Type _} (ev : E X)
    (ktr : X → itree (crisE.{g} «Σ») R)
    (Hmask : inline_intro_mask_check msk X
      (subevent (E := E) (F := crisE.{g} «Σ») X ev) = false) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := E) (F := crisE.{g} «Σ») X ev) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) := by
  rw [SBRed.bind]
  rw [inline_intro_sandbox_trigger_false msk ev Hmask]
  rw [impossibleU_bind]
  rfl

private theorem inline_intro_inline_sandbox_pg_sput_true_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (pgE.SPut k v)) = true)
    (Htop : inline_intro_mask_check (msk_scp scp (msk_true («Σ» := «Σ»))) (EventUnit.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (pgE.SPut k v)) = true) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (pgE.SPut k v)) ktr))) =
      msim_sput_src k v
        (fun u => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk
        (ktr u))))) := by
  rw [inline_intro_sandbox_pg_sput_true_src msk k v ktr Hmask]
  unfold msim_sput_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
              (EventUnit.{g}) (pgE.SPut k v))
            (fun x : EventUnit.{g} =>
              (fun u : EventUnit.{g} =>
                SB.sandbox msk
                  (ktr u)) x))) =
      ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (pgE.SPut k v))
        (fun u : EventUnit.{g} =>
          Tau
            (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
                (SB.sandbox msk
        (ktr u)))))
  rw [MIRed.pg (prog := prog) (ev := pgE.SPut k v)
    (ktr := fun u : EventUnit.{g} =>
      SB.sandbox msk
        (ktr u))]
  rw [inline_intro_sandbox_pg_sput_true_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) k v
    (fun u : EventUnit.{g} =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr u)))) Htop]
  unfold msim_sput_src
  simp only [SBRed.tau]

private theorem inline_intro_inline_sandbox_pg_sput_top_false_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (pgE.SPut k v)) = true)
    (Htop : inline_intro_mask_check (msk_scp scp (msk_true («Σ» := «Σ»))) (EventUnit.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (pgE.SPut k v)) = false) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (pgE.SPut k v)) ktr))) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) := by
  rw [inline_intro_sandbox_pg_sput_true_src msk k v ktr Hmask]
  unfold msim_sput_src
  rw [MIRed.pg (prog := prog) (ev := pgE.SPut k v)
    (ktr := fun u : EventUnit.{g} =>
      SB.sandbox msk
        (ktr u))]
  rw [inline_intro_sandbox_bind_event_false_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) (pgE.SPut k v)
    (fun u : EventUnit.{g} =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr u)))) Htop]

private theorem inline_intro_inline_sandbox_pg_sget_true_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (k : key)
    (ktr : Any.t.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (Any.t.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (Any.t.{g}) (pgE.SGet k)) = true)
    (Htop : inline_intro_mask_check (msk_scp scp (msk_true («Σ» := «Σ»))) (Any.t.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (Any.t.{g}) (pgE.SGet k)) = true) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (Any.t.{g}) (pgE.SGet k)) ktr))) =
      msim_sget_src k
        (fun v => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk
        (ktr v))))) := by
  rw [inline_intro_sandbox_pg_sget_true_src msk k ktr Hmask]
  unfold msim_sget_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
              (Any.t.{g}) (pgE.SGet k))
            (fun x : Any.t.{g} =>
              (fun x : Any.t.{g} =>
                SB.sandbox msk
                  (ktr x)) x))) =
      ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          (Any.t.{g}) (pgE.SGet k))
        (fun x : Any.t.{g} =>
          Tau
            (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
                (SB.sandbox msk
        (ktr x)))))
  rw [MIRed.pg (prog := prog) (ev := pgE.SGet k)
    (ktr := fun x : Any.t.{g} =>
      SB.sandbox msk
        (ktr x))]
  rw [inline_intro_sandbox_pg_sget_true_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) k
    (fun x : Any.t.{g} =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr x)))) Htop]
  · unfold msim_sget_src
    simp [SBRed.tau]

private theorem inline_intro_inline_sandbox_pg_sget_top_false_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (k : key)
    (ktr : Any.t.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (Any.t.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (Any.t.{g}) (pgE.SGet k)) = true)
    (Htop : inline_intro_mask_check (msk_scp scp (msk_true («Σ» := «Σ»))) (Any.t.{g})
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
        (Any.t.{g}) (pgE.SGet k)) = false) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
                (Any.t.{g}) (pgE.SGet k)) ktr))) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) := by
  rw [inline_intro_sandbox_pg_sget_true_src msk k ktr Hmask]
  unfold msim_sget_src
  rw [MIRed.pg (prog := prog) (ev := pgE.SGet k)
    (ktr := fun x : Any.t.{g} =>
      SB.sandbox msk
        (ktr x))]
  rw [inline_intro_sandbox_bind_event_false_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) (pgE.SGet k)
    (fun x : Any.t.{g} =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr x)))) Htop]

private theorem inline_intro_inline_sandbox_core_choose_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (X : Type (g+1))
    (ktr : X →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
                X (coreE.Choose X)) ktr))) =
      msim_choose_src (X := X)
        (fun x => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk
        (ktr x))))) := by
  rw [inline_intro_sandbox_core_choose_src msk X ktr]
  unfold msim_choose_src
  rw [MIRed.core (prog := prog) (ev := coreE.Choose (X))
    (ktr := fun x : X =>
      SB.sandbox msk
        (ktr x))]
  rw [inline_intro_sandbox_core_choose_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) (X)
    (fun x : X =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr x))))]
  · unfold msim_choose_src
    simp [SBRed.tau]

private theorem inline_intro_inline_sandbox_core_take_true_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (X : Type (g+1))
    (ktr : X →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk X
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Take X)) =
        true) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
                X (coreE.Take X)) ktr))) =
      msim_take_src (X := X)
        (fun x => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk
        (ktr x))))) := by
  rw [inline_intro_sandbox_core_take_true_src msk X ktr Hmask]
  unfold msim_take_src
  rw [MIRed.core (prog := prog) (ev := coreE.Take (X))
    (ktr := fun x : X =>
      SB.sandbox msk
        (ktr x))]
  rw [inline_intro_sandbox_core_take_true_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) (X)
    (fun x : X =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr x))))]
  · unfold msim_take_src
    simp [SBRed.tau]
  · simp only [inline_intro_mask_check, msk_scp, msk_true, subevent_core_cris_eq]

private theorem inline_intro_inline_sandbox_core_io_true_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») {O I : Type (g+1)} (fn : String) (arg : O)
    (ktr : I →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (I)
      (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (I) (coreE.IO (O := O) (I := I) fn arg)) = true) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
                (I) (coreE.IO (O := O) (I := I) fn arg)) ktr))) =
      msim_io_src (I := O) (O := I) fn arg
        (fun ret => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk
        (ktr ret))))) := by
  rw [inline_intro_sandbox_core_io_true_src msk fn arg ktr Hmask]
  unfold msim_io_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
              (I) (coreE.IO (O := O) (I := I) fn arg))
            (fun x : I =>
              (fun x : I =>
                SB.sandbox msk
                  (ktr x)) x))) =
      ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          (I) (coreE.IO (O := O) (I := I) fn arg))
        (fun x : I =>
          Tau
            (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
                (SB.sandbox msk
        (ktr x)))))
  rw [MIRed.core (prog := prog) (ev := coreE.IO (O := O) (I := I) fn arg)
    (ktr := fun x : I =>
      SB.sandbox msk
        (ktr x))]
  rw [inline_intro_sandbox_core_io_true_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) fn arg
    (fun x : I =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr x))))]
  · unfold msim_io_src
    simp [SBRed.tau]
  · simp only [inline_intro_mask_check, msk_scp, msk_true, subevent_core_cris_eq]

private theorem inline_intro_inline_sandbox_call_yield_true_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ») (tid : Nat)
    (ktr : EventUnit.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (EventUnit.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (EventUnit.{g}) (callE.Yield tid)) = true) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (callE.Yield tid)) ktr))) =
      msim_yield_src tid
        (fun u => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk
        (ktr u))))) := by
  rw [inline_intro_sandbox_call_yield_true_src msk tid ktr Hmask]
  unfold msim_yield_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
              (EventUnit.{g}) (callE.Yield tid))
            (fun x : EventUnit.{g} =>
              (fun x : EventUnit.{g} =>
                SB.sandbox msk
                  (ktr x)) x))) =
      ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (callE.Yield tid))
        (fun x : EventUnit.{g} =>
          Tau
            (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
                (SB.sandbox msk
        (ktr x)))))
  rw [MIRed.yield (prog := prog) (tid := tid)
    (ktr := fun x : EventUnit.{g} =>
      SB.sandbox msk
        (ktr x))]
  rw [inline_intro_sandbox_call_yield_true_src
    (msk_scp scp (msk_true («Σ» := «Σ»))) tid
    (fun x : EventUnit.{g} =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr x))))]
  · unfold msim_yield_src
    simp [SBRed.tau]
  · simp only [inline_intro_mask_check, msk_scp, msk_true, subevent_call_cris_eq]

private theorem inline_intro_inline_sandbox_call_gettid_true_src
    (scp : List String) (prog : String → fbody.{g} «Σ»)
    (msk : emask.{g} «Σ»)
    (ktr : EventNat.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hmask : inline_intro_mask_check msk (EventNat.{g})
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        (EventNat.{g}) callE.GetTid) = true) :
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (SB.sandbox msk
            (ITree.bind
              (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
                (EventNat.{g}) callE.GetTid) ktr))) =
      msim_gettid_src
        (fun tid => Tau
          (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
              (SB.sandbox msk
        (ktr tid))))) := by
  rw [inline_intro_sandbox_call_gettid_true_src msk ktr Hmask]
  unfold msim_gettid_src
  change
    SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
          (ITree.bind
            (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
              (EventNat.{g}) callE.GetTid)
            (fun x : EventNat.{g} =>
              (fun x : EventNat.{g} =>
                SB.sandbox msk
                  (ktr x)) x))) =
      ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) callE.GetTid)
        (fun x : EventNat.{g} =>
          Tau
            (SB.sandbox (msk_scp scp (msk_true («Σ» := «Σ»)))
        (inline_body prog
                (SB.sandbox msk
        (ktr x)))))
  rw [MIRed.gettid (prog := prog)
    (ktr := fun x : EventNat.{g} =>
      SB.sandbox msk
        (ktr x))]
  rw [inline_intro_sandbox_call_gettid_true_src
    (msk_scp scp (msk_true («Σ» := «Σ»)))
    (fun x : EventNat.{g} =>
      Tau (inline_body prog
        (SB.sandbox msk
          (ktr x))))]
  · unfold msim_gettid_src
    simp [SBRed.tau]
  · simp only [inline_intro_mask_check, msk_scp, msk_true, subevent_call_cris_eq]

private theorem inline_intro_fsem [STATE : stateGS «Σ»]
    (md : Mod.t.{g} «Σ») (f : mod_fnsem.{g} «Σ»)
    (SCOPED :
      (∀ k v, f.1 EventUnit.{g}
          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
            EventUnit.{g} (pgE.SPut k v)) = true → k.scope ∈ Mod.scopes md) ∧
      (∀ k, f.1 Any.t.{g}
          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
            Any.t.{g} (pgE.SGet k)) = true → k.scope ∈ Mod.scopes md)) :
    ⊢@{iProp «Σ»} isim_fsem (Γ := Γ) (α := α) (β := β)
      (sandbox_fnsemmap (Mod.fnsems (MInline.inline md)))
      (sandbox_fnsemmap (Mod.fnsems md))
      (IstEq (STATE := STATE) md)
      (SB.sandbox_body (inline_fsem md f))
      (SB.sandbox_body f) := by
  iunfold isim_fsem
  iintro !# %arg IST Hwinv
  rcases f with ⟨msk, bd⟩
  unfold SB.sandbox_body inline_fsem
  dsimp
  dsimp [SB.sandbox_body]
  let top : emask.{g} «Σ» := msk_scp (Mod.scopes md) msk_true
  let A : Type _ := Bool × Bool × emask.{g} «Σ» ×
    Citree.{g} (crisE.{g} «Σ») Any.t.{g}
  let P : A → iProp «Σ» := fun _ => iprop(IstEq (STATE := STATE) md ∗ winv (∅, ∅))
  refine (isim_coind
    (fl_src := sandbox_fnsemmap (Mod.fnsems (MInline.inline md)))
    (fl_tgt := sandbox_fnsemmap (Mod.fnsems md))
    (Ist := IstEq (STATE := STATE) md) (grel := ibot)
    (A := A) (P := P)
    (RsA := fun _ => Any.t.{g})
    (RtA := fun _ => Any.t.{g})
    (RRA := fun _ => ist_with_eq (IstEq (STATE := STATE) md))
    (psA := fun a => a.2.1) (ptA := fun a => a.1)
    (srcA := fun a =>
      SB.sandbox top
        (inline_body (sandboxed_prog md)
          (SB.sandbox a.2.2.1 a.2.2.2)))
    (tgtA := fun a => SB.sandbox a.2.2.1 a.2.2.2) ?_
    (false, false, msk, bd arg))
  intro g0 LE CIH a
  rcases a with ⟨pt, ps, msk0, it⟩
  dsimp [P]
  rcases case_itrH (R := Any.t.{g}) it with
    ⟨v, Hit⟩ | ⟨it_tau, Hit⟩ | Hrest
  · rw [Hit]
    rw [SBRed.ret, MIRed.ret, SBRed.ret]
    iintro H
    icases H with ⟨IST, Hwinv⟩
    istep
    iunfold ist_with_eq
    isplitl []
    · ipure_intro
      rfl
    · iexact IST
  · rw [Hit]
    rw [SBRed.tau, MIRed.tau, SBRed.tau, SBRed.tau]
    iintro H
    icases H with ⟨IST, Hwinv⟩
    isteps_s
    isteps_t
    iapply isim_progress
    iapply (CIH (false, false, msk0, it_tau))
    isplitl [IST]
    · iexact IST
    · iexact Hwinv
  · rcases Hrest with ⟨P0, it', Hit⟩ | Hrest
    · rw [Hit]
      by_cases Hmask :
          inline_intro_mask_check msk0 (EventUnit.{g})
            (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
              (EventUnit.{g}) (agE.Assume P0)) = true
      · rw [inline_intro_inline_sandbox_ag_assume_true_src
          (scp := Mod.scopes md) (prog := sandboxed_prog md)
          (msk := msk0) (P := P0) (it := it') Hmask]
        rw [inline_intro_sandbox_ag_assume_true_tgt msk0 P0 it' Hmask]
        iintro H
        icases H with ⟨IST, Hwinv⟩
        istep_s
        istep_s
        iforce_t
        isplitl [ASM]
        · iexact ASM
        · iapply isim_progress
          iapply (CIH (false, false, msk0, it'))
          isplitl [IST]
          · iexact IST
          · iexact Hwinv
      · have HmaskFalse :
            inline_intro_mask_check msk0 (EventUnit.{g})
              (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (agE.Assume P0)) = false := by
          cases h : inline_intro_mask_check msk0 (EventUnit.{g})
              (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                (EventUnit.{g}) (agE.Assume P0)) <;>
            simp_all
        rw [inline_intro_inline_sandbox_event_false_src
          (scp := Mod.scopes md) (prog := sandboxed_prog md)
          (msk := msk0) (E := agE.{g} «Σ») (X := EventUnit.{g})
          (ev := agE.Assume P0) (ktr := fun _ => it') HmaskFalse]
        iintro H
        icases H with ⟨IST, Hwinv⟩
        istep_s
        exact False.elim _q.down.down
    · rcases Hrest with ⟨a, ktr, Hit⟩ | Hrest
      · rw [Hit]
        rw [inline_intro_inline_sandbox_ag_assume_res_src
          (scp := Mod.scopes md) (prog := sandboxed_prog md)
          (msk := msk0) (a := a) (ktr := ktr)]
        rw [inline_intro_sandbox_ag_assume_res_tgt msk0 a ktr]
        iintro H
        icases H with ⟨IST, Hwinv⟩
        istep_s
        istep_s
        iforce_t
        isplitl [ASM]
        · iexact ASM
        · iapply isim_progress
          iapply (CIH (false, false, msk0, ktr PUnit.unit))
          isplitl [IST]
          · iexact IST
          · iexact Hwinv
      · rcases Hrest with ⟨P1, it'', Hit⟩ | Hrest
        · rw [Hit]
          rw [inline_intro_inline_sandbox_ag_guarantee_src
            (scp := Mod.scopes md) (prog := sandboxed_prog md)
            (msk := msk0) (P := P1) (it := it'')]
          rw [inline_intro_sandbox_ag_guarantee_tgt msk0 P1 it'']
          iintro H
          icases H with ⟨IST, Hwinv⟩
          istep_t
          iforce_s
          isplitl [GRT]
          · iexact GRT
          · istep_s
            iapply isim_progress
            iapply (CIH (false, false, msk0, it''))
            isplitl [IST]
            · iexact IST
            · iexact Hwinv
        · rcases Hrest with ⟨V, c, ktr, Hit⟩ | Hrest
          · cases c with
            | Call fn arg =>
                rw [Hit]
                by_cases Hmask :
                    inline_intro_mask_check msk0 (Any.t.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (Any.t.{g}) (callE.Call fn arg)) = true
                · rw [inline_intro_inline_sandbox_call_call_true_src
                    (scp := Mod.scopes md) (prog := sandboxed_prog md)
                    (msk := msk0) (fn := fn) (arg := arg) (ktr := ktr) Hmask]
                  rw [inline_intro_sandbox_call_call_true_tgt msk0 fn arg ktr Hmask]
                  iintro H
                  icases H with ⟨IST, Hwinv⟩
                  istep_s
                  cases hfind : PartialMap.get? (Mod.fnsems md) (fname.funid fn) with
                  | none =>
                      rw [inline_intro_sandboxed_prog_lookup_none md fn arg hfind]
                      rw [impossibleU_bind]
                      rw [inline_intro_inline_impossibleU]
                      rw [inline_intro_sandbox_top_impossibleU (scp := Mod.scopes md)]
                      iapply isim_triggerUB_src_trigger
                  | some opt =>
                      cases opt with
                      | none =>
                          rw [inline_intro_sandboxed_prog_lookup_some_none md fn arg hfind]
                          rw [impossibleU_bind]
                          rw [inline_intro_inline_impossibleU]
                          rw [inline_intro_sandbox_top_impossibleU (scp := Mod.scopes md)]
                          iapply isim_triggerUB_src_trigger
                      | some kb =>
                          rcases kb with ⟨msk1, bd0⟩
                          rw [inline_intro_sandboxed_prog_lookup_some md fn arg (msk1, bd0) hfind]
                          iapply isim_inline_tgt
                          · rw [sandbox_fnsemmap_lookup, hfind]
                            rfl
                          · rw [MIRed.bind]
                            rw [SBRed.bind]
                            ihave ⟨HwinvBody, HwinvCont⟩ :=
                              winv_split_empty (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                                ((∅, ∅) : CoPset × CoPset) $$ Hwinv
                            iapply (isim_bind
                              (QQ := ist_with_eq (IstEq (STATE := STATE) md)))
                            isplitl [IST HwinvBody]
                            · unfold SB.sandbox_body
                              dsimp
                              iapply isim_progress
                              iapply (CIH (false, false, msk1, bd0 arg))
                              isplitl [IST]
                              · iexact IST
                              · iexact HwinvBody
                            · iintro %ret_src %ret_tgt Hret
                              iunfold ist_with_eq in Hret
                              icases Hret with ⟨%Hret, IST⟩
                              subst ret_tgt
                              rw [MIRed.tau]
                              rw [SBRed.tau]
                              rw [SBRed.tau]
                              istep_s
                              istep_s
                              istep_t
                              iapply isim_progress
                              iapply (CIH (false, false, msk0, ktr ret_src))
                              isplitl [IST]
                              · iexact IST
                              · iexact HwinvCont
                · have HmaskFalse :
                      inline_intro_mask_check msk0 (Any.t.{g})
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          (Any.t.{g}) (callE.Call fn arg)) = false := by
                    cases h : inline_intro_mask_check msk0 (Any.t.{g})
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          (Any.t.{g}) (callE.Call fn arg)) <;>
                      first | rfl | exact False.elim (Hmask h)
                  rw [inline_intro_inline_sandbox_event_false_src
                    (scp := Mod.scopes md) (prog := sandboxed_prog md)
                    (msk := msk0) (E := callE.{g}) (X := Any.t.{g})
                    (ev := callE.Call fn arg) (ktr := ktr) HmaskFalse]
                  iintro H
                  icases H with ⟨IST, Hwinv⟩
                  istep_s
                  exact False.elim _q.down.down
            | Spawn fn arg =>
                rw [Hit]
                by_cases Hmask :
                    inline_intro_mask_check msk0 (EventNat.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventNat.{g}) (callE.Spawn fn arg)) = true
                · rw [inline_intro_inline_sandbox_call_spawn_true_src
                    (scp := Mod.scopes md) (prog := sandboxed_prog md)
                    (msk := msk0) (fn := fn) (arg := arg) (ktr := ktr) Hmask]
                  rw [inline_intro_sandbox_call_spawn_true_tgt msk0 fn arg ktr Hmask]
                  iintro H
                  icases H with ⟨IST, Hwinv⟩
                  ispawn as (tid)
                  istep_s
                  iapply isim_progress
                  iapply (CIH (false, false, msk0,
                    ktr tid))
                  isplitl [IST]
                  · iexact IST
                  · iexact Hwinv
                · have HmaskFalse :
                      inline_intro_mask_check msk0 (EventNat.{g})
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          (EventNat.{g}) (callE.Spawn fn arg)) = false := by
                    cases h : inline_intro_mask_check msk0 (EventNat.{g})
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          (EventNat.{g}) (callE.Spawn fn arg)) <;> simp_all
                  rw [inline_intro_inline_sandbox_event_false_src
                    (scp := Mod.scopes md) (prog := sandboxed_prog md)
                    (msk := msk0) (E := callE.{g}) (X := EventNat.{g})
                    (ev := callE.Spawn fn arg) (ktr := ktr) HmaskFalse]
                  iintro H
                  icases H with ⟨IST, Hwinv⟩
                  istep_s
                  exact False.elim _q.down.down
            | Yield tid =>
                rw [Hit]
                by_cases Hmask :
                    inline_intro_mask_check msk0 (EventUnit.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventUnit.{g}) (callE.Yield tid)) = true
                · rw [inline_intro_inline_sandbox_call_yield_true_src
                    (scp := Mod.scopes md) (prog := sandboxed_prog md)
                    (msk := msk0) (tid := tid) (ktr := ktr) Hmask]
                  rw [inline_intro_sandbox_call_yield_true_tgt msk0 tid ktr Hmask]
                  iintro H
                  icases H with ⟨IST, Hwinv⟩
                  iapply isim_yield
                  isplitl [IST]
                  · iexact IST
                  · iintro IST
                    istep_s
                    iapply isim_progress
                    iapply (CIH (false, false, msk0, ktr PUnit.unit))
                    isplitl [IST]
                    · iexact IST
                    · iexact Hwinv
                · have HmaskFalse :
                      inline_intro_mask_check msk0 (EventUnit.{g})
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          (EventUnit.{g}) (callE.Yield tid)) = false := by
                    cases h : inline_intro_mask_check msk0 (EventUnit.{g})
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          (EventUnit.{g}) (callE.Yield tid)) <;> simp_all
                  rw [inline_intro_inline_sandbox_event_false_src
                    (scp := Mod.scopes md) (prog := sandboxed_prog md)
                    (msk := msk0) (E := callE.{g}) (X := EventUnit.{g})
                    (ev := callE.Yield tid) (ktr := ktr) HmaskFalse]
                  iintro H
                  icases H with ⟨IST, Hwinv⟩
                  istep_s
                  exact False.elim _q.down.down
            | GetTid =>
                rw [Hit]
                by_cases Hmask :
                    inline_intro_mask_check msk0 (EventNat.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventNat.{g}) callE.GetTid) = true
                · rw [inline_intro_inline_sandbox_call_gettid_true_src
                    (scp := Mod.scopes md) (prog := sandboxed_prog md)
                    (msk := msk0) (ktr := ktr) Hmask]
                  rw [inline_intro_sandbox_call_gettid_true_tgt msk0 ktr Hmask]
                  iintro H
                  icases H with ⟨IST, Hwinv⟩
                  istep as (tid)
                  istep_s
                  iapply isim_progress
                  iapply (CIH (false, false, msk0,
                    ktr tid))
                  isplitl [IST]
                  · iexact IST
                  · iexact Hwinv
                · have HmaskFalse :
                      inline_intro_mask_check msk0 (EventNat.{g})
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          (EventNat.{g}) callE.GetTid) = false := by
                    cases h : inline_intro_mask_check msk0 (EventNat.{g})
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          (EventNat.{g}) callE.GetTid) <;> simp_all
                  rw [inline_intro_inline_sandbox_event_false_src
                    (scp := Mod.scopes md) (prog := sandboxed_prog md)
                    (msk := msk0) (E := callE.{g}) (X := EventNat.{g})
                    (ev := callE.GetTid) (ktr := ktr) HmaskFalse]
                  iintro H
                  icases H with ⟨IST, Hwinv⟩
                  istep_s
                  exact False.elim _q.down.down
          · rcases Hrest with ⟨V, s, ktr, Hit⟩ | Hrest
            · cases s with
              | SPut k v =>
                  rw [Hit]
                  by_cases Hmask :
                      inline_intro_mask_check msk0 (EventUnit.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (EventUnit.{g}) (pgE.SPut k v)) = true
                  · by_cases Htop :
                        inline_intro_mask_check (msk_scp (Mod.scopes md) (msk_true («Σ» := «Σ»)))
                          (EventUnit.{g})
                          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                            (EventUnit.{g}) (pgE.SPut k v)) = true
                    · rw [inline_intro_inline_sandbox_pg_sput_true_src
                        (scp := Mod.scopes md) (prog := sandboxed_prog md)
                        (msk := msk0) (k := k) (v := v) (ktr := ktr) Hmask Htop]
                      rw [inline_intro_sandbox_pg_sput_true_tgt msk0 k v ktr Hmask]
                      iintro H
                      icases H with ⟨IST, Hwinv⟩
                      unfold msim_sput_src msim_sput_tgt
                      iapply (isim_sput_eq
                        (STATE := STATE)
                        (fl_s := sandbox_fnsemmap
                          (Mod.fnsems (MInline.inline md)))
                        (fl_t := sandbox_fnsemmap (Mod.fnsems md))
                        (S := LawfulSet.ofList (Mod.scopes md))
                        (g := g0)
                        (RR := ist_with_eq (IstEq (STATE := STATE) md))
                        (ps := ps) (pt := pt) (k := k) (v' := v)
                        (k_s := fun u : EventUnit.{g} =>
                          Tau (SB.sandbox top
                            (inline_body (sandboxed_prog md)
                              (SB.sandbox msk0 (ktr u)))))
                        (k_t := fun u : EventUnit.{g} =>
                          SB.sandbox msk0 (ktr u)))
                      · simp [inline_intro_mask_check, msk_scp,
                          SB.msk_default, subevent_pg_cris_eq] at Htop
                        rw [← LawfulSet.mem_ofList]
                        exact (bool_decide_eq_true _).mp Htop
                      · isplitl [IST]
                        · iexact IST
                        · iintro IST
                          istep_s
                          iapply isim_progress
                          iapply (CIH (false, false, msk0, ktr PUnit.unit))
                          isplitl [IST]
                          · iexact IST
                          · iexact Hwinv
                    · have HtopFalse :
                          inline_intro_mask_check
                            (msk_scp (Mod.scopes md) (msk_true («Σ» := «Σ»)))
                            (EventUnit.{g})
                            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                              (EventUnit.{g}) (pgE.SPut k v)) = false := by
                        cases h : inline_intro_mask_check
                            (msk_scp (Mod.scopes md) (msk_true («Σ» := «Σ»)))
                            (EventUnit.{g})
                            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                              (EventUnit.{g}) (pgE.SPut k v)) <;> simp_all
                      rw [inline_intro_inline_sandbox_pg_sput_top_false_src
                        (scp := Mod.scopes md) (prog := sandboxed_prog md)
                        (msk := msk0) (k := k) (v := v) (ktr := ktr) Hmask
                        HtopFalse]
                      iintro H
                      icases H with ⟨IST, Hwinv⟩
                      istep_s
                      exact False.elim _q.down.down
                  · have HmaskFalse :
                        inline_intro_mask_check msk0 (EventUnit.{g})
                          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                            (EventUnit.{g}) (pgE.SPut k v)) = false := by
                      cases h : inline_intro_mask_check msk0 (EventUnit.{g})
                          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                            (EventUnit.{g}) (pgE.SPut k v)) <;> simp_all
                    rw [inline_intro_inline_sandbox_event_false_src
                      (scp := Mod.scopes md) (prog := sandboxed_prog md)
                      (msk := msk0) (E := pgE.{g}) (X := EventUnit.{g})
                      (ev := pgE.SPut k v) (ktr := ktr) HmaskFalse]
                    iintro H
                    icases H with ⟨IST, Hwinv⟩
                    istep_s
                    exact False.elim _q.down.down
              | SGet k =>
                  rw [Hit]
                  by_cases Hmask :
                      inline_intro_mask_check msk0 (Any.t.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (Any.t.{g}) (pgE.SGet k)) = true
                  · by_cases Htop :
                        inline_intro_mask_check (msk_scp (Mod.scopes md) (msk_true («Σ» := «Σ»)))
                          (Any.t.{g})
                          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                            (Any.t.{g}) (pgE.SGet k)) = true
                    · rw [inline_intro_inline_sandbox_pg_sget_true_src
                        (scp := Mod.scopes md) (prog := sandboxed_prog md)
                        (msk := msk0) (k := k) (ktr := ktr) Hmask Htop]
                      rw [inline_intro_sandbox_pg_sget_true_tgt msk0 k ktr Hmask]
                      iintro H
                      icases H with ⟨IST, Hwinv⟩
                      unfold msim_sget_src msim_sget_tgt
                      iapply (isim_sget_eq _ _ _
                        (S := LawfulSet.ofList (Mod.scopes md)))
                      · simp [inline_intro_mask_check, msk_scp,
                          SB.msk_default, subevent_pg_cris_eq] at Htop
                        rw [← LawfulSet.mem_ofList]
                        exact (bool_decide_eq_true _).mp Htop
                      · isplitl [IST]
                        · iexact IST
                        · iintro %v IST
                          istep_s
                          iapply isim_progress
                          iapply (CIH (false, false, msk0, ktr v))
                          isplitl [IST]
                          · iexact IST
                          · iexact Hwinv
                    · have HtopFalse :
                          inline_intro_mask_check
                            (msk_scp (Mod.scopes md) (msk_true («Σ» := «Σ»)))
                            (Any.t.{g})
                            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                              (Any.t.{g}) (pgE.SGet k)) = false := by
                        cases h : inline_intro_mask_check
                            (msk_scp (Mod.scopes md) (msk_true («Σ» := «Σ»)))
                            (Any.t.{g})
                            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                              (Any.t.{g}) (pgE.SGet k)) <;> simp_all
                      rw [inline_intro_inline_sandbox_pg_sget_top_false_src
                        (scp := Mod.scopes md) (prog := sandboxed_prog md)
                        (msk := msk0) (k := k) (ktr := ktr) Hmask HtopFalse]
                      iintro H
                      icases H with ⟨IST, Hwinv⟩
                      istep_s
                      exact False.elim _q.down.down
                  · have HmaskFalse :
                        inline_intro_mask_check msk0 (Any.t.{g})
                          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                            (Any.t.{g}) (pgE.SGet k)) = false := by
                        cases h : inline_intro_mask_check msk0 (Any.t.{g})
                            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                              (Any.t.{g}) (pgE.SGet k)) <;>
                          first | rfl | exact False.elim (Hmask h)
                    rw [inline_intro_inline_sandbox_event_false_src
                      (scp := Mod.scopes md) (prog := sandboxed_prog md)
                      (msk := msk0) (E := pgE.{g}) (X := Any.t.{g})
                      (ev := pgE.SGet k) (ktr := ktr) HmaskFalse]
                    iintro H
                    icases H with ⟨IST, Hwinv⟩
                    istep_s
                    exact False.elim _q.down.down
            · rcases Hrest with ⟨V, ev, ktr, Hit⟩
              cases ev with
              | Choose =>
                  rw [Hit]
                  rw [inline_intro_inline_sandbox_core_choose_src
                    (scp := Mod.scopes md) (prog := sandboxed_prog md)
                    (msk := msk0) (X := V) (ktr := ktr)]
                  rw [inline_intro_sandbox_core_choose_tgt msk0 V ktr]
                  iintro H
                  icases H with ⟨IST, Hwinv⟩
                  istep_t
                  iforce_s _q
                  istep_s
                  iapply isim_progress
                  iapply (CIH (false, false, msk0, ktr _q))
                  isplitl [IST]
                  · iexact IST
                  · iexact Hwinv
              | Take =>
                  rw [Hit]
                  by_cases Hmask :
                      inline_intro_mask_check msk0 V
                        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
                          V (coreE.Take V)) = true
                  · rw [inline_intro_inline_sandbox_core_take_true_src
                      (scp := Mod.scopes md) (prog := sandboxed_prog md)
                      (msk := msk0) (X := V) (ktr := ktr) Hmask]
                    rw [inline_intro_sandbox_core_take_true_tgt msk0 V ktr Hmask]
                    iintro H
                    icases H with ⟨IST, Hwinv⟩
                    istep_s
                    iforce_t _q
                    istep_s
                    iapply isim_progress
                    iapply (CIH (false, false, msk0, ktr _q))
                    isplitl [IST]
                    · iexact IST
                    · iexact Hwinv
                  · have HmaskFalse :
                        inline_intro_mask_check msk0 V
                          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
                            V (coreE.Take V)) = false := by
                        cases h : inline_intro_mask_check msk0 V
                            (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
                              V (coreE.Take V)) <;>
                          first | rfl | exact False.elim (Hmask h)
                    rw [inline_intro_inline_sandbox_event_false_src
                      (scp := Mod.scopes md) (prog := sandboxed_prog md)
                      (msk := msk0) (E := coreE.{g}) (X := V)
                      (ev := coreE.Take V) (ktr := ktr) HmaskFalse]
                    iintro H
                    icases H with ⟨IST, Hwinv⟩
                    istep_s
                    exact False.elim _q.down.down
              | IO fn arg =>
                  rw [Hit]
                  by_cases Hmask :
                      inline_intro_mask_check msk0 V
                        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
                          V (coreE.IO fn arg)) = true
                  · rw [inline_intro_inline_sandbox_core_io_true_src
                      (scp := Mod.scopes md) (prog := sandboxed_prog md)
                      (msk := msk0) (fn := fn) (arg := arg) (ktr := ktr) Hmask]
                    rw [inline_intro_sandbox_core_io_true_tgt msk0 fn arg ktr Hmask]
                    iintro H
                    icases H with ⟨IST, Hwinv⟩
                    istep as (ret)
                    istep_s
                    iapply isim_progress
                    iapply (CIH (false, false, msk0, ktr ret))
                    isplitl [IST]
                    · iexact IST
                    · iexact Hwinv
                  · have HmaskFalse :
                        inline_intro_mask_check msk0 V
                          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
                            V (coreE.IO fn arg)) = false := by
                      cases h : inline_intro_mask_check msk0 V
                          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
                            V (coreE.IO fn arg)) <;>
                        first | rfl | exact False.elim (Hmask h)
                    rw [inline_intro_inline_sandbox_event_false_src
                      (scp := Mod.scopes md) (prog := sandboxed_prog md)
                      (msk := msk0) (E := coreE.{g}) (X := V)
                      (ev := coreE.IO fn arg) (ktr := ktr)
                      HmaskFalse]
                    iintro H
                    icases H with ⟨IST, Hwinv⟩
                    istep_s
                    exact False.elim _q.down.down

@[rocq_alias inline_intro_fun]
private theorem inline_intro_fun [STATE : stateGS «Σ»] (md : Mod.t.{g} «Σ») (fn : fname) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β) contextuality.closed
      (MInline.inline md) md (IstEq (STATE := STATE) md) fn := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [← (ISim.fnsem_ext_closed _ _).mp EXTS] at Hfs ⊢
  rw [← (ISim.fnsem_ext_closed _ _).mp EXTT]
  rw [sandbox_fnsemmap_lookup] at Hfs
  unfold MInline.inline Mod.fnsems at Hfs
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at Hfs
  cases Hfind : (Mod.fnsems md)[fn]? with
  | none =>
      simp [Hfind] at Hfs
  | some opt =>
      cases opt with
      | none =>
          simp [Hfind] at Hfs
      | some f =>
          rcases f with ⟨msk, body⟩
          simp [Hfind, inline_fsem] at Hfs
          subst fs
          iexists SB.sandbox_body (msk, body)
          isplitl []
          · ipure_intro
            rw [sandbox_fnsemmap_lookup]
            change ((Mod.fnsems md)[fn]?).bind (Option.map SB.sandbox_body) =
              some (SB.sandbox_body (msk, body))
            simp [Hfind]
          · have Hlookup :
                PartialMap.get? (omap_id (Mod.fnsems md)) fn =
                  some (msk, body) := by
              rw [lookup_omap_id]
              change ((Mod.fnsems md)[fn]?).bind id = some (msk, body)
              rw [Hfind]
              rfl
            have SCOPED :=
              Mod.well_scoped_fns md fn (msk, body) Hlookup
            iapply (inline_intro_fsem (Γ := Γ) (α := α) (β := β)
              (STATE := STATE) md (msk, body) SCOPED)

@[rocq_alias inline_intro]
theorem inline_intro (md : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.closed (MInline.inline md) md := by
  iunfold ISim.t
  iintro %STATE
  iexists (IstEq (STATE := STATE) md)
  isplitl []
  · iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      exact List.Subperm.refl (Mod.scopes md)
    · iintro SRC TGT
      ihave EQ := (state_eq_init_same (STATE := STATE)
        (LawfulSet.ofList (Mod.scopes md)) (Mod.initial_st md)) $$ SRC TGT
      iexact EQ
  · iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · intro fn v Hv
        change (Mod.fnsems (MInline.inline md))[fn]? = some v at Hv
        unfold MInline.inline Mod.fnsems at Hv
        simp only [Std.ExtTreeMap.getElem?_map] at Hv
        cases Hfn : (Mod.fnsems md)[fn]? with
        | none => simp [Hfn] at Hv
        | some opt =>
            cases opt with
            | none =>
                have Hbad :
                    (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
                  WF.wf_fns fn none (by
                    simpa [PartialMap.get?] using Hfn)
                simp at Hbad
            | some f =>
                simp [Hfn] at Hv
                subst v
                rfl
      · intro fn Hfn
        rw [elem_of_dom] at Hfn ⊢
        simpa [MInline.inline, Mod.fnsems, PartialMap.get?,
          Std.ExtTreeMap.getElem?_map] using Hfn
    · iintro %fn %Hfn
      iapply (inline_intro_fun (Γ := Γ) (α := α) (β := β) (STATE := STATE) md fn)

end

end CRIS
