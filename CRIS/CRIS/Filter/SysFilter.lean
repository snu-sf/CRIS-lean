/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Filter.CallFilter

@[expose] public section

/-! # System-event filter

Lean port of `theories/filter/SysFilter.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace SFilter

universe g u

variable {«Σ» : GRA.{g+1}}

private structure FilterIntroState.{uF} (sigma : GRA.{uF+1}) where
  itr : Citree.{uF} (crisE.{uF} sigma) Any.t.{uF}
  ps : Bool
  pt : Bool

/-- Coq `SFilter.msk_filter_out`. -/
@[rocq_alias SFilter.msk_filter_out]
def msk_filter_out (msk : emask.{g} «Σ») : emask.{g} «Σ» :=
  fun X e => (! msk_sys X e) && msk X e

def filter_fnsem (x : mod_fnsem.{g} «Σ») : mod_fnsem.{g} «Σ» :=
  (msk_filter_out x.1, x.2)

/-- Coq `SFilter.filter`. -/
@[rocq_alias SFilter.filter]
def filter (m : Mod.t.{g} «Σ») : Mod.t.{g} «Σ» :=
  { scopes := Mod.scopes m
    fnsems := Std.ExtTreeMap.map (fun _ => Option.map filter_fnsem) (Mod.fnsems m)
    initial_st := Mod.initial_st m
    sorted_scopes := Mod.sorted_scopes m
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
      cases hfn : (Mod.fnsems m)[fno]? with
      | none =>
          simp [hfn] at hx
      | some opt =>
          cases opt with
          | none =>
              simp [hfn] at hx
          | some sm =>
              simp [hfn, filter_fnsem] at hx
              subst x
              have hlookup : PartialMap.get? (omap_id (Mod.fnsems m)) fno = some sm := by
                rw [lookup_omap_id]
                simp [PartialMap.get?, hfn]
              exact Mod.well_scoped_fns m fno sm hlookup
    well_scoped_init := Mod.well_scoped_init m
    nodup_init := Mod.nodup_init m }

@[simp] theorem filter_scopes (m : Mod.t.{g} «Σ») :
    Mod.scopes (filter m) = Mod.scopes m := rfl

@[simp] theorem filter_initial_st (m : Mod.t.{g} «Σ») :
    Mod.initial_st (filter m) = Mod.initial_st m := rfl

@[simp] theorem filter_fnsems (m : Mod.t.{g} «Σ») :
    Mod.fnsems (filter m) =
      Std.ExtTreeMap.map (fun _ => Option.map filter_fnsem) (Mod.fnsems m) := rfl

private theorem msk_and_filter_out (msk : emask.{g} «Σ») :
    msk_and msk (msk_filter_out msk) = msk_filter_out msk := by
  funext X e
  cases e with
  | inl1 ag =>
      simp [msk_and, msk_filter_out, msk_sys]
  | inr1 rest =>
      cases rest with
      | inl1 c =>
          cases c with
          | Call fn arg =>
              cases h : msk Any.t.{g}
                (sum1.inr1 (sum1.inl1 (callE.Call fn arg)) :
                    crisE.{g} «Σ» Any.t.{g}) <;>
                simp [msk_and, msk_filter_out, msk_sys, h]
          | Spawn fn arg =>
              simp [msk_and, msk_filter_out, msk_sys]
          | Yield tid =>
              simp [msk_and, msk_filter_out, msk_sys]
          | GetTid =>
              simp [msk_and, msk_filter_out, msk_sys]
      | inr1 rest =>
          cases rest with
          | inl1 pg =>
              simp [msk_and, msk_filter_out, msk_sys]
          | inr1 core =>
              simp [msk_and, msk_filter_out, msk_sys]

private theorem msk_filter_out_call (msk : emask.{g} «Σ») (fn : String)
    (arg : Any.t.{g}) :
    (msk_filter_out msk) Any.t.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) =
      msk Any.t.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) := by
  simp [msk_filter_out, msk_sys, subevent_call_cris_eq]

private theorem msk_filter_out_spawn (msk : emask.{g} «Σ») (fn : String)
    (arg : Any.t.{g}) :
    (msk_filter_out msk) EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) = false := by
  simp [msk_filter_out, msk_sys, subevent_call_cris_eq]

private theorem msk_filter_out_yield (msk : emask.{g} «Σ») (tid : Nat) :
    (msk_filter_out msk) EventUnit.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) = false := by
  simp [msk_filter_out, msk_sys, subevent_call_cris_eq]

private theorem msk_filter_out_gettid (msk : emask.{g} «Σ») :
    (msk_filter_out msk) EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) = false := by
  simp [msk_filter_out, msk_sys, subevent_call_cris_eq]

private noncomputable def sfilter_mask_check (msk : emask.{g} «Σ») (X : Type (g+1))
    (ev : crisE.{g} «Σ» X) : Bool :=
  msk X ev || SB.msk_default X ev

private theorem sandbox_event_pass
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {R : Type _} {V : Type (g+1)}
    (ev : E V) (ktr : V → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk V
        (subevent (E := E) (F := crisE.{g} «Σ») V ev) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := E) (F := crisE.{g} «Σ») V ev) ktr) =
      ITree.bind (trigger (E := E) (F := crisE.{g} «Σ») V ev)
        (fun x => SB.sandbox msk (ktr x)) := by
  rw [SBRed.bind]
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp only [sfilter_mask_check] at Hpass
  rw [Hpass]
  simp [SBRed.ret, itreeS.bind_vis, itreeS.bind_ret_l]

private theorem sandbox_event_false_src
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {R : Type _} {V : Type (g+1)}
    (ev : E V) (ktr : V → itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk V
        (subevent (E := E) (F := crisE.{g} «Σ») V ev) = false) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := E) (F := crisE.{g} «Σ») V ev) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) := by
  rw [SBRed.bind]
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp only [sfilter_mask_check] at Hfail
  rw [Hfail]
  unfold itreeS.vis msim_take_src itreeS.trigger ITree.trigger
  simp [itreeS.bind_vis, itreeS.bind_ret_l]
  congr
  funext v
  exact False.elim v.down.down

private theorem sandbox_ag_assume_true_src
    (msk : emask.{g} «Σ») {R : Type _} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) (fun _ : EventUnit.{g} => it)) =
      msim_assume_src (P := P) (fun _ => SB.sandbox msk it) := by
  rw [sandbox_event_pass msk (agE.Assume P) (fun _ : EventUnit.{g} => it) Hpass]
  unfold msim_assume_src
  rfl

private theorem sandbox_ag_assume_true_tgt
    (msk : emask.{g} «Σ») {R : Type _} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) (fun _ : EventUnit.{g} => it)) =
      msim_assume_tgt (P := P) (fun _ => SB.sandbox msk it) := by
  rw [sandbox_event_pass msk (agE.Assume P) (fun _ : EventUnit.{g} => it) Hpass]
  unfold msim_assume_tgt
  rfl

private theorem sandbox_ag_assume_false_src
    (msk : emask.{g} «Σ») {R : Type _} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) (fun _ : EventUnit.{g} => it)) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk (agE.Assume P) (fun _ : EventUnit.{g} => it) Hfail

private theorem sandbox_ag_assume_false_tgt
    (msk : emask.{g} «Σ») {R : Type _} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) (fun _ : EventUnit.{g} => it)) =
      msim_take_tgt (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) := by
  rw [sandbox_event_false_src msk (agE.Assume P) (fun _ : EventUnit.{g} => it) Hfail]
  rfl

private theorem sandbox_ag_assume_res_src
    (msk : emask.{g} «Σ») {R : Type _} (a : GRAUR «Σ»)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes a)) ktr) =
      msim_assume_res_src (fmr := a)
        (fun u => SB.sandbox msk (ktr u)) := by
  have Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes a)) = true := by
    simp [sfilter_mask_check, SB.msk_default, subevent_ag_cris_eq]
  rw [sandbox_event_pass msk (agE.AssumeRes a) ktr Hpass]
  unfold msim_assume_res_src
  congr

private theorem sandbox_ag_assume_res_tgt
    (msk : emask.{g} «Σ») {R : Type _} (a : GRAUR «Σ»)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes a)) ktr) =
      msim_assume_res_tgt (fmr := a)
        (fun u => SB.sandbox msk (ktr u)) := by
  have Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes a)) = true := by
    simp [sfilter_mask_check, SB.msk_default, subevent_ag_cris_eq]
  rw [sandbox_event_pass msk (agE.AssumeRes a) ktr Hpass]
  unfold msim_assume_res_tgt
  congr

private theorem sandbox_ag_guarantee_src
    (msk : emask.{g} «Σ») {R : Type _} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) (fun _ : EventUnit.{g} => it)) =
      msim_guarantee_src (P := P) (fun _ => SB.sandbox msk it) := by
  have Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) = true := by
    simp [sfilter_mask_check, SB.msk_default, subevent_ag_cris_eq]
  rw [sandbox_event_pass msk (agE.Guarantee P) (fun _ : EventUnit.{g} => it) Hpass]
  unfold msim_guarantee_src
  rfl

private theorem sandbox_ag_guarantee_tgt
    (msk : emask.{g} «Σ») {R : Type _} (P : iProp «Σ»)
    (it : itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) (fun _ : EventUnit.{g} => it)) =
      msim_guarantee_tgt (P := P) (fun _ => SB.sandbox msk it) := by
  have Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) = true := by
    simp [sfilter_mask_check, SB.msk_default, subevent_ag_cris_eq]
  rw [sandbox_event_pass msk (agE.Guarantee P) (fun _ : EventUnit.{g} => it) Hpass]
  unfold msim_guarantee_tgt
  rfl

private theorem sandbox_call_call_true_src
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk Any.t.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) ktr) =
      msim_call_src (fn := fn) (varg := arg) (fun v => SB.sandbox msk (ktr v)) := by
  rw [sandbox_event_pass msk (callE.Call fn arg) ktr Hpass]
  rfl

private theorem sandbox_call_call_true_tgt
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk Any.t.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) ktr) =
      msim_call_tgt (fn := fn) (varg := arg) (fun v => SB.sandbox msk (ktr v)) := by
  rw [sandbox_event_pass msk (callE.Call fn arg) ktr Hpass]
  rfl

private theorem sandbox_call_call_false_src
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk Any.t.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk (callE.Call fn arg) ktr Hfail

private theorem sandbox_call_spawn_true_src
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) ktr) =
      msim_spawn_src (fn := fn) (varg := arg)
        (fun tid => SB.sandbox msk (ktr tid)) := by
  rw [sandbox_event_pass msk (callE.Spawn fn arg) ktr Hpass]
  unfold msim_spawn_src
  congr

private theorem sandbox_call_spawn_true_tgt
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) ktr) =
      msim_spawn_tgt (fn := fn) (varg := arg)
        (fun tid => SB.sandbox msk (ktr tid)) := by
  rw [sandbox_event_pass msk (callE.Spawn fn arg) ktr Hpass]
  unfold msim_spawn_tgt
  congr

private theorem sandbox_call_spawn_false_src
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk (callE.Spawn fn arg) ktr Hfail

private theorem sandbox_call_yield_true_src
    (msk : emask.{g} «Σ») {R : Type _} (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) ktr) =
      msim_yield_src (tid := tid) (fun u => SB.sandbox msk (ktr u)) := by
  rw [sandbox_event_pass msk (callE.Yield tid) ktr Hpass]
  unfold msim_yield_src
  congr

private theorem sandbox_call_yield_true_tgt
    (msk : emask.{g} «Σ») {R : Type _} (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) ktr) =
      msim_yield_tgt (tid := tid) (fun u => SB.sandbox msk (ktr u)) := by
  rw [sandbox_event_pass msk (callE.Yield tid) ktr Hpass]
  unfold msim_yield_tgt
  congr

private theorem sandbox_call_yield_false_src
    (msk : emask.{g} «Σ») {R : Type _} (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk (callE.Yield tid) ktr Hfail

private theorem sandbox_call_gettid_true_src
    (msk : emask.{g} «Σ») {R : Type _}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) ktr) =
      msim_gettid_src (fun tid => SB.sandbox msk (ktr tid)) := by
  rw [sandbox_event_pass msk callE.GetTid ktr Hpass]
  unfold msim_gettid_src
  congr

private theorem sandbox_call_gettid_true_tgt
    (msk : emask.{g} «Σ») {R : Type _}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) ktr) =
      msim_gettid_tgt (fun tid => SB.sandbox msk (ktr tid)) := by
  rw [sandbox_event_pass msk callE.GetTid ktr Hpass]
  unfold msim_gettid_tgt
  congr

private theorem sandbox_call_gettid_false_src
    (msk : emask.{g} «Σ») {R : Type _}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk callE.GetTid ktr Hfail

private theorem sandbox_pg_sput_true_src
    (msk : emask.{g} «Σ») {R : Type _}
    (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (pgE.SPut k v)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (pgE.SPut k v)) ktr) =
      msim_sput_src k v (fun u => SB.sandbox msk (ktr u)) := by
  rw [sandbox_event_pass msk (pgE.SPut k v) ktr Hpass]
  unfold msim_sput_src
  congr

private theorem sandbox_pg_sput_true_tgt
    (msk : emask.{g} «Σ») {R : Type _}
    (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (pgE.SPut k v)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (pgE.SPut k v)) ktr) =
      msim_sput_tgt k v (fun u => SB.sandbox msk (ktr u)) := by
  rw [sandbox_event_pass msk (pgE.SPut k v) ktr Hpass]
  unfold msim_sput_tgt
  congr

private theorem sandbox_pg_sput_false_src
    (msk : emask.{g} «Σ») {R : Type _}
    (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk EventUnit.{g}
        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (pgE.SPut k v)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (pgE.SPut k v)) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk (pgE.SPut k v) ktr Hfail

private theorem sandbox_pg_sget_true_src
    (msk : emask.{g} «Σ») {R : Type _} (k : key)
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk Any.t.{g}
        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (pgE.SGet k)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (pgE.SGet k)) ktr) =
      msim_sget_src k (fun v => SB.sandbox msk (ktr v)) := by
  rw [sandbox_event_pass msk (pgE.SGet k) ktr Hpass]
  rfl

private theorem sandbox_pg_sget_true_tgt
    (msk : emask.{g} «Σ») {R : Type _} (k : key)
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk Any.t.{g}
        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (pgE.SGet k)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (pgE.SGet k)) ktr) =
      msim_sget_tgt k (fun v => SB.sandbox msk (ktr v)) := by
  rw [sandbox_event_pass msk (pgE.SGet k) ktr Hpass]
  rfl

private theorem sandbox_pg_sget_false_src
    (msk : emask.{g} «Σ») {R : Type _} (k : key)
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk Any.t.{g}
        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (pgE.SGet k)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (pgE.SGet k)) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk (pgE.SGet k) ktr Hfail

private theorem sandbox_core_choose_src
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Choose X)) ktr) =
      msim_choose_src (X := X) (fun x => SB.sandbox msk (ktr x)) := by
  have Hpass :
      sfilter_mask_check msk X
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Choose X)) = true := by
    simp [sfilter_mask_check, SB.msk_default, subevent_core_cris_eq]
  rw [sandbox_event_pass msk (coreE.Choose X) ktr Hpass]
  rfl

private theorem sandbox_core_choose_tgt
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk
        (ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Choose X)) ktr) =
      msim_choose_tgt (X := X) (fun x => SB.sandbox msk (ktr x)) := by
  have Hpass :
      sfilter_mask_check msk X
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Choose X)) = true := by
    simp [sfilter_mask_check, SB.msk_default, subevent_core_cris_eq]
  rw [sandbox_event_pass msk (coreE.Choose X) ktr Hpass]
  rfl

private theorem sandbox_core_take_true_src
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk X
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Take X)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Take X)) ktr) =
      msim_take_src (X := X) (fun x => SB.sandbox msk (ktr x)) := by
  rw [sandbox_event_pass msk (coreE.Take X) ktr Hpass]
  rfl

private theorem sandbox_core_take_true_tgt
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk X
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Take X)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Take X)) ktr) =
      msim_take_tgt (X := X) (fun x => SB.sandbox msk (ktr x)) := by
  rw [sandbox_event_pass msk (coreE.Take X) ktr Hpass]
  rfl

private theorem sandbox_core_take_false_src
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk X
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Take X)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Take X)) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk (coreE.Take X) ktr Hfail

private theorem sandbox_core_io_true_src
    (msk : emask.{g} «Σ») {R : Type _} {O I : Type (g+1)}
    (fn : String) (arg : O)
    (ktr : I → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk I
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          I (coreE.IO (O := O) (I := I) fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          I (coreE.IO (O := O) (I := I) fn arg)) ktr) =
      msim_io_src (fn := fn) (varg := arg) (fun ret => SB.sandbox msk (ktr ret)) := by
  rw [sandbox_event_pass msk (coreE.IO (O := O) (I := I) fn arg) ktr Hpass]
  rfl

private theorem sandbox_core_io_true_tgt
    (msk : emask.{g} «Σ») {R : Type _} {O I : Type (g+1)}
    (fn : String) (arg : O)
    (ktr : I → itree (crisE.{g} «Σ») R)
    (Hpass :
      sfilter_mask_check msk I
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          I (coreE.IO (O := O) (I := I) fn arg)) = true) :
    SB.sandbox msk
        (ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          I (coreE.IO (O := O) (I := I) fn arg)) ktr) =
      msim_io_tgt (fn := fn) (varg := arg) (fun ret => SB.sandbox msk (ktr ret)) := by
  rw [sandbox_event_pass msk (coreE.IO (O := O) (I := I) fn arg) ktr Hpass]
  rfl

private theorem sandbox_core_io_false_src
    (msk : emask.{g} «Σ») {R : Type _} {O I : Type (g+1)}
    (fn : String) (arg : O)
    (ktr : I → itree (crisE.{g} «Σ») R)
    (Hfail :
      sfilter_mask_check msk I
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          I (coreE.IO (O := O) (I := I) fn arg)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          I (coreE.IO (O := O) (I := I) fn arg)) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk (coreE.IO (O := O) (I := I) fn arg) ktr Hfail


attribute [local instance_reducible] filter IstEq

set_option maxHeartbeats 1200000 in
@[rocq_alias SFilter.sim_filter_intro]
theorem sim_filter_intro {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    (m : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ISim.t contextuality.open (filter m) m (IstEq m) := by
  cStartModSim
  · rename_i _ _ _ STATE
    irename: state_init_src _ _ STATE => SRC
    irename: state_init_tgt _ _ STATE => TGT
    ihave EQ := (state_eq_init_same (STATE := STATE)
      (LawfulSet.ofList (Mod.scopes m)) (Mod.initial_st m)) $$ SRC TGT
    iexact EQ
  · rename_i _ _ Hwf
    intro k v hlookup
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hlookup
    cases h : (Mod.fnsems m)[k]? with
    | none =>
        simp [h] at hlookup
    | some opt =>
        have hbase := Hwf.wf_fns k opt h
        cases opt with
        | none =>
            simp [h] at hlookup
            subst v
            exact hbase
        | some x =>
            simp [h] at hlookup
            subst v
            rfl
  · rename_i _ _ Hwf
    intro fn Hfn
    rw [Iris.Std.elem_of_dom] at Hfn ⊢
    unfold filter Mod.fnsems at Hfn
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at Hfn
    cases h : (Mod.fnsems m)[fn]? with
    | none => simp [h] at Hfn
    | some opt =>
        change (Mod.fnsems m)[fn]?.isSome = true
        simp [h]
  · iunfold ISim.sim_fun
    rename_i _ _ Hwf fn Hfn
    iintro %STATE %WFS %WFT %fs %Hfs
    rw [sandbox_fnsemmap_lookup] at Hfs
    unfold filter Mod.fnsems at Hfs
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at Hfs
    cases hlookup : (Mod.fnsems m)[fn]? with
    | none =>
        simp [hlookup] at Hfs
    | some opt =>
        cases opt with
        | none =>
            simp [hlookup] at Hfs
        | some kb =>
            rcases kb with ⟨msk, bd⟩
            simp [hlookup, filter_fnsem] at Hfs
            subst fs
            have Hscope := Mod.well_scoped_fns m fn (msk, bd) (by
              rw [lookup_omap_id]
              change PartialMap.get? (Mod.fnsems m) fn = some (some (msk, bd))
                at hlookup
              rw [hlookup]
              rfl)
            rcases Hscope with ⟨HPUT, HGET⟩
            iexists SB.sandbox_body (msk, bd)
            isplitl []
            · ipure_intro
              rw [sandbox_fnsemmap_lookup]
              change PartialMap.get? (Mod.fnsems m) fn = some (some (msk, bd))
                at hlookup
              rw [hlookup]
              rfl
            · iunfold isim_fsem
              imodintro
              iintro %arg IST
              iapply wsim_isim
              unfold SB.sandbox_body
              dsimp only [Prod.fst, Prod.snd]
              generalize hitr : bd arg = itr
              clear hitr arg
              iapply (wsim_coind
                  (Γ := Γ) (α := α) (β := β)
                (fl_s := sandbox_fnsemmap (Mod.fnsems (filter m)))
                (fl_t := sandbox_fnsemmap (Mod.fnsems m))
                (Ist := IstEq m STATE) (Ep := (∅, ∅))
                (g := (ibot («Σ» := «Σ»)))
                (A := FilterIntroState «Σ»)
                (P := fun _ => IstEq m STATE)
                (RsA := fun _ => Any.t.{g})
                (RtA := fun _ => Any.t.{g})
                (RRA := fun _ => ist_with_eq (IstEq m STATE))
                (psA := fun a => a.ps) (ptA := fun a => a.pt)
                (srcA := fun a => SB.sandbox (msk_filter_out msk) a.itr)
                (tgtA := fun a => SB.sandbox msk a.itr)
                (COIND := by
                  intro g0 INC CIH a
                  rcases a with ⟨itr, ps, pt⟩
                  dsimp
                  istart
                  iintro IST
                  rcases case_itrH (R := Any.t.{g}) itr with
                      ⟨v, Hit⟩ | ⟨itr_tau, Hit⟩ | Hrest
                  · subst itr
                    rw [SBRed.ret, SBRed.ret]
                    cStep
                    iunfold ist_with_eq
                    isplitl []
                    · ipure_intro
                      rfl
                    · iexact IST
                  · subst itr
                    rw [SBRed.tau, SBRed.tau]
                    cStepsS
                    cStepsT
                    iapply wsim_progress
                    iintro WINV
                    iapply (CIH ⟨itr_tau, false, false⟩)
                    iframe
                  · rcases Hrest with ⟨P0, itr_assume, Hit⟩ | Hrest
                    · rw [Hit]
                      by_cases Hmask :
                          sfilter_mask_check (msk_filter_out msk) (EventUnit.{g})
                            (subevent (E := agE «Σ»)
                              (F := crisE «Σ»)
                              (EventUnit.{g}) (agE.Assume P0)) = true
                      · have Hmask_tgt :
                            sfilter_mask_check msk (EventUnit.{g})
                              (subevent (E := agE «Σ»)
                                (F := crisE «Σ»)
                                (EventUnit.{g}) (agE.Assume P0)) = true := by
                          simpa [sfilter_mask_check, msk_filter_out, msk_sys,
                            subevent_ag_cris_eq] using Hmask
                        rw [
                          sandbox_ag_assume_true_src
                            (msk_filter_out msk) P0 itr_assume Hmask,
                          sandbox_ag_assume_true_tgt msk P0 itr_assume Hmask_tgt]
                        cStepsS
                        iintro HP
                        cForceT
                        iframe
                        cStepsT
                        iapply wsim_progress
                        iintro WINV
                        iapply (CIH ⟨itr_assume, false, false⟩)
                        iframe
                      · have Hmask_false :
                            sfilter_mask_check (msk_filter_out msk) (EventUnit.{g})
                              (subevent (E := agE «Σ»)
                                (F := crisE «Σ»)
                                (EventUnit.{g}) (agE.Assume P0)) = false := by
                          cases h :
                            sfilter_mask_check (msk_filter_out msk) (EventUnit.{g})
                              (subevent (E := agE «Σ»)
                                (F := crisE «Σ»)
                                (EventUnit.{g}) (agE.Assume P0)) <;> simp_all
                        have Hmask_tgt_false :
                            sfilter_mask_check msk (EventUnit.{g})
                              (subevent (E := agE «Σ»)
                                (F := crisE «Σ»)
                                (EventUnit.{g}) (agE.Assume P0)) = false := by
                          simpa [sfilter_mask_check, msk_filter_out, msk_sys,
                            subevent_ag_cris_eq] using Hmask_false
                        rw [
                          sandbox_ag_assume_false_src
                            (msk_filter_out msk) P0 itr_assume Hmask_false,
                          sandbox_ag_assume_false_tgt msk P0 itr_assume Hmask_tgt_false]
                        cStepsS
                        iintro %empty
                        exact False.elim empty.down.down
                    · rcases Hrest with ⟨res, ktr_assume, Hit⟩ | Hrest
                      · rw [Hit]
                        rw [
                          sandbox_ag_assume_res_src (msk_filter_out msk) res ktr_assume,
                          sandbox_ag_assume_res_tgt msk res ktr_assume]
                        cStepsS
                        iintro Hres
                        cForceT
                        iframe
                        cStepsT
                        iapply wsim_progress
                        iintro WINV
                        iapply (CIH ⟨ktr_assume PUnit.unit, false, false⟩)
                        iframe
                      · rcases Hrest with ⟨P1, itr_guarantee, Hit⟩ | Hrest
                        · rw [Hit]
                          rw [
                            sandbox_ag_guarantee_src (msk_filter_out msk) P1 itr_guarantee,
                            sandbox_ag_guarantee_tgt msk P1 itr_guarantee]
                          cStepsT
                          iintro HP
                          cForceS
                          iframe
                          iapply wsim_progress
                          iintro WINV
                          iapply (CIH ⟨itr_guarantee, false, false⟩)
                          iframe
                        · rcases Hrest with ⟨V, c, ktr_call, Hit⟩ | Hrest
                          · cases c with
                            | Call fn0 arg0 =>
                                rw [Hit]
                                by_cases Hmask :
                                    sfilter_mask_check (msk_filter_out msk)
                                      (Any.t.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (Any.t.{g})
                                        (callE.Call fn0 arg0)) = true
                                · have Hmask_tgt :
                                      sfilter_mask_check msk (Any.t.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g})
                                          (callE.Call fn0 arg0)) = true := by
                                    simpa [sfilter_mask_check, msk_filter_out, msk_sys,
                                      subevent_call_cris_eq] using Hmask
                                  rw [
                                    sandbox_call_call_true_src
                                      (msk_filter_out msk) fn0 arg0 ktr_call Hmask,
                                    sandbox_call_call_true_tgt msk fn0 arg0 ktr_call Hmask_tgt]
                                  iapply wsim_call
                                  isplitl [IST]
                                  · iexact IST
                                  · iintro %ret IST
                                    iapply wsim_progress
                                    iintro WINV
                                    iapply (CIH ⟨ktr_call ret, false, false⟩)
                                    iframe
                                · have Hmask_false :
                                      sfilter_mask_check (msk_filter_out msk)
                                        (Any.t.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g})
                                          (callE.Call fn0 arg0)) = false := by
                                    cases h :
                                      sfilter_mask_check (msk_filter_out msk)
                                        (Any.t.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g})
                                          (callE.Call fn0 arg0)) <;> simp_all
                                  rw [
                                    sandbox_call_call_false_src
                                      (msk_filter_out msk) fn0 arg0 ktr_call Hmask_false]
                                  cStepsS
                                  iintro %empty
                                  exact False.elim empty.down.down
                            | Spawn fn0 arg0 =>
                                rw [Hit]
                                by_cases Hmask :
                                    sfilter_mask_check (msk_filter_out msk) (EventNat.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventNat.{g})
                                        (callE.Spawn fn0 arg0)) = true
                                · have Hcontra : False := by
                                    simp [sfilter_mask_check, msk_filter_out, msk_sys,
                                      SB.msk_default, subevent_call_cris_eq] at Hmask
                                  exact False.elim Hcontra
                                · have Hmask_false :
                                      sfilter_mask_check (msk_filter_out msk) (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          (callE.Spawn fn0 arg0)) = false := by
                                    cases h :
                                      sfilter_mask_check (msk_filter_out msk)
                                        (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          (callE.Spawn fn0 arg0)) <;> simp_all
                                  rw [
                                    sandbox_call_spawn_false_src
                                      (msk_filter_out msk) fn0 arg0 ktr_call Hmask_false]
                                  cStepsS
                                  iintro %empty
                                  exact False.elim empty.down.down
                            | Yield tid0 =>
                                rw [Hit]
                                by_cases Hmask :
                                    sfilter_mask_check (msk_filter_out msk) (EventUnit.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventUnit.{g})
                                        (callE.Yield tid0)) = true
                                · have Hcontra : False := by
                                    simp [sfilter_mask_check, msk_filter_out, msk_sys,
                                      SB.msk_default, subevent_call_cris_eq] at Hmask
                                  exact False.elim Hcontra
                                · have Hmask_false :
                                      sfilter_mask_check (msk_filter_out msk) (EventUnit.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g})
                                          (callE.Yield tid0)) = false := by
                                    cases h :
                                      sfilter_mask_check (msk_filter_out msk)
                                        (EventUnit.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g})
                                          (callE.Yield tid0)) <;> simp_all
                                  rw [
                                    sandbox_call_yield_false_src
                                      (msk_filter_out msk) tid0 ktr_call Hmask_false]
                                  cStepsS
                                  iintro %empty
                                  exact False.elim empty.down.down
                            | GetTid =>
                                rw [Hit]
                                by_cases Hmask :
                                    sfilter_mask_check (msk_filter_out msk) (EventNat.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventNat.{g})
                                        callE.GetTid) = true
                                · have Hcontra : False := by
                                    simp [sfilter_mask_check, msk_filter_out, msk_sys,
                                      SB.msk_default, subevent_call_cris_eq] at Hmask
                                  exact False.elim Hcontra
                                · have Hmask_false :
                                      sfilter_mask_check (msk_filter_out msk) (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          callE.GetTid) = false := by
                                    cases h :
                                      sfilter_mask_check (msk_filter_out msk) (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          callE.GetTid) <;> simp_all
                                  rw [
                                    sandbox_call_gettid_false_src
                                      (msk_filter_out msk) ktr_call Hmask_false]
                                  cStepsS
                                  iintro %empty
                                  exact False.elim empty.down.down
                          · rcases Hrest with ⟨V, s, ktr, Hit⟩ | Hrest
                            · cases s with
                              | SPut k v =>
                                  rw [Hit]
                                  by_cases Hmask :
                                      sfilter_mask_check (msk_filter_out msk) (EventUnit.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g}) (pgE.SPut k v)) = true
                                  · have Hmask_tgt :
                                        sfilter_mask_check msk (EventUnit.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (EventUnit.{g}) (pgE.SPut k v)) = true := by
                                      simpa [sfilter_mask_check, msk_filter_out, msk_sys,
                                        subevent_pg_cris_eq]
                                        using Hmask
                                    rw [
                                      sandbox_pg_sput_true_src
                                        (msk_filter_out msk) k v ktr Hmask,
                                      sandbox_pg_sput_true_tgt msk k v ktr Hmask_tgt]
                                    have Hdirect :
                                        msk EventUnit.{g}
                                          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                            EventUnit.{g} (pgE.SPut k v)) = true := by
                                      simpa [sfilter_mask_check, SB.msk_default,
                                        subevent_pg_cris_eq] using Hmask_tgt
                                    unfold msim_sput_src msim_sput_tgt
                                    have HIN :
                                        k.scope ∈ (LawfulSet.ofList (Mod.scopes m) : GSet String) := by
                                      rw [← LawfulSet.mem_ofList]
                                      exact HPUT k v Hdirect
                                    iunfold IstEq in IST
                                    unfold IstEq
                                    iapply (wsim_sput_eq (STATE := STATE)
                                      (sandbox_fnsemmap
                                        (Std.ExtTreeMap.map
                                          (fun _ => Option.map filter_fnsem)
                                          (Mod.fnsems m)))
                                      (sandbox_fnsemmap (Mod.fnsems m))
                                      (LawfulSet.ofList (Mod.scopes m) : GSet String) (∅, ∅) g0
                                      (ist_with_eq
                                        (state_eq
                                          (LawfulSet.ofList (Mod.scopes m) : GSet String)
                                          STATE))
                                      ps pt k v
                                      (fun u =>
                                        SB.sandbox (msk_filter_out msk) (ktr u))
                                      (fun u => SB.sandbox msk (ktr u)) HIN)
                                    isplitl [IST]
                                    · iexact IST
                                    · iintro IST
                                      iapply wsim_progress
                                      iintro WINV
                                      iapply (CIH ⟨ktr PUnit.unit, false, false⟩)
                                      iframe
                                  · have Hmask_false :
                                        sfilter_mask_check (msk_filter_out msk) (EventUnit.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (EventUnit.{g}) (pgE.SPut k v)) = false := by
                                      cases h :
                                        sfilter_mask_check (msk_filter_out msk) (EventUnit.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (EventUnit.{g}) (pgE.SPut k v)) <;> simp_all
                                    rw [
                                      sandbox_pg_sput_false_src
                                        (msk_filter_out msk) k v ktr Hmask_false]
                                    cStepsS
                                    iintro %empty
                                    exact False.elim empty.down.down
                              | SGet k =>
                                  rw [Hit]
                                  by_cases Hmask :
                                      sfilter_mask_check (msk_filter_out msk) (Any.t.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g}) (pgE.SGet k)) = true
                                  · have Hmask_tgt :
                                        sfilter_mask_check msk (Any.t.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (Any.t.{g}) (pgE.SGet k)) = true := by
                                      simpa [sfilter_mask_check, msk_filter_out, msk_sys,
                                        subevent_pg_cris_eq]
                                        using Hmask
                                    rw [
                                      sandbox_pg_sget_true_src
                                        (msk_filter_out msk) k ktr Hmask,
                                      sandbox_pg_sget_true_tgt msk k ktr Hmask_tgt]
                                    have Hdirect :
                                        msk Any.t.{g}
                                          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                            Any.t.{g} (pgE.SGet k)) = true := by
                                      simpa [sfilter_mask_check, SB.msk_default,
                                        subevent_pg_cris_eq] using Hmask_tgt
                                    have HIN :
                                        k.scope ∈ (LawfulSet.ofList (Mod.scopes m) : GSet String) := by
                                      rw [← LawfulSet.mem_ofList]
                                      exact HGET k Hdirect
                                    iunfold IstEq in IST
                                    unfold IstEq
                                    iapply (wsim_sget_eq (STATE := STATE)
                                      (sandbox_fnsemmap
                                        (Std.ExtTreeMap.map
                                          (fun _ => Option.map filter_fnsem)
                                          (Mod.fnsems m)))
                                      (sandbox_fnsemmap (Mod.fnsems m))
                                      (LawfulSet.ofList (Mod.scopes m) : GSet String) (∅, ∅) g0
                                      (ist_with_eq
                                        (state_eq
                                          (LawfulSet.ofList (Mod.scopes m) : GSet String)
                                          STATE))
                                      ps pt k
                                      (fun v0 =>
                                        SB.sandbox (msk_filter_out msk) (ktr v0))
                                      (fun v0 => SB.sandbox msk (ktr v0)) HIN)
                                    isplitl [IST]
                                    · iexact IST
                                    · iintro %v0 IST
                                      iapply wsim_progress
                                      iintro WINV
                                      iapply (CIH ⟨ktr v0, false, false⟩)
                                      iframe
                                  · have Hmask_false :
                                        sfilter_mask_check (msk_filter_out msk) (Any.t.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (Any.t.{g}) (pgE.SGet k)) = false := by
                                      cases h :
                                        sfilter_mask_check (msk_filter_out msk) (Any.t.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (Any.t.{g}) (pgE.SGet k)) <;> simp_all
                                    rw [
                                      sandbox_pg_sget_false_src
                                        (msk_filter_out msk) k ktr Hmask_false]
                                    cStepsS
                                    iintro %empty
                                    exact False.elim empty.down.down
                            · rcases Hrest with ⟨V, ev, ktr, Hit⟩
                              cases ev with
                              | Choose =>
                                  rw [Hit]
                                  rw [
                                    sandbox_core_choose_src (msk_filter_out msk) V ktr,
                                    sandbox_core_choose_tgt msk V ktr]
                                  cStepsT
                                  iintro %q
                                  cForceS q
                                  iapply wsim_progress
                                  iintro WINV
                                  iapply (CIH ⟨ktr q, false, false⟩)
                                  iframe
                              | Take =>
                                  rw [Hit]
                                  by_cases Hpass :
                                      sfilter_mask_check (msk_filter_out msk) V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ») V
                                          (coreE.Take V)) = true
                                  · have Hpass_tgt :
                                        sfilter_mask_check msk V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ») V
                                            (coreE.Take V)) = true := by
                                      simpa [sfilter_mask_check, msk_filter_out, msk_sys,
                                        subevent_core_cris_eq]
                                        using Hpass
                                    rw [
                                      sandbox_core_take_true_src (msk_filter_out msk) V ktr Hpass,
                                      sandbox_core_take_true_tgt msk V ktr Hpass_tgt]
                                    cStepsS
                                    iintro %q
                                    cForceT q
                                    iapply wsim_progress
                                    iintro WINV
                                    iapply (CIH ⟨ktr q, false, false⟩)
                                    iframe
                                  · have Hpass_false :
                                        sfilter_mask_check (msk_filter_out msk) V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ») V
                                            (coreE.Take V)) = false := by
                                      cases h :
                                        sfilter_mask_check (msk_filter_out msk) V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ») V
                                            (coreE.Take V)) <;> simp_all
                                    rw [
                                      sandbox_core_take_false_src
                                        (msk_filter_out msk) V ktr Hpass_false]
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                              | @IO O _ fn arg =>
                                  rw [Hit]
                                  by_cases Hmask :
                                      sfilter_mask_check (msk_filter_out msk) V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ»)
                                          V
                                          (coreE.IO (O := O) (I := V) fn arg)) = true
                                  · have Hmask_tgt :
                                        sfilter_mask_check msk V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ»)
                                            V
                                            (coreE.IO (O := O) (I := V) fn arg)) = true := by
                                      simpa [sfilter_mask_check, msk_filter_out, msk_sys,
                                        subevent_core_cris_eq] using Hmask
                                    rw [
                                      sandbox_core_io_true_src
                                        (msk_filter_out msk) fn arg ktr Hmask,
                                      sandbox_core_io_true_tgt msk fn arg ktr Hmask_tgt]
                                    cStep as (ret)
                                    iapply wsim_progress
                                    iintro WINV
                                    iapply (CIH ⟨ktr ret, false, false⟩)
                                    iframe
                                  · have Hmask_false :
                                        sfilter_mask_check (msk_filter_out msk) V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ»)
                                            V
                                            (coreE.IO (O := O) (I := V) fn arg)) = false := by
                                      cases h :
                                        sfilter_mask_check (msk_filter_out msk) V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ»)
                                            V
                                            (coreE.IO (O := O) (I := V) fn arg)) <;> simp_all
                                    rw [
                                      sandbox_core_io_false_src
                                        (msk_filter_out msk) fn arg ktr Hmask_false]
                                    cStepsS
                                    iintro %empty
                                    exact False.elim empty.down.down
                )
                (a := ⟨itr, false, false⟩))
              iexact IST

@[rocq_alias SFilter.smod_filter_intro]
theorem smod_filter_intro {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    {τ : TypG.t.{g+1}}
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    [crisG0 : crisG Γ «Σ» α β τ]
    (sp : specmap.{g} «Σ») (md : SMod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md)
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
        (SMod.filter msk_filter_out md)) := by
  have Hmod :
      filter (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md) =
        SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
          (SMod.filter msk_filter_out md) := by
    apply Mod.t_eq
    · rfl
    · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
      intro fn
      unfold filter SMod.to_mod SMod.filter Mod.fnsems SMod.fnsems
      simp only [Std.ExtTreeMap.getElem?_map]
      cases hfn : (SMod.fnsems md)[fn]? with
      | none =>
          simp
      | some opt =>
          cases opt with
          | none =>
              simp
          | some x =>
              cases x with
              | mk msk p =>
                  simp [filter_fnsem, SMod.fnsem_to_mod, SMod.filter_fnsem,
                    msk_and_filter_out]
    · rfl
  rw [← Hmod]
  iapply (main_adequacy (Γ := Γ) (α := α) (β := β) (τ := τ)
    (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md)
    (filter (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md))
    (IstEq (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md)))
  iapply (sim_filter_intro (Γ := Γ) (α := α) (β := β)
    (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md))

@[rocq_alias SFilter.filter_masked]
theorem filter_masked (m : SMod.t.{g} «Σ») (fn : fname) (msk : emask.{g} «Σ»)
    (p : Option (fspec_rel.{g} «Σ») × fbody.{g} «Σ»)
    {T : Type (g+1)} (ev : callE.{g} T)
    (LU :
      PartialMap.get? (SMod.fnsems (SMod.filter msk_filter_out m)) fn =
        some (some (msk, p)))
    (SYS :
      msk_sys T
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ») T ev) =
          true) :
    msk T
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») T ev) =
        false := by
  unfold SMod.filter SMod.fnsems at LU
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at LU
  cases hfn : (SMod.fnsems m)[fn]? with
  | none =>
      simp [hfn] at LU
  | some opt =>
      cases opt with
      | none =>
          simp [hfn] at LU
      | some kb =>
          cases kb with
          | mk msk0 p0 =>
              simp [hfn, SMod.filter_fnsem] at LU
              rcases LU with ⟨hmsk, hp⟩
              subst msk
              cases ev with
              | Call fn0 arg0 =>
                  simp [msk_sys, subevent_call_cris_eq] at SYS
              | Spawn fn0 arg0 =>
                  simp [msk_and, msk_filter_out, msk_sys, subevent_call_cris_eq]
              | Yield tid =>
                  simp [msk_and, msk_filter_out, msk_sys, subevent_call_cris_eq]
              | GetTid =>
                  simp [msk_and, msk_filter_out, msk_sys, subevent_call_cris_eq]

@[rocq_alias SFilter.filter_cancellable]
theorem filter_cancellable (m : SMod.t.{g} «Σ»)
    (CANCEL : SMod.cancellable m) :
    SMod.cancellable (SMod.filter msk_filter_out m) := by
  intro fn v H
  unfold SMod.cancellable at CANCEL
  unfold SMod.filter SMod.fnsems at H
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at H
  cases hfn : (SMod.fnsems m)[fn]? with
  | none =>
      simp [hfn] at H
  | some opt =>
      cases opt with
      | none =>
          simp [hfn] at H
          subst v
          trivial
      | some kb =>
          cases kb with
          | mk msk0 p0 =>
              simp [hfn, SMod.filter_fnsem] at H
              rcases H with ⟨hmsk, hp⟩
              have hbase := CANCEL fn (some (msk0, p0)) (by simp [PartialMap.get?, hfn])
              rcases hbase with ⟨Himg, Hcall⟩
              constructor
              · unfold img_msk at *
                rcases Himg with ⟨Htake, Hchoose, Hassume, HassumeRes, Hguarantee⟩
                constructor
                · intro T
                  have HT := Htake T
                  rw [subevent_core_cris_eq] at HT
                  simp [msk_and, msk_filter_out, msk_sys, subevent_core_cris_eq, HT]
                constructor
                · intro T
                  have HT := Hchoose T
                  rw [subevent_core_cris_eq] at HT
                  simp [msk_and, msk_filter_out, msk_sys, subevent_core_cris_eq, HT]
                constructor
                · intro P
                  have HP := Hassume P
                  rw [subevent_ag_cris_eq] at HP
                  simp [msk_and, msk_filter_out, msk_sys, subevent_ag_cris_eq, HP]
                constructor
                · intro r
                  have Hr := HassumeRes r
                  rw [subevent_ag_cris_eq] at Hr
                  simp [msk_and, msk_filter_out, msk_sys, subevent_ag_cris_eq, Hr]
                · intro P
                  have HP := Hguarantee P
                  rw [subevent_ag_cris_eq] at HP
                  simp [msk_and, msk_filter_out, msk_sys, subevent_ag_cris_eq, HP]
              · intro fc x y
                specialize Hcall fc x y
                have HcallEq :
                    msk0 Any.t.{g}
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          Any.t.{g} (callE.Call fc x)) =
                      msk0 Any.t.{g}
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          Any.t.{g} (callE.Call fc y)) := by
                  simpa using Hcall.1
                constructor
                · simpa [msk_and, msk_filter_out, msk_sys, subevent_call_cris_eq]
                    using HcallEq
                · simp [msk_and, msk_filter_out, msk_sys, subevent_call_cris_eq]

end SFilter

end CRIS
