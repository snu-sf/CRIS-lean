/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.WSimFacts
public import CRIS.Simulations.GSim.GSimAux
public import CRIS.Simulations.CtxRefine.CtxRefineFacts
public import CRIS.Simulations.CtxRefine.ClosedAdequacy
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Modules.SMod
public import CRIS.IrisCompat.Std.Mapset
public import CRIS.IrisCompat.Std.SetSolver
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Call filter

Lean port of `theories/filter/CallFilter.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace CFilter

universe g u

variable {«Σ» : GRA.{g+1}}

private structure FilterIntroState.{uF} (sigma : GRA.{uF+1}) where
  itr : Citree.{uF} (crisE.{uF} sigma) Any.t.{uF}
  ps : Bool
  pt : Bool

/-- Coq `CFilter.msk_filter_in`. -/
@[rocq_alias CFilter.msk_filter_in]
def msk_filter_in (s : GSet String) (msk : emask.{g} «Σ») : emask.{g} «Σ» :=
  fun X e =>
    match X, e with
    | _, sum1.inr1 (sum1.inl1 (callE.Call fn _)) =>
        bool_decide (fn ∈ s ∧ msk X e = true)
    | _, sum1.inr1 (sum1.inl1 (callE.Spawn fn _)) =>
        bool_decide (fn ∈ s ∧ msk X e = true)
    | _, _ => msk X e

/- Expose the membership conjunction to the Boolean normalizer. The mask
definition itself stays opaque during Lean class search. -/
instance (priority := default - 2) hNormBool_msk_filter_in_call
    (fn : String) (arg : Any.t.{g}) (s : GSet String) (msk : emask.{g} «Σ») (b : Bool)
    [mem : HNormSetMember 32 fn s]
    [h : HNormBool (msk _
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») _ (callE.Call fn arg))) b] :
    HNormBool (msk_filter_in s msk _
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») _ (callE.Call fn arg))) b :=
  HNormBool_member_and fn s _ b

instance (priority := default - 2) hNormBool_msk_filter_in_spawn
    (fn : String) (arg : Any.t.{g}) (s : GSet String) (msk : emask.{g} «Σ») (b : Bool)
    [mem : HNormSetMember 32 fn s]
    [h : HNormBool (msk _
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») _ (callE.Spawn fn arg))) b] :
    HNormBool (msk_filter_in s msk _
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») _ (callE.Spawn fn arg))) b :=
  HNormBool_member_and fn s _ b

/-- Coq `CFilter.msk_filter_out`. -/
@[rocq_alias CFilter.msk_filter_out]
def msk_filter_out (s : GSet String) (msk : emask.{g} «Σ») : emask.{g} «Σ» :=
  fun X e =>
    match X, e with
    | _, sum1.inr1 (sum1.inl1 (callE.Call fn _)) =>
        bool_decide (fn ∉ s ∧ msk X e = true)
    | _, sum1.inr1 (sum1.inl1 (callE.Spawn fn _)) =>
        bool_decide (fn ∉ s ∧ msk X e = true)
    | _, _ => msk X e

def filter_fnsem (bl : GSet String)
    (x : mod_fnsem.{g} «Σ») : mod_fnsem.{g} «Σ» :=
  (msk_filter_out bl x.1, x.2)

/-- Coq `CFilter.filter`. -/
@[rocq_alias CFilter.filter]
def filter (bl : GSet String) (m : Mod.t.{g} «Σ») : Mod.t.{g} «Σ» :=
  { scopes := Mod.scopes m
    fnsems := Std.ExtTreeMap.map (fun _ => Option.map (filter_fnsem bl)) (Mod.fnsems m)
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

@[rocq_alias CFilter.fnsem_lookup_result_filter]
instance (priority := 20) fnsem_lookup_result_filter
    (bl : GSet String) (m : Mod.t.{g} «Σ») (fn : fname)
    (result : Option (Option (mod_fnsem.{g} «Σ»)))
    [Hlookup : FnsemLookupResult (Mod.fnsems m) fn result] :
    FnsemLookupResult (Mod.fnsems (filter bl m)) fn
      (Option.map (Option.map (filter_fnsem bl)) result) where
  fnsem_lookup_result_eq := by
    unfold filter Mod.fnsems
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
    change Option.map (Option.map (filter_fnsem bl))
      (PartialMap.get? (Mod.fnsems m) fn) = _
    rw [Hlookup.fnsem_lookup_result_eq]

@[simp] theorem filter_scopes (bl : GSet String) (m : Mod.t.{g} «Σ») :
    Mod.scopes (filter bl m) = Mod.scopes m := rfl

@[simp] theorem filter_initial_st (bl : GSet String) (m : Mod.t.{g} «Σ») :
    Mod.initial_st (filter bl m) = Mod.initial_st m := rfl

@[simp] theorem filter_fnsems (bl : GSet String) (m : Mod.t.{g} «Σ») :
    Mod.fnsems (filter bl m) =
      Std.ExtTreeMap.map (fun _ => Option.map (filter_fnsem bl)) (Mod.fnsems m) := rfl

private theorem msk_filter_out_empty (msk : emask.{g} «Σ») :
    msk_filter_out (∅ : GSet String) msk = msk := by
  funext X e
  cases e with
  | inl1 ag =>
      rfl
  | inr1 rest =>
      cases rest with
      | inl1 c =>
          cases c with
          | Call fn arg =>
              cases h : msk Any.t.{g}
                (sum1.inr1 (sum1.inl1 (callE.Call fn arg)) :
                    crisE.{g} «Σ» Any.t.{g}) <;>
                simp [msk_filter_out, h, LawfulSet.mem_empty, bool_decide_True,
                  bool_decide_False]
          | Spawn fn arg =>
              cases h : msk EventNat.{g}
                (sum1.inr1 (sum1.inl1 (callE.Spawn fn arg)) :
                    crisE.{g} «Σ» EventNat.{g}) <;>
                simp [msk_filter_out, h, LawfulSet.mem_empty, bool_decide_True,
                  bool_decide_False]
          | Yield tid =>
              rfl
          | GetTid =>
              rfl
      | inr1 rest =>
          cases rest with
          | inl1 pg =>
              rfl
          | inr1 core =>
              rfl

private theorem msk_filter_out_union (fns1 fns2 : GSet String) (msk : emask.{g} «Σ») :
    msk_filter_out (fns1 ∪ fns2) msk =
      msk_filter_out fns1 (msk_filter_out fns2 msk) := by
  funext X e
  cases e with
  | inl1 ag =>
      rfl
  | inr1 rest =>
      cases rest with
      | inl1 c =>
          cases c with
          | Call fn arg =>
              unfold msk_filter_out
              apply bool_decide_ext
              constructor
              · intro h
                exact ⟨fun hin1 => h.1 ((LawfulSet.mem_union).2 (Or.inl hin1)),
                  (bool_decide_eq_true _).2
                    ⟨fun hin2 => h.1 ((LawfulSet.mem_union).2 (Or.inr hin2)), h.2⟩⟩
              · intro h
                rcases h with ⟨hnot1, hinner⟩
                rcases (bool_decide_eq_true _).1 hinner with ⟨hnot2, hmsk⟩
                exact ⟨by
                  intro hin
                  rcases (LawfulSet.mem_union).1 hin with hin1 | hin2
                  · exact hnot1 hin1
                  · exact hnot2 hin2, hmsk⟩
          | Spawn fn arg =>
              unfold msk_filter_out
              apply bool_decide_ext
              constructor
              · intro h
                exact ⟨fun hin1 => h.1 ((LawfulSet.mem_union).2 (Or.inl hin1)),
                  (bool_decide_eq_true _).2
                    ⟨fun hin2 => h.1 ((LawfulSet.mem_union).2 (Or.inr hin2)), h.2⟩⟩
              · intro h
                rcases h with ⟨hnot1, hinner⟩
                rcases (bool_decide_eq_true _).1 hinner with ⟨hnot2, hmsk⟩
                exact ⟨by
                  intro hin
                  rcases (LawfulSet.mem_union).1 hin with hin1 | hin2
                  · exact hnot1 hin1
                  · exact hnot2 hin2, hmsk⟩
          | Yield tid =>
              rfl
          | GetTid =>
              rfl
      | inr1 rest =>
          cases rest with
          | inl1 pg =>
              rfl
          | inr1 core =>
              rfl

private theorem msk_and_filter_out (bl : GSet String) (msk : emask.{g} «Σ») :
    msk_and msk (msk_filter_out bl msk) = msk_filter_out bl msk := by
  funext X e
  cases e with
  | inl1 ag =>
      simp [msk_and, msk_filter_out]
  | inr1 rest =>
      cases rest with
      | inl1 c =>
          cases c with
          | Call fn arg =>
              cases h : msk Any.t.{g}
                (sum1.inr1 (sum1.inl1 (callE.Call fn arg)) :
                    crisE.{g} «Σ» Any.t.{g}) <;>
                simp [msk_and, msk_filter_out, h, bool_decide_False]
          | Spawn fn arg =>
              cases h : msk EventNat.{g}
                (sum1.inr1 (sum1.inl1 (callE.Spawn fn arg)) :
                    crisE.{g} «Σ» EventNat.{g}) <;>
                simp [msk_and, msk_filter_out, h, bool_decide_False]
          | Yield tid =>
              simp [msk_and, msk_filter_out]
          | GetTid =>
              simp [msk_and, msk_filter_out]
      | inr1 rest =>
          cases rest with
          | inl1 pg =>
              simp [msk_and, msk_filter_out]
          | inr1 core =>
              simp [msk_and, msk_filter_out]

private noncomputable def cfilter_mask_check (msk : emask.{g} «Σ») (X : Type (g+1))
    (ev : crisE.{g} «Σ» X) : Bool :=
  msk X ev || SB.msk_default X ev

private theorem sandbox_event_pass
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {R : Type _} {V : Type (g+1)}
    (ev : E V) (ktr : V → itree (crisE.{g} «Σ») R)
    (Hpass :
      cfilter_mask_check msk V
        (subevent (E := E) (F := crisE.{g} «Σ») V ev) = true) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := E) (F := crisE.{g} «Σ») V ev) ktr) =
      ITree.bind (trigger (E := E) (F := crisE.{g} «Σ») V ev)
        (fun x => SB.sandbox msk (ktr x)) := by
  rw [SBRed.bind]
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp only [cfilter_mask_check] at Hpass
  rw [Hpass]
  simp [SBRed.ret, itreeS.bind_vis, itreeS.bind_ret_l]

private theorem sandbox_event_false_src
    {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {R : Type _} {V : Type (g+1)}
    (ev : E V) (ktr : V → itree (crisE.{g} «Σ») R)
    (Hfail :
      cfilter_mask_check msk V
        (subevent (E := E) (F := crisE.{g} «Σ») V ev) = false) :
    SB.sandbox msk
        (ITree.bind
          (trigger (E := E) (F := crisE.{g} «Σ») V ev) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) := by
  rw [SBRed.bind]
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp only [cfilter_mask_check] at Hfail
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes a)) = true := by
    simp [cfilter_mask_check, SB.msk_default, subevent_ag_cris_eq]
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
      cfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes a)) = true := by
    simp [cfilter_mask_check, SB.msk_default, subevent_ag_cris_eq]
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
      cfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) = true := by
    simp [cfilter_mask_check, SB.msk_default, subevent_ag_cris_eq]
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
      cfilter_mask_check msk EventUnit.{g}
        (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) = true := by
    simp [cfilter_mask_check, SB.msk_default, subevent_ag_cris_eq]
  rw [sandbox_event_pass msk (agE.Guarantee P) (fun _ : EventUnit.{g} => it) Hpass]
  unfold msim_guarantee_tgt
  rfl

private theorem sandbox_call_call_true_src
    (msk : emask.{g} «Σ») {R : Type _}
    (fn : String) (arg : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R)
    (Hpass :
      cfilter_mask_check msk Any.t.{g}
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
      cfilter_mask_check msk Any.t.{g}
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
      cfilter_mask_check msk Any.t.{g}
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
      cfilter_mask_check msk EventNat.{g}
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
      cfilter_mask_check msk EventNat.{g}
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
      cfilter_mask_check msk EventNat.{g}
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk EventNat.{g}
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
      cfilter_mask_check msk EventNat.{g}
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
      cfilter_mask_check msk EventNat.{g}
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk EventUnit.{g}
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
      cfilter_mask_check msk Any.t.{g}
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
      cfilter_mask_check msk Any.t.{g}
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
      cfilter_mask_check msk Any.t.{g}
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
      cfilter_mask_check msk X
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Choose X)) = true := by
    simp [cfilter_mask_check, SB.msk_default, subevent_core_cris_eq]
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
      cfilter_mask_check msk X
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Choose X)) = true := by
    simp [cfilter_mask_check, SB.msk_default, subevent_core_cris_eq]
  rw [sandbox_event_pass msk (coreE.Choose X) ktr Hpass]
  rfl

private theorem sandbox_core_take_true_src
    (msk : emask.{g} «Σ») {R : Type _} (X : Type (g+1))
    (ktr : X → itree (crisE.{g} «Σ») R)
    (Hpass :
      cfilter_mask_check msk X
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
      cfilter_mask_check msk X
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
      cfilter_mask_check msk X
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
      cfilter_mask_check msk I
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
      cfilter_mask_check msk I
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
      cfilter_mask_check msk I
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          I (coreE.IO (O := O) (I := I) fn arg)) = false) :
    SB.sandbox msk
        (ITree.bind (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          I (coreE.IO (O := O) (I := I) fn arg)) ktr) =
      msim_take_src (X := EventProp.{g} False)
        (fun v : EventProp.{g} False => False.elim v.down.down) :=
  sandbox_event_false_src msk (coreE.IO (O := O) (I := I) fn arg) ktr Hfail

private theorem filter_fnsem_out_empty (x : mod_fnsem.{g} «Σ») :
    filter_fnsem (∅ : GSet String) x = x := by
  cases x with
  | mk msk bd =>
      simp [filter_fnsem, msk_filter_out_empty]

private theorem filter_fnsem_out_union (fns1 fns2 : GSet String)
    (x : mod_fnsem.{g} «Σ») :
    filter_fnsem (fns1 ∪ fns2) x = filter_fnsem fns1 (filter_fnsem fns2 x) := by
  cases x with
  | mk msk bd =>
      simp [filter_fnsem, msk_filter_out_union]

/-! ## Lemmas -/

@[rocq_alias CFilter.filter_app]
theorem filter_app (m1 m2 : Mod.t.{g} «Σ») (msk : GSet String) :
    filter msk (m1 ★ m2) = filter msk m1 ★ filter msk m2 := by
  apply Mod.t_eq
  · rfl
  · unfold filter Mod.fnsems Mod.add
    exact union_with_uwnd_map (Mod.fnsems m1) (Mod.fnsems m2) (filter_fnsem msk)
  · rfl

@[rocq_alias CFilter.filter_empty]
theorem filter_empty (m : Mod.t.{g} «Σ») :
    filter (∅ : GSet String) m = m := by
  apply Mod.t_eq
  · rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fno
    unfold filter Mod.fnsems
    simp only [Std.ExtTreeMap.getElem?_map]
    cases h : (Mod.fnsems m)[fno]? with
    | none =>
        simp
    | some opt =>
        cases opt with
        | none =>
            simp
        | some x =>
            simp [filter_fnsem_out_empty]
  · rfl

@[rocq_alias CFilter.filter_union]
theorem filter_union (fns1 fns2 : GSet String) (m : Mod.t.{g} «Σ») :
    filter (fns1 ∪ fns2) m = filter fns1 (filter fns2 m) := by
  apply Mod.t_eq
  · rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fno
    unfold filter Mod.fnsems
    simp only [Std.ExtTreeMap.getElem?_map]
    cases h : (Mod.fnsems m)[fno]? with
    | none =>
        simp
    | some opt =>
        cases opt with
        | none =>
            simp
        | some x =>
            simp [filter_fnsem_out_union]
  · rfl

@[rocq_alias CFilter.real_mod]
theorem real_mod (md : Mod.t.{g} «Σ») (msk : GSet String) :
    CRIS.real_mod md → CRIS.real_mod (filter msk md) := by
  intro Hix i x hx
  unfold CRIS.real_mod at Hix
  unfold filter Mod.fnsems at hx
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
  cases h : (Mod.fnsems md)[i]? with
  | none =>
      simp [h] at hx
  | some opt =>
      cases opt with
      | none =>
          simp [h] at hx
          subst x
          trivial
      | some kb =>
          cases kb with
          | mk msk0 bd =>
              simp [h, filter_fnsem] at hx
              subst x
              have hbase := Hix i (some (msk0, bd)) (by simp [PartialMap.get?, h])
              simpa [filter_fnsem, msk_filter_out] using! hbase

@[rocq_alias CFilter.filter_masked]
theorem filter_masked (bl : GSet String) (m : SMod.t.{g} «Σ»)
    (fn : fname) (msk : emask.{g} «Σ»)
    (p : Option (fspec_rel.{g} «Σ») × fbody.{g} «Σ»)
    (fc : String) (arg : Any.t.{g})
    (LU :
      PartialMap.get? (SMod.fnsems (SMod.filter (msk_filter_out bl) m)) fn =
        some (some (msk, p)))
    (IN : fc ∈ bl) :
    msk Any.t.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fc arg)) = false ∧
      msk EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fc arg)) = false := by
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
              constructor
              · cases hmask : msk0 Any.t.{g}
                    (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                      Any.t.{g} (callE.Call fc arg)) <;>
                  simp [msk_and, msk_filter_out, subevent_call_cris_eq, IN,
                    bool_decide_False]
              · cases hmask : msk0 EventNat.{g}
                    (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                      EventNat.{g} (callE.Spawn fc arg)) <;>
                  simp [msk_and, msk_filter_out, subevent_call_cris_eq, IN,
                    bool_decide_False]

@[rocq_alias CFilter.filter_cancellable]
theorem filter_cancellable (bl : GSet String) (m : SMod.t.{g} «Σ»)
    (CANCEL : SMod.cancellable m) :
    SMod.cancellable (SMod.filter (msk_filter_out bl) m) := by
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
              subst v
              have hbase := CANCEL fn (some (msk0, p0)) (by simp [PartialMap.get?, hfn])
              rcases hbase with ⟨Himg, Hcall⟩
              constructor
              · unfold img_msk at *
                rcases Himg with ⟨Htake, Hchoose, Hassume, HassumeRes, Hguarantee⟩
                constructor
                · intro T
                  have HT := Htake T
                  rw [subevent_core_cris_eq] at HT
                  simp [msk_and, msk_filter_out, subevent_core_cris_eq, HT]
                constructor
                · intro T
                  have HT := Hchoose T
                  rw [subevent_core_cris_eq] at HT
                  simp [msk_and, msk_filter_out, subevent_core_cris_eq, HT]
                constructor
                · intro P
                  have HP := Hassume P
                  rw [subevent_ag_cris_eq] at HP
                  simp [msk_and, msk_filter_out, subevent_ag_cris_eq, HP]
                constructor
                · intro r
                  have Hr := HassumeRes r
                  rw [subevent_ag_cris_eq] at Hr
                  simp [msk_and, msk_filter_out, subevent_ag_cris_eq, Hr]
                · intro P
                  have HP := Hguarantee P
                  rw [subevent_ag_cris_eq] at HP
                  simp [msk_and, msk_filter_out, subevent_ag_cris_eq, HP]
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
                have HspawnEq :
                    msk0 EventNat.{g}
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          EventNat.{g} (callE.Spawn fc x)) =
                      msk0 EventNat.{g}
                        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                          EventNat.{g} (callE.Spawn fc y)) := by
                  simpa using Hcall.2
                constructor
                · simp [subevent_call_cris_eq] at HcallEq
                  simp [msk_and, msk_filter_out, subevent_call_cris_eq, HcallEq]
                · simp [subevent_call_cris_eq] at HspawnEq
                  simp [msk_and, msk_filter_out, subevent_call_cris_eq, HspawnEq]

attribute [local instance_reducible] filter IstEq

set_option maxHeartbeats 1200000 in
@[rocq_alias CFilter.simF_filter_intro]
private theorem simF_filter_intro {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α] [STATE : stateGS «Σ»]
    (bl : GSet String) (m : Mod.t.{g} «Σ») (fn : fname)
    (IN : fn ∈ FinMapDom.dom (Mod.fnsems (filter bl m))) :
    ⊢@{iProp «Σ»} ISim.sim_fun contextuality.open (filter bl m) m (IstEq m) fn := by
    iunfold ISim.sim_fun
    iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
    rw [ISim.fnsem_ext_lookup _ _ _ fn EXTS (by
      rw [dom_sandbox_fnsemmap _ WFS.wf_fns]
      exact IN), sandbox_fnsemmap_lookup] at Hfs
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
              apply ISim.fnsem_ext_weaken EXTT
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
                (fl_s := fl_src)
                (fl_t := fl_tgt)
                (Ist := IstEq (STATE := STATE) m) (Ep := (∅, ∅))
                (g := (ibot («Σ» := «Σ»)))
                (A := FilterIntroState «Σ»)
                (P := fun _ => IstEq (STATE := STATE) m)
                (RsA := fun _ => Any.t.{g})
                (RtA := fun _ => Any.t.{g})
                (RRA := fun _ => ist_with_eq (IstEq (STATE := STATE) m))
                (psA := fun a => a.ps) (ptA := fun a => a.pt)
                (srcA := fun a => SB.sandbox (msk_filter_out bl msk) a.itr)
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
                          cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                            (subevent (E := agE «Σ»)
                              (F := crisE «Σ»)
                              (EventUnit.{g}) (agE.Assume P0)) = true
                      · have Hmask_tgt :
                            cfilter_mask_check msk (EventUnit.{g})
                              (subevent (E := agE «Σ»)
                                (F := crisE «Σ»)
                                (EventUnit.{g}) (agE.Assume P0)) = true := by
                          simpa [cfilter_mask_check, msk_filter_out] using! Hmask
                        rw [
                          sandbox_ag_assume_true_src
                            (msk_filter_out bl msk) P0 itr_assume Hmask,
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
                            cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                              (subevent (E := agE «Σ»)
                                (F := crisE «Σ»)
                                (EventUnit.{g}) (agE.Assume P0)) = false := by
                          cases h :
                            cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                              (subevent (E := agE «Σ»)
                                (F := crisE «Σ»)
                                (EventUnit.{g}) (agE.Assume P0)) <;> simp_all
                        have Hmask_tgt_false :
                            cfilter_mask_check msk (EventUnit.{g})
                              (subevent (E := agE «Σ»)
                                (F := crisE «Σ»)
                                (EventUnit.{g}) (agE.Assume P0)) = false := by
                          simpa [cfilter_mask_check, msk_filter_out] using! Hmask_false
                        rw [
                          sandbox_ag_assume_false_src
                            (msk_filter_out bl msk) P0 itr_assume Hmask_false,
                          sandbox_ag_assume_false_tgt msk P0 itr_assume Hmask_tgt_false]
                        cStepsS
                        iintro %empty
                        exact False.elim empty.down.down
                    · rcases Hrest with ⟨res, ktr_assume, Hit⟩ | Hrest
                      · rw [Hit]
                        rw [
                          sandbox_ag_assume_res_src (msk_filter_out bl msk) res ktr_assume,
                          sandbox_ag_assume_res_tgt msk res ktr_assume]
                        cStepsS
                        iintro Hres
                        cForceT
                        iframe
                        cStepsT
                        iapply wsim_progress
                        iintro WINV
                        iapply (CIH
                          ⟨ktr_assume PUnit.unit, false, false⟩)
                        iframe
                      · rcases Hrest with ⟨P1, itr_guarantee, Hit⟩ | Hrest
                        · rw [Hit]
                          rw [
                            sandbox_ag_guarantee_src (msk_filter_out bl msk) P1 itr_guarantee,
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
                                    cfilter_mask_check (msk_filter_out bl msk)
                                      (Any.t.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (Any.t.{g})
                                        (callE.Call fn0 arg0)) = true
                                · have Hmask_tgt :
                                      cfilter_mask_check msk (Any.t.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g})
                                          (callE.Call fn0 arg0)) = true := by
                                    have Hmask_raw :
                                        (msk_filter_out bl msk) Any.t.{g}
                                          (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                                            Any.t.{g} (callE.Call fn0 arg0)) = true := by
                                      simpa [cfilter_mask_check, SB.msk_default,
                                        subevent_call_cris_eq] using Hmask
                                    rcases (bool_decide_eq_true _).1
                                        (by
                                          simpa [msk_filter_out, subevent_call_cris_eq]
                                            using Hmask_raw) with
                                      ⟨_, Hmsk⟩
                                    simp [cfilter_mask_check, subevent_call_cris_eq, Hmsk]
                                  rw [
                                    sandbox_call_call_true_src
                                      (msk_filter_out bl msk) fn0 arg0 ktr_call Hmask,
                                    sandbox_call_call_true_tgt msk fn0 arg0 ktr_call Hmask_tgt]
                                  iapply wsim_call
                                  isplitl [IST]
                                  · iexact IST
                                  · iintro %ret IST
                                    iapply wsim_progress
                                    iintro WINV
                                    iapply (CIH
                                      ⟨ktr_call ret, false, false⟩)
                                    iframe
                                · have Hmask_false :
                                      cfilter_mask_check (msk_filter_out bl msk)
                                        (Any.t.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g})
                                          (callE.Call fn0 arg0)) = false := by
                                    cases h :
                                      cfilter_mask_check (msk_filter_out bl msk)
                                        (Any.t.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g})
                                          (callE.Call fn0 arg0)) <;> simp_all
                                  rw [
                                    sandbox_call_call_false_src
                                      (msk_filter_out bl msk) fn0 arg0 ktr_call Hmask_false]
                                  cStepsS
                                  iintro %empty
                                  exact False.elim empty.down.down
                            | Spawn fn0 arg0 =>
                                rw [Hit]
                                by_cases Hmask :
                                    cfilter_mask_check (msk_filter_out bl msk) (EventNat.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventNat.{g})
                                        (callE.Spawn fn0 arg0)) = true
                                · have Hmask_tgt :
                                      cfilter_mask_check msk (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          (callE.Spawn fn0 arg0)) = true := by
                                    have Hmask_raw :
                                        (msk_filter_out bl msk) EventNat.{g}
                                          (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                                            EventNat.{g} (callE.Spawn fn0 arg0)) = true := by
                                      simpa [cfilter_mask_check, SB.msk_default,
                                        subevent_call_cris_eq] using Hmask
                                    rcases (bool_decide_eq_true _).1
                                        (by
                                          simpa [msk_filter_out, subevent_call_cris_eq]
                                            using Hmask_raw) with
                                      ⟨_, Hmsk⟩
                                    simp [cfilter_mask_check, subevent_call_cris_eq, Hmsk]
                                  rw [
                                    sandbox_call_spawn_true_src
                                      (msk_filter_out bl msk) fn0 arg0 ktr_call Hmask,
                                    sandbox_call_spawn_true_tgt msk fn0 arg0 ktr_call Hmask_tgt]
                                  cSpawn as (tid)
                                  iapply wsim_progress
                                  iintro WINV
                                  iapply (CIH
                                    ⟨ktr_call
                                      tid,
                                      false, false⟩)
                                  iframe
                                · have Hmask_false :
                                      cfilter_mask_check (msk_filter_out bl msk) (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          (callE.Spawn fn0 arg0)) = false := by
                                    cases h :
                                      cfilter_mask_check (msk_filter_out bl msk)
                                        (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          (callE.Spawn fn0 arg0)) <;> simp_all
                                  rw [
                                    sandbox_call_spawn_false_src
                                      (msk_filter_out bl msk) fn0 arg0 ktr_call Hmask_false]
                                  cStepsS
                                  iintro %empty
                                  exact False.elim empty.down.down
                            | Yield tid0 =>
                                rw [Hit]
                                by_cases Hmask :
                                    cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventUnit.{g})
                                        (callE.Yield tid0)) = true
                                · have Hmask_tgt :
                                      cfilter_mask_check msk (EventUnit.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g})
                                          (callE.Yield tid0)) = true := by
                                    simpa [cfilter_mask_check, msk_filter_out, subevent_call_cris_eq]
                                      using Hmask
                                  rw [
                                    sandbox_call_yield_true_src
                                      (msk_filter_out bl msk) tid0 ktr_call Hmask,
                                    sandbox_call_yield_true_tgt msk tid0 ktr_call Hmask_tgt]
                                  iapply wsim_yield
                                  isplitl [IST]
                                  · iexact IST
                                  · iintro IST
                                    iapply wsim_progress
                                    iintro WINV
                                    iapply (CIH
                                      ⟨ktr_call PUnit.unit, false, false⟩)
                                    iframe
                                · have Hmask_false :
                                      cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g})
                                          (callE.Yield tid0)) = false := by
                                    cases h :
                                      cfilter_mask_check (msk_filter_out bl msk)
                                        (EventUnit.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g})
                                          (callE.Yield tid0)) <;> simp_all
                                  rw [
                                    sandbox_call_yield_false_src
                                      (msk_filter_out bl msk) tid0 ktr_call Hmask_false]
                                  cStepsS
                                  iintro %empty
                                  exact False.elim empty.down.down
                            | GetTid =>
                                rw [Hit]
                                by_cases Hmask :
                                    cfilter_mask_check (msk_filter_out bl msk) (EventNat.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventNat.{g})
                                        callE.GetTid) = true
                                · have Hmask_tgt :
                                      cfilter_mask_check msk (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          callE.GetTid) = true := by
                                    simpa [cfilter_mask_check, msk_filter_out, subevent_call_cris_eq]
                                      using Hmask
                                  rw [
                                    sandbox_call_gettid_true_src
                                      (msk_filter_out bl msk) ktr_call Hmask,
                                    sandbox_call_gettid_true_tgt msk ktr_call Hmask_tgt]
                                  cStep as (tid)
                                  iapply wsim_progress
                                  iintro WINV
                                  iapply (CIH
                                    ⟨ktr_call
                                      tid,
                                      false, false⟩)
                                  iframe
                                · have Hmask_false :
                                      cfilter_mask_check (msk_filter_out bl msk) (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          callE.GetTid) = false := by
                                    cases h :
                                      cfilter_mask_check (msk_filter_out bl msk) (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          callE.GetTid) <;> simp_all
                                  rw [
                                    sandbox_call_gettid_false_src
                                      (msk_filter_out bl msk) ktr_call Hmask_false]
                                  cStepsS
                                  iintro %empty
                                  exact False.elim empty.down.down
                          · rcases Hrest with ⟨V, s, ktr, Hit⟩ | Hrest
                            · cases s with
                              | SPut k v =>
                                  rw [Hit]
                                  by_cases Hmask :
                                      cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g}) (pgE.SPut k v)) = true
                                  · have Hmask_tgt :
                                        cfilter_mask_check msk (EventUnit.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (EventUnit.{g}) (pgE.SPut k v)) = true := by
                                      simpa [cfilter_mask_check, msk_filter_out, subevent_pg_cris_eq]
                                        using Hmask
                                    rw [
                                      sandbox_pg_sput_true_src
                                        (msk_filter_out bl msk) k v ktr Hmask,
                                      sandbox_pg_sput_true_tgt msk k v ktr Hmask_tgt]
                                    have Hdirect :
                                        msk EventUnit.{g}
                                          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                            EventUnit.{g} (pgE.SPut k v)) = true := by
                                      simpa [cfilter_mask_check, SB.msk_default,
                                        subevent_pg_cris_eq] using Hmask_tgt
                                    unfold msim_sput_src msim_sput_tgt
                                    have HIN :
                                        k.scope ∈ (LawfulSet.ofList (Mod.scopes m) : GSet String) := by
                                      rw [← LawfulSet.mem_ofList]
                                      exact HPUT k v Hdirect
                                    iunfold IstEq in IST
                                    unfold IstEq
                                    iapply (wsim_sput_eq (STATE := STATE)
                                      fl_src fl_tgt
                                      (LawfulSet.ofList (Mod.scopes m) : GSet String) (∅, ∅) g0
                                      (ist_with_eq
                                        (state_eq
                                          (LawfulSet.ofList (Mod.scopes m) : GSet String)
                                          STATE))
                                      ps pt k v
                                      (fun u =>
                                        SB.sandbox (msk_filter_out bl msk)
                                          (ktr u))
                                      (fun u => SB.sandbox msk (ktr u)) HIN)
                                    isplitl [IST]
                                    · iexact IST
                                    · iintro IST
                                      iapply wsim_progress
                                      iintro WINV
                                      iapply (CIH
                                        ⟨ktr PUnit.unit, false, false⟩)
                                      iframe
                                  · have Hmask_false :
                                        cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (EventUnit.{g}) (pgE.SPut k v)) = false := by
                                      cases h :
                                        cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (EventUnit.{g}) (pgE.SPut k v)) <;> simp_all
                                    rw [
                                      sandbox_pg_sput_false_src
                                        (msk_filter_out bl msk) k v ktr Hmask_false]
                                    cStepsS
                                    iintro %empty
                                    exact False.elim empty.down.down
                              | SGet k =>
                                  rw [Hit]
                                  by_cases Hmask :
                                      cfilter_mask_check (msk_filter_out bl msk) (Any.t.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g}) (pgE.SGet k)) = true
                                  · have Hmask_tgt :
                                        cfilter_mask_check msk (Any.t.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (Any.t.{g}) (pgE.SGet k)) = true := by
                                      simpa [cfilter_mask_check, msk_filter_out, subevent_pg_cris_eq]
                                        using Hmask
                                    rw [
                                      sandbox_pg_sget_true_src
                                        (msk_filter_out bl msk) k ktr Hmask,
                                      sandbox_pg_sget_true_tgt msk k ktr Hmask_tgt]
                                    have Hdirect :
                                        msk Any.t.{g}
                                          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                            Any.t.{g} (pgE.SGet k)) = true := by
                                      simpa [cfilter_mask_check, SB.msk_default,
                                        subevent_pg_cris_eq] using Hmask_tgt
                                    have HIN :
                                        k.scope ∈ (LawfulSet.ofList (Mod.scopes m) : GSet String) := by
                                      rw [← LawfulSet.mem_ofList]
                                      exact HGET k Hdirect
                                    iunfold IstEq in IST
                                    unfold IstEq
                                    iapply (wsim_sget_eq (STATE := STATE)
                                      fl_src fl_tgt
                                      (LawfulSet.ofList (Mod.scopes m) : GSet String) (∅, ∅) g0
                                      (ist_with_eq
                                        (state_eq
                                          (LawfulSet.ofList (Mod.scopes m) : GSet String)
                                          STATE))
                                      ps pt k
                                      (fun v0 =>
                                        SB.sandbox (msk_filter_out bl msk) (ktr v0))
                                      (fun v0 => SB.sandbox msk (ktr v0)) HIN)
                                    isplitl [IST]
                                    · iexact IST
                                    · iintro %v0 IST
                                      iapply wsim_progress
                                      iintro WINV
                                      iapply (CIH ⟨ktr v0, false, false⟩)
                                      iframe
                                  · have Hmask_false :
                                        cfilter_mask_check (msk_filter_out bl msk) (Any.t.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (Any.t.{g}) (pgE.SGet k)) = false := by
                                      cases h :
                                        cfilter_mask_check (msk_filter_out bl msk) (Any.t.{g})
                                          (subevent (E := pgE)
                                            (F := crisE «Σ»)
                                            (Any.t.{g}) (pgE.SGet k)) <;> simp_all
                                    rw [
                                      sandbox_pg_sget_false_src
                                        (msk_filter_out bl msk) k ktr Hmask_false]
                                    cStepsS
                                    iintro %empty
                                    exact False.elim empty.down.down
                            · rcases Hrest with ⟨V, ev, ktr, Hit⟩
                              cases ev with
                              | Choose =>
                                  rw [Hit]
                                  rw [
                                    sandbox_core_choose_src (msk_filter_out bl msk) V ktr,
                                    sandbox_core_choose_tgt msk V ktr]
                                  cStepsT
                                  iintro %q
                                  cForceS q
                                  iapply wsim_progress
                                  iintro WINV
                                  iapply (CIH
                                    ⟨ktr q, false, false⟩)
                                  iframe
                              | Take =>
                                  rw [Hit]
                                  by_cases Hpass :
                                      cfilter_mask_check (msk_filter_out bl msk) V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ») V
                                          (coreE.Take V)) = true
                                  · have Hpass_tgt :
                                        cfilter_mask_check msk V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ») V
                                            (coreE.Take V)) = true := by
                                      simpa [cfilter_mask_check, msk_filter_out, subevent_core_cris_eq]
                                        using Hpass
                                    rw [
                                      sandbox_core_take_true_src (msk_filter_out bl msk) V ktr Hpass,
                                      sandbox_core_take_true_tgt msk V ktr Hpass_tgt]
                                    cStepsS
                                    iintro %q
                                    cForceT q
                                    iapply wsim_progress
                                    iintro WINV
                                    iapply (CIH
                                      ⟨ktr q, false, false⟩)
                                    iframe
                                  · have Hpass_false :
                                        cfilter_mask_check (msk_filter_out bl msk) V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ») V
                                            (coreE.Take V)) = false := by
                                      cases h :
                                        cfilter_mask_check (msk_filter_out bl msk) V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ») V
                                            (coreE.Take V)) <;> simp_all
                                    rw [
                                      sandbox_core_take_false_src
                                        (msk_filter_out bl msk) V ktr Hpass_false]
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                              | @IO O _ fn arg =>
                                  rw [Hit]
                                  by_cases Hmask :
                                      cfilter_mask_check (msk_filter_out bl msk) V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ»)
                                          V
                                          (coreE.IO (O := O) (I := V) fn arg)) = true
                                  · have Hmask_tgt :
                                        cfilter_mask_check msk V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ»)
                                            V
                                            (coreE.IO (O := O) (I := V) fn arg)) = true := by
                                      simpa [cfilter_mask_check, msk_filter_out,
                                        subevent_core_cris_eq] using Hmask
                                    rw [
                                      sandbox_core_io_true_src
                                        (msk_filter_out bl msk) fn arg ktr Hmask,
                                      sandbox_core_io_true_tgt msk fn arg ktr Hmask_tgt]
                                    cStep as (ret)
                                    iapply wsim_progress
                                    iintro WINV
                                    iapply (CIH
                                      ⟨ktr ret, false, false⟩)
                                    iframe
                                  · have Hmask_false :
                                        cfilter_mask_check (msk_filter_out bl msk) V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ»)
                                            V
                                            (coreE.IO (O := O) (I := V) fn arg)) = false := by
                                      cases h :
                                        cfilter_mask_check (msk_filter_out bl msk) V
                                          (subevent (E := coreE)
                                            (F := crisE «Σ»)
                                            V
                                            (coreE.IO (O := O) (I := V) fn arg)) <;> simp_all
                                    rw [
                                      sandbox_core_io_false_src
                                        (msk_filter_out bl msk) fn arg ktr Hmask_false]
                                    cStepsS
                                    iintro %empty
                                    exact False.elim empty.down.down
                )
                (a := ⟨itr, false, false⟩))
              iexact IST

private theorem filter_elim_call_absent (bl : GSet String)
    (m : Mod.t.{g} «Σ») (msk : emask.{g} «Σ»)
    (fn : String) (arg : Any.t.{g})
    (SUB : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems m) : GSet fname) ## bl)
    (Hsrc :
      msk Any.t.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) = true)
    (Htgt :
      (msk_filter_out bl msk) Any.t.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn arg)) = false) :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems m)) (fname.funid fn) = none := by
  have Hfn_in : fn ∈ bl := by
    by_contra Hnotin
    have Htgt_true :
        (msk_filter_out bl msk) Any.t.{g}
          (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
            Any.t.{g} (callE.Call fn arg)) = true := by
      have Hsrc' := Hsrc
      rw [subevent_call_cris_eq] at Hsrc'
      simp [msk_filter_out, subevent_call_cris_eq, Hnotin, Hsrc', bool_decide_True]
    rw [Htgt_true] at Htgt
    simp at Htgt
  rw [sandbox_fnsemmap_lookup]
  cases hfn : PartialMap.get? (Mod.fnsems m) (fname.funid fn) with
  | none =>
      simp
  | some opt =>
      exfalso
      have Hdom : fname.funid fn ∈ FinMapDom.dom (Mod.fnsems m) :=
        Iris.Std.elem_of_dom_2 hfn
      have Hfid :
          fn ∈ get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems m) : GSet fname) := by
        rw [elem_of_get_fids_dom]
        exact Hdom
      exact SUB fn ⟨Hfid, Hfn_in⟩

private theorem filter_elim_spawn_absent (bl : GSet String)
    (m : Mod.t.{g} «Σ») (msk : emask.{g} «Σ»)
    (fn : String) (arg : Any.t.{g})
    (SUB : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems m) : GSet fname) ## bl)
    (Hsrc :
      msk EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) = true)
    (Htgt :
      (msk_filter_out bl msk) EventNat.{g}
        (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn arg)) = false) :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems m)) (fname.funid fn) = none := by
  have Hfn_in : fn ∈ bl := by
    by_contra Hnotin
    have Htgt_true :
        (msk_filter_out bl msk) EventNat.{g}
          (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
            EventNat.{g} (callE.Spawn fn arg)) = true := by
      have Hsrc' := Hsrc
      rw [subevent_call_cris_eq] at Hsrc'
      simp [msk_filter_out, subevent_call_cris_eq, Hnotin, Hsrc', bool_decide_True]
    rw [Htgt_true] at Htgt
    simp at Htgt
  rw [sandbox_fnsemmap_lookup]
  cases hfn : PartialMap.get? (Mod.fnsems m) (fname.funid fn) with
  | none =>
      simp
  | some opt =>
      exfalso
      have Hdom : fname.funid fn ∈ FinMapDom.dom (Mod.fnsems m) :=
        Iris.Std.elem_of_dom_2 hfn
      have Hfid :
          fn ∈ get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems m) : GSet fname) := by
        rw [elem_of_get_fids_dom]
        exact Hdom
      exact SUB fn ⟨Hfid, Hfn_in⟩


set_option maxHeartbeats 1200000 in
@[rocq_alias CFilter.simF_filter_elim]
private theorem simF_filter_elim {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α] [STATE : stateGS «Σ»]
    (bl : GSet String) (m : Mod.t.{g} «Σ»)
    (SUB : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems m) : GSet fname) ## bl) (fn : fname) :
    ⊢@{iProp «Σ»} ISim.sim_fun contextuality.closed m (filter bl m) (IstEq m) fn := by
    iunfold ISim.sim_fun
    iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
    rw [← (ISim.fnsem_ext_closed _ _).mp EXTS] at Hfs ⊢
    rw [← (ISim.fnsem_ext_closed _ _).mp EXTT]
    rw [sandbox_fnsemmap_lookup] at Hfs
    obtain ⟨v, hlookup, hmap⟩ := Option.bind_eq_some_iff.mp Hfs
    obtain ⟨⟨msk, bd⟩, hv, Hbody⟩ := Option.map_eq_some_iff.mp hmap
    subst v fs
    have Hscope := Mod.well_scoped_fns m fn (msk, bd) (by
      rw [lookup_omap_id]
      rw [hlookup]
      rfl)
    rcases Hscope with ⟨HPUT, HGET⟩
    iexists SB.sandbox_body (filter_fnsem bl (msk, bd))
    isplitl []
    · ipure_intro
      rw [sandbox_fnsemmap_lookup]
      unfold filter Mod.fnsems
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
      change (Mod.fnsems m)[fn]? = some (some (msk, bd)) at hlookup
      rw [hlookup]
      rfl
    · iunfold isim_fsem
      imodintro
      iintro %arg IST WINV
      unfold filter_fnsem SB.sandbox_body
      dsimp only [Prod.fst, Prod.snd]
      generalize hitr : bd arg = itr
      clear hitr arg
      iapply (isim_coind
              (fl_src := sandbox_fnsemmap (Mod.fnsems m))
              (fl_tgt := sandbox_fnsemmap (Mod.fnsems (filter bl m)))
              (Ist := IstEq (STATE := STATE) m)
              (grel := (ibot («Σ» := «Σ»)))
              (A := FilterIntroState «Σ»)
              (P := fun _ => iprop(IstEq (STATE := STATE) m ∗ winv (∅, ∅)))
              (RsA := fun _ => Any.t.{g})
              (RtA := fun _ => Any.t.{g})
              (RRA := fun _ => ist_with_eq (IstEq (STATE := STATE) m))
              (psA := fun a => a.ps) (ptA := fun a => a.pt)
              (srcA := fun a => SB.sandbox msk a.itr)
              (tgtA := fun a => SB.sandbox (msk_filter_out bl msk) a.itr)
              (COIND := by
                intro g0 INC CIH a
                rcases a with ⟨itr, ps, pt⟩
                dsimp
                istart
                iintro HCTX
                icases HCTX with ⟨IST, WINV⟩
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
                  iapply isim_progress
                  iapply (CIH ⟨itr_tau, false, false⟩)
                  iframe
                · rcases Hrest with ⟨P0, itr_assume, Hit⟩ | Hrest
                  · rw [Hit]
                    by_cases Hmask :
                        cfilter_mask_check msk (EventUnit.{g})
                          (subevent (E := agE «Σ»)
                            (F := crisE «Σ»)
                            (EventUnit.{g}) (agE.Assume P0)) = true
                    · have Hmask_tgt :
                          cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                            (subevent (E := agE «Σ»)
                              (F := crisE «Σ»)
                              (EventUnit.{g}) (agE.Assume P0)) = true := by
                        simpa [cfilter_mask_check, msk_filter_out] using! Hmask
                      rw [
                        sandbox_ag_assume_true_src msk P0 itr_assume Hmask,
                        sandbox_ag_assume_true_tgt
                          (msk_filter_out bl msk) P0 itr_assume Hmask_tgt]
                      cStepsS
                      cStepsT
                      cForceT
                      iframe
                      cStepsT
                      iapply isim_progress
                      iapply (CIH ⟨itr_assume, false, false⟩)
                      iframe
                    · have Hmask_false :
                          cfilter_mask_check msk (EventUnit.{g})
                            (subevent (E := agE «Σ»)
                              (F := crisE «Σ»)
                              (EventUnit.{g}) (agE.Assume P0)) = false := by
                        cases h :
                          cfilter_mask_check msk (EventUnit.{g})
                            (subevent (E := agE «Σ»)
                              (F := crisE «Σ»)
                              (EventUnit.{g}) (agE.Assume P0)) <;> simp_all
                      rw [sandbox_ag_assume_false_src msk P0 itr_assume Hmask_false]
                      iapply isim_take_src
                      iintro %empty
                      exact False.elim empty.down.down
                  · rcases Hrest with ⟨res, ktr_assume, Hit⟩ | Hrest
                    · rw [Hit]
                      rw [
                        sandbox_ag_assume_res_src msk res ktr_assume,
                        sandbox_ag_assume_res_tgt (msk_filter_out bl msk) res ktr_assume]
                      cStepsS
                      cStepsT
                      cForceT
                      iframe
                      cStepsT
                      iapply isim_progress
                      iapply (CIH
                        ⟨ktr_assume PUnit.unit, false, false⟩)
                      iframe
                    · rcases Hrest with ⟨P1, itr_guarantee, Hit⟩ | Hrest
                      · rw [Hit]
                        rw [
                          sandbox_ag_guarantee_src msk P1 itr_guarantee,
                          sandbox_ag_guarantee_tgt (msk_filter_out bl msk) P1 itr_guarantee]
                        cStepsT
                        cForceS
                        iframe
                        iapply isim_progress
                        iapply (CIH ⟨itr_guarantee, false, false⟩)
                        iframe
                      · rcases Hrest with ⟨V, c, ktr_call, Hit⟩ | Hrest
                        · cases c with
                          | Call fn0 arg0 =>
                              rw [Hit]
                              by_cases Hmask :
                                  cfilter_mask_check msk (Any.t.{g})
                                    (subevent (E := callE)
                                      (F := crisE «Σ»)
                                      (Any.t.{g})
                                      (callE.Call fn0 arg0)) = true
                              · by_cases Hmask_tgt :
                                  cfilter_mask_check (msk_filter_out bl msk)
                                    (Any.t.{g})
                                    (subevent (E := callE)
                                      (F := crisE «Σ»)
                                      (Any.t.{g})
                                      (callE.Call fn0 arg0)) = true
                                · rw [
                                    sandbox_call_call_true_src msk fn0 arg0 ktr_call Hmask,
                                    sandbox_call_call_true_tgt
                                      (msk_filter_out bl msk) fn0 arg0 ktr_call Hmask_tgt]
                                  iapply isim_call
                                  isplitl [IST]
                                  · iexact IST
                                  · iintro %ret IST
                                    iapply isim_progress
                                    iapply (CIH
                                      ⟨ktr_call ret, false, false⟩)
                                    iframe
                                · have Hmask_tgt_false :
                                      cfilter_mask_check (msk_filter_out bl msk)
                                        (Any.t.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g})
                                          (callE.Call fn0 arg0)) = false := by
                                    cases h :
                                      cfilter_mask_check (msk_filter_out bl msk)
                                        (Any.t.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g})
                                          (callE.Call fn0 arg0)) <;> simp_all
                                  rw [sandbox_call_call_true_src msk fn0 arg0 ktr_call Hmask]
                                  iapply (isim_call_none
                                    (fl_src := sandbox_fnsemmap (Mod.fnsems m))
                                    (fl_tgt := sandbox_fnsemmap (Mod.fnsems (filter bl m)))
                                    (Ist := IstEq (STATE := STATE) m)
                                    (grel := g0)
                                    (RR := ist_with_eq
                                      (IstEq (STATE := STATE) m))
                                    (ps := ps) (pt := pt)
                                    (k_src := fun ret : Any.t.{g} =>
                                      SB.sandbox msk (ktr_call ret))
                                    (i_tgt :=
                                      SB.sandbox (msk_filter_out bl msk)
                                        (ret <- trigger (E := callE)
                                            (F := crisE «Σ»)
                                            (Any.t.{g})
                                            (callE.Call fn0 arg0) ;;
                                          ktr_call ret))
                                    (fn := fn0) (varg := arg0))
                                  have Hmask_src_raw :
                                      msk Any.t.{g}
                                          (subevent (E := callE.{g})
                                            (F := crisE.{g} «Σ»)
                                            Any.t.{g} (callE.Call fn0 arg0)) = true := by
                                    simpa [cfilter_mask_check, SB.msk_default,
                                      subevent_call_cris_eq] using Hmask
                                  have Hmask_tgt_raw :
                                      (msk_filter_out bl msk) Any.t.{g}
                                          (subevent (E := callE.{g})
                                            (F := crisE.{g} «Σ»)
                                            Any.t.{g} (callE.Call fn0 arg0)) = false := by
                                    simpa [cfilter_mask_check, SB.msk_default,
                                      subevent_call_cris_eq] using Hmask_tgt_false
                                  exact filter_elim_call_absent bl m msk fn0 arg0 SUB
                                    Hmask_src_raw Hmask_tgt_raw
                              · have Hmask_false :
                                    cfilter_mask_check msk (Any.t.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (Any.t.{g})
                                        (callE.Call fn0 arg0)) = false := by
                                  cases h :
                                    cfilter_mask_check msk (Any.t.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (Any.t.{g})
                                        (callE.Call fn0 arg0)) <;> simp_all
                                rw [
                                  sandbox_call_call_false_src
                                    msk fn0 arg0 ktr_call Hmask_false]
                                cStepsS
                                exact False.elim _q.down.down
                          | Spawn fn0 arg0 =>
                              rw [Hit]
                              by_cases Hmask :
                                  cfilter_mask_check msk (EventNat.{g})
                                    (subevent (E := callE)
                                      (F := crisE «Σ»)
                                      (EventNat.{g})
                                      (callE.Spawn fn0 arg0)) = true
                              · by_cases Hmask_tgt :
                                  cfilter_mask_check (msk_filter_out bl msk) (EventNat.{g})
                                    (subevent (E := callE)
                                      (F := crisE «Σ»)
                                      (EventNat.{g})
                                      (callE.Spawn fn0 arg0)) = true
                                · rw [
                                    sandbox_call_spawn_true_src msk fn0 arg0 ktr_call Hmask,
                                    sandbox_call_spawn_true_tgt
                                      (msk_filter_out bl msk) fn0 arg0 ktr_call Hmask_tgt]
                                  iapply isim_spawn
                                  iintro %tid
                                  iapply isim_progress
                                  iapply (CIH
                                    ⟨ktr_call
                                      tid,
                                      false, false⟩)
                                  iframe
                                · have Hmask_tgt_false :
                                      cfilter_mask_check (msk_filter_out bl msk) (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          (callE.Spawn fn0 arg0)) = false := by
                                    cases h :
                                      cfilter_mask_check (msk_filter_out bl msk) (EventNat.{g})
                                        (subevent (E := callE)
                                          (F := crisE «Σ»)
                                          (EventNat.{g})
                                          (callE.Spawn fn0 arg0)) <;> simp_all
                                  rw [sandbox_call_spawn_true_src msk fn0 arg0 ktr_call Hmask]
                                  iapply (isim_spawn_none
                                    (fl_src := sandbox_fnsemmap (Mod.fnsems m))
                                    (fl_tgt := sandbox_fnsemmap (Mod.fnsems (filter bl m)))
                                    (Ist := IstEq (STATE := STATE) m)
                                    (grel := g0)
                                    (RR := ist_with_eq
                                      (IstEq (STATE := STATE) m))
                                    (ps := ps) (pt := pt)
                                    (k_src := fun tid : EventNat.{g} =>
                                      SB.sandbox msk
                                        (ktr_call tid))
                                    (i_tgt :=
                                      SB.sandbox (msk_filter_out bl msk)
                                        (tid <- trigger (E := callE)
                                            (F := crisE «Σ»)
                                            (EventNat.{g})
                                            (callE.Spawn fn0 arg0) ;;
                                          ktr_call tid))
                                    (fn := fn0) (varg := arg0))
                                  have Hmask_src_raw :
                                      msk EventNat.{g}
                                          (subevent (E := callE.{g})
                                            (F := crisE.{g} «Σ»)
                                            EventNat.{g} (callE.Spawn fn0 arg0)) = true := by
                                    simpa [cfilter_mask_check, SB.msk_default,
                                      subevent_call_cris_eq] using Hmask
                                  have Hmask_tgt_raw :
                                      (msk_filter_out bl msk) EventNat.{g}
                                          (subevent (E := callE.{g})
                                            (F := crisE.{g} «Σ»)
                                            EventNat.{g} (callE.Spawn fn0 arg0)) = false := by
                                    simpa [cfilter_mask_check, SB.msk_default,
                                      subevent_call_cris_eq] using Hmask_tgt_false
                                  exact filter_elim_spawn_absent bl m msk fn0 arg0 SUB
                                    Hmask_src_raw Hmask_tgt_raw
                              · have Hmask_false :
                                    cfilter_mask_check msk (EventNat.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventNat.{g})
                                        (callE.Spawn fn0 arg0)) = false := by
                                  cases h :
                                    cfilter_mask_check msk (EventNat.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventNat.{g})
                                        (callE.Spawn fn0 arg0)) <;> simp_all
                                rw [
                                  sandbox_call_spawn_false_src
                                    msk fn0 arg0 ktr_call Hmask_false]
                                cStepsS
                                exact False.elim _q.down.down
                          | Yield tid0 =>
                              rw [Hit]
                              by_cases Hmask :
                                  cfilter_mask_check msk (EventUnit.{g})
                                    (subevent (E := callE)
                                      (F := crisE «Σ»)
                                      (EventUnit.{g})
                                      (callE.Yield tid0)) = true
                              · have Hmask_tgt :
                                    cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventUnit.{g})
                                        (callE.Yield tid0)) = true := by
                                  simpa [cfilter_mask_check, msk_filter_out, subevent_call_cris_eq]
                                    using Hmask
                                rw [
                                  sandbox_call_yield_true_src msk tid0 ktr_call Hmask,
                                  sandbox_call_yield_true_tgt
                                    (msk_filter_out bl msk) tid0 ktr_call Hmask_tgt]
                                iapply isim_yield
                                isplitl [IST]
                                · iexact IST
                                · iintro IST
                                  iapply isim_progress
                                  iapply (CIH
                                    ⟨ktr_call
                                      PUnit.unit,
                                      false, false⟩)
                                  iframe
                              · have Hmask_false :
                                    cfilter_mask_check msk (EventUnit.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventUnit.{g})
                                        (callE.Yield tid0)) = false := by
                                  cases h :
                                    cfilter_mask_check msk (EventUnit.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventUnit.{g})
                                        (callE.Yield tid0)) <;> simp_all
                                rw [
                                  sandbox_call_yield_false_src
                                    msk tid0 ktr_call Hmask_false]
                                cStepsS
                                exact False.elim _q.down.down
                          | GetTid =>
                              rw [Hit]
                              by_cases Hmask :
                                  cfilter_mask_check msk (EventNat.{g})
                                    (subevent (E := callE)
                                      (F := crisE «Σ»)
                                      (EventNat.{g})
                                      callE.GetTid) = true
                              · have Hmask_tgt :
                                    cfilter_mask_check (msk_filter_out bl msk) (EventNat.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventNat.{g})
                                        callE.GetTid) = true := by
                                  simpa [cfilter_mask_check, msk_filter_out, subevent_call_cris_eq]
                                    using Hmask
                                rw [
                                  sandbox_call_gettid_true_src msk ktr_call Hmask,
                                  sandbox_call_gettid_true_tgt
                                    (msk_filter_out bl msk) ktr_call Hmask_tgt]
                                cStep as (tid)
                                iapply isim_progress
                                iapply (CIH
                                  ⟨ktr_call
                                    tid,
                                    false, false⟩)
                                iframe
                              · have Hmask_false :
                                    cfilter_mask_check msk (EventNat.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventNat.{g})
                                        callE.GetTid) = false := by
                                  cases h :
                                    cfilter_mask_check msk (EventNat.{g})
                                      (subevent (E := callE)
                                        (F := crisE «Σ»)
                                        (EventNat.{g})
                                        callE.GetTid) <;> simp_all
                                rw [
                                  sandbox_call_gettid_false_src
                                    msk ktr_call Hmask_false]
                                cStepsS
                                exact False.elim _q.down.down
                        · rcases Hrest with ⟨V, s, ktr, Hit⟩ | Hrest
                          · cases s with
                            | SPut k v =>
                                rw [Hit]
                                by_cases Hmask :
                                    cfilter_mask_check msk (EventUnit.{g})
                                      (subevent (E := pgE)
                                        (F := crisE «Σ»)
                                        (EventUnit.{g}) (pgE.SPut k v)) = true
                                · have Hmask_tgt :
                                      cfilter_mask_check (msk_filter_out bl msk) (EventUnit.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g}) (pgE.SPut k v)) = true := by
                                    simpa [cfilter_mask_check, msk_filter_out, subevent_pg_cris_eq]
                                      using Hmask
                                  rw [
                                    sandbox_pg_sput_true_src msk k v ktr Hmask,
                                    sandbox_pg_sput_true_tgt
                                      (msk_filter_out bl msk) k v ktr Hmask_tgt]
                                  have Hdirect :
                                      msk EventUnit.{g}
                                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                          EventUnit.{g} (pgE.SPut k v)) = true := by
                                    simpa [cfilter_mask_check, SB.msk_default,
                                      subevent_pg_cris_eq] using Hmask
                                  have HIN :
                                      k.scope ∈ (LawfulSet.ofList (Mod.scopes m) : GSet String) := by
                                    rw [← LawfulSet.mem_ofList]
                                    exact HPUT k v Hdirect
                                  iunfold IstEq in IST
                                  unfold IstEq
                                  iapply (isim_sput_eq (STATE := STATE)
                                    (sandbox_fnsemmap (Mod.fnsems m))
                                    (sandbox_fnsemmap (Mod.fnsems (filter bl m)))
                                    (LawfulSet.ofList (Mod.scopes m) : GSet String) g0
                                    (ist_with_eq
                                      (state_eq
                                        (LawfulSet.ofList (Mod.scopes m) : GSet String)
                                        STATE))
                                    ps pt k v
                                    (fun u => SB.sandbox msk (ktr u))
                                    (fun u =>
                                      SB.sandbox (msk_filter_out bl msk)
                                        (ktr u)) HIN)
                                  isplitl [IST]
                                  · iexact IST
                                  · iintro IST
                                    iapply isim_progress
                                    iapply (CIH ⟨ktr PUnit.unit, false, false⟩)
                                    iframe
                                · have Hmask_false :
                                      cfilter_mask_check msk (EventUnit.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g}) (pgE.SPut k v)) = false := by
                                    cases h :
                                      cfilter_mask_check msk (EventUnit.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (EventUnit.{g}) (pgE.SPut k v)) <;> simp_all
                                  rw [sandbox_pg_sput_false_src msk k v ktr Hmask_false]
                                  cStepsS
                                  exact False.elim _q.down.down
                            | SGet k =>
                                rw [Hit]
                                by_cases Hmask :
                                    cfilter_mask_check msk (Any.t.{g})
                                      (subevent (E := pgE)
                                        (F := crisE «Σ»)
                                        (Any.t.{g}) (pgE.SGet k)) = true
                                · have Hmask_tgt :
                                      cfilter_mask_check (msk_filter_out bl msk)
                                        (Any.t.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g}) (pgE.SGet k)) = true := by
                                    simpa [cfilter_mask_check, msk_filter_out, subevent_pg_cris_eq]
                                      using Hmask
                                  rw [
                                    sandbox_pg_sget_true_src msk k ktr Hmask,
                                    sandbox_pg_sget_true_tgt
                                      (msk_filter_out bl msk) k ktr Hmask_tgt]
                                  have Hdirect :
                                      msk Any.t.{g}
                                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                                          Any.t.{g} (pgE.SGet k)) = true := by
                                    simpa [cfilter_mask_check, SB.msk_default,
                                      subevent_pg_cris_eq] using Hmask
                                  have HIN :
                                      k.scope ∈ (LawfulSet.ofList (Mod.scopes m) : GSet String) := by
                                    rw [← LawfulSet.mem_ofList]
                                    exact HGET k Hdirect
                                  iunfold IstEq in IST
                                  unfold IstEq
                                  iapply (isim_sget_eq (STATE := STATE)
                                    (sandbox_fnsemmap (Mod.fnsems m))
                                    (sandbox_fnsemmap (Mod.fnsems (filter bl m)))
                                    (LawfulSet.ofList (Mod.scopes m) : GSet String) g0
                                    (ist_with_eq
                                      (state_eq
                                        (LawfulSet.ofList (Mod.scopes m) : GSet String)
                                        STATE))
                                    ps pt k
                                    (fun v0 => SB.sandbox msk (ktr v0))
                                    (fun v0 =>
                                      SB.sandbox (msk_filter_out bl msk) (ktr v0)) HIN)
                                  isplitl [IST]
                                  · iexact IST
                                  · iintro %v0 IST
                                    iapply isim_progress
                                    iapply (CIH ⟨ktr v0, false, false⟩)
                                    iframe
                                · have Hmask_false :
                                      cfilter_mask_check msk (Any.t.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g}) (pgE.SGet k)) = false := by
                                    cases h :
                                      cfilter_mask_check msk (Any.t.{g})
                                        (subevent (E := pgE)
                                          (F := crisE «Σ»)
                                          (Any.t.{g}) (pgE.SGet k)) <;> simp_all
                                  rw [sandbox_pg_sget_false_src msk k ktr Hmask_false]
                                  cStepsS
                                  exact False.elim _q.down.down
                          · rcases Hrest with ⟨V, ev, ktr, Hit⟩
                            cases ev with
                            | Choose =>
                                rw [Hit]
                                rw [
                                  sandbox_core_choose_src msk V ktr,
                                  sandbox_core_choose_tgt (msk_filter_out bl msk) V ktr]
                                cStepsT
                                cForceS _q
                                iapply isim_progress
                                iapply (CIH
                                  ⟨ktr _q,
                                    false, false⟩)
                                iframe
                            | Take =>
                                rw [Hit]
                                by_cases Hpass :
                                    cfilter_mask_check msk V
                                      (subevent (E := coreE)
                                        (F := crisE «Σ») V
                                        (coreE.Take V)) = true
                                · have Hpass_tgt :
                                      cfilter_mask_check (msk_filter_out bl msk) V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ») V
                                          (coreE.Take V)) = true := by
                                    simpa [cfilter_mask_check, msk_filter_out, subevent_core_cris_eq]
                                      using Hpass
                                  rw [
                                    sandbox_core_take_true_src msk V ktr Hpass,
                                    sandbox_core_take_true_tgt
                                      (msk_filter_out bl msk) V ktr Hpass_tgt]
                                  cStepsS
                                  cForceT _q
                                  iapply isim_progress
                                  iapply (CIH
                                    ⟨ktr _q,
                                      false, false⟩)
                                  iframe
                                · have Hpass_false :
                                      cfilter_mask_check msk V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ») V
                                          (coreE.Take V)) = false := by
                                    cases h :
                                      cfilter_mask_check msk V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ») V
                                          (coreE.Take V)) <;> simp_all
                                  rw [sandbox_core_take_false_src msk V ktr Hpass_false]
                                  iapply isim_take_src
                                  iintro %empty
                                  exact False.elim empty.down.down
                            | @IO O _ fn arg =>
                                rw [Hit]
                                by_cases Hmask :
                                    cfilter_mask_check msk V
                                      (subevent (E := coreE)
                                        (F := crisE «Σ»)
                                        V
                                        (coreE.IO (O := O) (I := V) fn arg)) = true
                                · have Hmask_tgt :
                                      cfilter_mask_check (msk_filter_out bl msk) V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ»)
                                          V
                                          (coreE.IO (O := O) (I := V) fn arg)) = true := by
                                    simpa [cfilter_mask_check, msk_filter_out,
                                      subevent_core_cris_eq] using Hmask
                                  rw [
                                    sandbox_core_io_true_src msk fn arg ktr Hmask,
                                    sandbox_core_io_true_tgt
                                      (msk_filter_out bl msk) fn arg ktr Hmask_tgt]
                                  cStep as (ret)
                                  iapply isim_progress
                                  iapply (CIH
                                    ⟨ktr
                                      ret,
                                      false, false⟩)
                                  iframe
                                · have Hmask_false :
                                      cfilter_mask_check msk V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ»)
                                          V
                                          (coreE.IO (O := O) (I := V) fn arg)) = false := by
                                    cases h :
                                      cfilter_mask_check msk V
                                        (subevent (E := coreE)
                                          (F := crisE «Σ»)
                                          V
                                          (coreE.IO (O := O) (I := V) fn arg)) <;> simp_all
                                  rw [sandbox_core_io_false_src msk fn arg ktr Hmask_false]
                                  cStepsS
                                  exact False.elim _q.down.down
              )
              (a := ⟨itr, false, false⟩))
      isplitl [IST]
      · iexact IST
      · iexact WINV

@[rocq_alias CFilter.sim_filter_intro]
theorem sim_filter_intro {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    (bl : GSet String) (m : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ISim.t contextuality.open (filter bl m) m := by
  cStartModSim (fun STATE => (IstEq (STATE := STATE) m))
  · rename_i STATE _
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
  · rename_i STATE _ fn Hfn
    iapply (simF_filter_intro (STATE := STATE) bl m fn Hfn)

@[rocq_alias CFilter.sim_filter_elim]
theorem sim_filter_elim {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    (bl : GSet String) (m : Mod.t.{g} «Σ»)
    (SUB : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems m) : GSet fname) ## bl) :
    ⊢@{iProp «Σ»} ISim.t contextuality.closed m (filter bl m) := by
  cStartModSim (fun STATE => (IstEq (STATE := STATE) m))
  · rename_i STATE _
    irename: state_init_src _ _ STATE => SRC
    irename: state_init_tgt _ _ STATE => TGT
    ihave EQ := (state_eq_init_same (STATE := STATE)
      (LawfulSet.ofList (Mod.scopes m)) (Mod.initial_st m)) $$ SRC TGT
    iexact EQ
  · rename_i _ _ Hwf
    intro k v hlookup
    cases v with
    | none =>
        exfalso
        have htarget :
            PartialMap.get? (Mod.fnsems (filter bl m)) k = some none := by
          unfold filter Mod.fnsems
          simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
          change Option.map (Option.map (filter_fnsem bl))
              (PartialMap.get? (Mod.fnsems m) k) = some none
          rw [hlookup]
          rfl
        have hsome := Hwf.wf_fns k none htarget
        simp at hsome
    | some x =>
        rfl
  · rename_i _ _ Hwf
    intro fn Hfn
    rw [Iris.Std.elem_of_dom] at Hfn ⊢
    unfold filter Mod.fnsems
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at Hfn ⊢
    cases h : (Mod.fnsems m)[fn]? with
    | none => simp [h] at Hfn
    | some opt => simp [h]
  · rename_i STATE _ fn _
    iapply (simF_filter_elim (STATE := STATE) bl m SUB fn)

@[rocq_alias CFilter.intro_filter]
theorem intro_filter {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    {τ : TypG.t.{g+1}}
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    [crisG0 : crisG Γ «Σ» α β τ]
    (fns : GSet String) (m : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      m (filter fns m) := by
  iapply (main_adequacy (Γ := Γ) (α := α) (β := β) (τ := τ)
    m (filter fns m))
  iapply (sim_filter_intro (Γ := Γ) (α := α) (β := β) fns m)

@[rocq_alias CFilter.elim_filter]
theorem elim_filter {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    {τ : TypG.t.{g+1}}
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    [crisG0 : crisG Γ «Σ» α β τ]
    (bl : GSet String) (m : Mod.t.{g} «Σ»)
    (SUB : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems m) : GSet fname) ## bl) :
    ⊢@{iProp «Σ»} refines (Γ := Γ) (α := α) (β := β)
      (filter bl m) m := by
  iapply (ISim_closed_adequacy (Γ := Γ) (α := α) (β := β) (τ := τ)
    (filter bl m) m)
  iapply (sim_filter_elim (Γ := Γ) (α := α) (β := β) bl m SUB)

private theorem compile_none_eq_triggerUB
    (ms : LMod.t.{g} (GRAUR «Σ»)) (arg : Any.t.{g})
    (ENTRY : PartialMap.get? (LMod.fnsems ms) fname.entry = none) :
    LMod.compile ms arg =
      triggerUB (E := coreE) (A := Any.t.{g}) := by
  unfold LMod.compile
  rw [ENTRY]
  simp [unwrapU, impossibleU_bind]
  rfl

private theorem compile_some_eq_thread
    (ms : LMod.t.{g} (GRAUR «Σ»)) (it : Any.t.{g} → lmodThread.{g} «Σ»)
    (arg : Any.t.{g})
    (ENTRY : PartialMap.get? (LMod.fnsems ms) fname.entry = some it) :
    LMod.compile ms arg =
      ITree.bind
        (interpThread (LMod.prog ms) 0 [it arg] (LMod.initial_st ms))
        (fun ret : threadRet «Σ» =>
          Ret (E := coreE) (R := Any.t.{g}) ret.2) := by
    unfold LMod.compile LModTr.trans LModTr.interp_callE interpThread
    rw [ENTRY]
    simp [unwrapU, itreeS.bind_ret_l]
    rfl

private theorem gsim_triggerUB_src
    (ps pt : smj) (itr_tgt : Beh.L) :
    @gsim (Any.t.{g}) (Any.t.{g})
      (@retEq) ps pt
      (triggerUB (E := coreE) (A := Any.t.{g})) itr_tgt := by
  apply Paco.gpaco7_init
    (gf := @_gsim.{g,g+1,g+1})
    (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
    (gf_mon := gsim_mon)
    (wcom := Paco.cpn7_wcompat (@_gsim.{g,g+1,g+1}) gsim_mon)
  apply (Paco.gpaco7_step (gf_mon := gsim_mon))
  unfold triggerUB unwrapU impossibleU
  apply _gsim.gsim_takeL (ps0 := ps)
  intro x
  cases x.down.down

private theorem gsim_thread_triggerUB_src
    (ps pt : smj) (itr_tgt : Citree coreE (threadRet «Σ»)) :
    @gsim (threadRet «Σ») (threadRet «Σ»)
      (fun ret_src ret_tgt : threadRet «Σ» => ret_src.2 = ret_tgt.2)
      ps pt
      (triggerUB (E := coreE) (A := threadRet «Σ»)) itr_tgt := by
  apply Paco.gpaco7_init
    (gf := @_gsim.{g,g+1,g+1})
    (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
    (gf_mon := gsim_mon)
    (wcom := Paco.cpn7_wcompat (@_gsim.{g,g+1,g+1}) gsim_mon)
  apply (Paco.gpaco7_step (gf_mon := gsim_mon))
  unfold triggerUB unwrapU impossibleU
  apply _gsim.gsim_takeL (ps0 := ps)
  intro x
  cases x.down.down

private abbrev introModuleTakeFalse : Citree (crisE.{g} «Σ») Any.t.{g} :=
  crisTake (EventProp.{g} False)
    (fun v : EventProp.{g} False =>
      False.elim (C := Citree (crisE.{g} «Σ») Any.t.{g}) v.down.down)

private theorem gsim_compile_none_src
    (ms_src ms_tgt : LMod.t.{g} (GRAUR «Σ»)) (arg : Any.t.{g}) (ps pt : smj)
    (ENTRY : PartialMap.get? (LMod.fnsems ms_src) fname.entry = none) :
    @gsim (Any.t.{g}) (Any.t.{g})
      (@retEq) ps pt
      (LMod.compile ms_src arg) (LMod.compile ms_tgt arg) := by
  rw [compile_none_eq_triggerUB ms_src arg ENTRY]
  exact gsim_triggerUB_src ps pt (LMod.compile ms_tgt arg)

private theorem introModule_compile_none_refines
    (ms_src ms_tgt : LMod.t.{g} (GRAUR «Σ»)) (arg : Any.t.{g})
    (ENTRY : PartialMap.get? (LMod.fnsems ms_src) fname.entry = none) :
    Beh.of_itree (LMod.compile ms_tgt arg) <1=
      Beh.of_itree (LMod.compile ms_src arg) := by
  apply gsim_adequacy (ps := b2smj false) (pt := b2smj false)
  exact gsim_compile_none_src ms_src ms_tgt arg (b2smj false) (b2smj false) ENTRY

private theorem introModule_interp_stateE_triggerUB_tail {A : Type u}
    (k : A →
      Citree (lstateE.{g} (GRAUR «Σ») +' coreE.{g}) lmodThreadRet.{g})
    (st : lstateT.{g} (GRAUR «Σ»)) :
    LModTr.interp_stateE (E := coreE) lmodThreadRet.{g}
      (ITree.bind
        (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g}) (A := A)) k)
      st =
    triggerUB (E := coreE) (A := threadRet «Σ») := by
  unfold LModTr.interp_stateE
  unfold triggerUB unwrapU impossibleU
  simp only
  have Hraw :
      ITree.bind
        (ITree.bind
          (trigger (E := coreE) (F := lstateE.{g} (GRAUR «Σ») +' coreE)
            (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
          (fun h => False.elim h.down.down))
        k =
      ITree.bind
        (trigger (E := coreE) (F := lstateE.{g} (GRAUR «Σ») +' coreE)
          (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
        (fun h => False.elim h.down.down) := by
    rw [itreeS.bind_bind]
    apply congrArg (fun f =>
      ITree.bind
        (trigger (E := coreE) (F := lstateE.{g} (GRAUR «Σ») +' coreE)
          (EventProp.{g} False) (coreE.Take (EventProp.{g} False))) f)
    funext h
    cases h.down.down
  rw [Hraw]
  unfold trigger
  rw [itreeS.bind_trigger]
  rw [itreeS.interp_state_vis]
  unfold itreeS.case_sum1 LModTr.pure_state
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1
  simp only
  rw [itreeS.bind_bind]
  simp only [itreeS.bind_ret_l]
  unfold ITree.trigger
  rw [itreeS.bind_vis]
  conv_rhs => rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]
  congr
  funext h
  cases h.down.down

private theorem introModule_interp_state_tau_triggerUB_tail
    (k : (thsState.{g} «Σ» ⊕ lmodThreadRet.{g}) →
      Citree (lstateE.{g} (GRAUR «Σ») +' coreE.{g}) lmodThreadRet.{g})
    (st : lstateT.{g} (GRAUR «Σ»)) :
    LModTr.interp_stateE (E := coreE) lmodThreadRet.{g}
      (ITree.bind
        (Tau (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
          (A := thsState.{g} «Σ» ⊕ lmodThreadRet.{g}))) k)
      st =
    Tau (triggerUB (E := coreE) (A := threadRet «Σ»)) := by
  rw [itreeS.bind_tau]
  rw [show LModTr.interp_stateE (E := coreE) lmodThreadRet.{g}
      (Tau
        (ITree.bind
          (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
            (A := thsState.{g} «Σ» ⊕ lmodThreadRet.{g})) k))
      st =
        Tau (LModTr.interp_stateE (E := coreE) lmodThreadRet.{g}
          (ITree.bind
            (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
              (A := thsState.{g} «Σ» ⊕ lmodThreadRet.{g})) k)
          st) by
    unfold LModTr.interp_stateE
    rw [itreeS.interp_state_tau]]
  exact congrArg Tau
    (introModule_interp_stateE_triggerUB_tail
      (A := thsState.{g} «Σ» ⊕ lmodThreadRet.{g}) (k := k) (st := st) («Σ» := «Σ»))

private theorem introModule_interp_stateE_triggerUB_direct
    (st : lstateT.{g} (GRAUR «Σ»)) :
    LModTr.interp_stateE (E := coreE) lmodThreadRet.{g}
      (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g}) (A := lmodThreadRet.{g})) st =
    triggerUB (E := coreE) (A := threadRet «Σ») := by
  have H := introModule_interp_stateE_triggerUB_tail
    (A := thsState.{g} «Σ» ⊕ lmodThreadRet.{g}) («Σ» := «Σ»)
    (k := fun _ : thsState.{g} «Σ» ⊕ lmodThreadRet.{g} =>
      triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g}) (A := lmodThreadRet.{g})) st
  simpa [triggerUB, unwrapU, impossibleU_bind] using H

private theorem introModule_interp_stateE_impossibleU_direct
    (st : lstateT.{g} (GRAUR «Σ»)) :
    LModTr.interp_stateE (E := coreE) lmodThreadRet.{g}
      (impossibleU (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g}) (A := lmodThreadRet.{g})) st =
    triggerUB (E := coreE) (A := threadRet «Σ») := by
  simpa [triggerUB, unwrapU] using
    introModule_interp_stateE_triggerUB_direct (st := st) («Σ» := «Σ»)

private theorem introModule_interpThread_none (prog : lmodProg «Σ»)
    (tid : Nat) (tp : List (lmodThread «Σ»)) (st : lstateT.{g} (GRAUR «Σ»))
    (Hi : tp[tid]? = none) :
    interpThread prog tid tp st =
      Tau (triggerUB (E := coreE) (A := threadRet «Σ»)) := by
  unfold interpThread
  rw [unfold_iterV (handleCallE prog) (tid, tp)]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi, itreeV_itree]
  exact introModule_interp_state_tau_triggerUB_tail _ st

private theorem introModule_interpThread_ret_zero
    (prog : lmodProg «Σ»)
    (tp : List (lmodThread «Σ»)) (st : lstateT.{g} (GRAUR «Σ»))
    (rv : Any.t.{g})
    (Hi : tp[0]? = some (⇓cris (Ret (E := crisE «Σ») rv))) :
    interpThread prog 0 tp st =
      Tau (Ret (E := coreE) (R := threadRet «Σ»)
        (st, rv)) := by
  unfold crisTrans at Hi
  rw [Red.ret] at Hi
  unfold interpThread
  rw [unfold_iterV (handleCallE prog) (0, tp)]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi]
  rw [show observe (Ret (E := lmodE (GRAUR «Σ»)) (R := lmodThreadRet.{g}) rv) =
        itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp only [ite_true, itreeV_itree]
  simp [LModTr.interp_stateE, itreeS.bind_tau, itreeS.bind_ret_l,
    itreeS.interp_state_tau, itreeS.interp_state_ret]

private theorem introModule_interpThread_ret_succ
    (prog : lmodProg «Σ») (tid : Nat)
    (tp : List (lmodThread «Σ»)) (st : lstateT.{g} (GRAUR «Σ»))
    (rv : Any.t.{g})
    (Hi : tp[tid.succ]? = some (⇓cris (Ret (E := crisE «Σ») rv))) :
    interpThread prog tid.succ tp st =
      Tau (triggerUB (E := coreE) (A := threadRet «Σ»)) := by
  unfold crisTrans at Hi
  rw [Red.ret] at Hi
  unfold interpThread
  rw [unfold_iterV (handleCallE prog) (tid.succ, tp)]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi]
  rw [show observe (Ret (E := lmodE (GRAUR «Σ»)) (R := lmodThreadRet.{g}) rv) =
        itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp only [Nat.succ_ne_zero, reduceIte, itreeV_itree]
  rw [introModule_interp_state_tau_triggerUB_tail]

private theorem introModule_callThreadCont_none
    (prog : lmodProg «Σ») (tid : Nat) (tp : List (lmodThread «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} → Citree (crisE «Σ») (Any.t.{g}))
    (Hfn : prog fn = none) :
    callThreadCont prog tid tp st fn args k =
      triggerUB (E := coreE) (A := threadRet «Σ») := by
  unfold callThreadCont
  rw [Hfn]
  simp [unwrapU, impossibleU_bind]
  exact introModule_interp_stateE_impossibleU_direct st

private theorem introModule_callThreadCont_some
    (prog : lmodProg «Σ») (tid : Nat) (tp : List (lmodThread «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} → Citree (crisE «Σ») (Any.t.{g}))
    (bd : Any.t.{g} → lmodThread.{g} «Σ») (Hfn : prog fn = some bd) :
    callThreadCont prog tid tp st fn args k =
      interpThread prog tid
        (tp.set tid (ITree.bind (bd args)
          (fun x : lmodThreadRet.{g} => Tau (⇓cris (k x))))) st := by
  unfold callThreadCont interpThread
  rw [Hfn]
  simp [unwrapU, itreeS.bind_ret_l]

private theorem introModule_spawnThreadCont_none
    (prog : lmodProg «Σ») (tid : Nat) (tp : List (lmodThread «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Nat → Citree (crisE «Σ») (Any.t.{g}))
    (Hfn : prog fn = none) :
    spawnThreadCont prog tid tp st fn args k =
      triggerUB (E := coreE) (A := threadRet «Σ») := by
  unfold spawnThreadCont
  rw [Hfn]
  simp [unwrapU, impossibleU_bind]
  exact introModule_interp_stateE_impossibleU_direct st

private theorem introModule_spawnThreadCont_some
    (prog : lmodProg «Σ») (tid : Nat) (tp : List (lmodThread «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Nat → Citree (crisE «Σ») (Any.t.{g}))
    (bd : Any.t.{g} → lmodThread.{g} «Σ») (Hfn : prog fn = some bd) :
    spawnThreadCont prog tid tp st fn args k =
      interpThread prog tid ((tp.set tid (⇓cris (k tp.length))) ++ [bd args]) st := by
  unfold spawnThreadCont interpThread
  rw [Hfn]
  simp [unwrapU, itreeS.bind_ret_l]

private theorem introModule_sandbox_body_bind_id
    {R : Type rs} (top : emask.{g} «Σ»)
    (kb : emask.{g} «Σ» × fbody «Σ») (arg : Any.t.{g})
    (k : Any.t.{g} → itree (crisE «Σ») R)
    (HSUB : msk_sub kb.1 top)
    (HK : ∀ v, SB.sandbox top (k v) = k v) :
    SB.sandbox top
        (ITree.bind (SB.sandbox_body kb arg)
          (fun ret => Tau (k ret))) =
      ITree.bind (SB.sandbox_body kb arg)
        (fun ret => Tau (k ret)) := by
  unfold SB.sandbox_body
  rw [SBRed.bind]
  rw [sandbox_sandbox (t := kb.2 arg) (msk1 := kb.1) (msk2 := top) HSUB]
  congr
  funext ret
  rw [SBRed.tau]
  exact congrArg Tau (HK ret)

private theorem introModule_sandbox_body_sandbox_id
    (top : emask.{g} «Σ») (kb : emask.{g} «Σ» × fbody «Σ»)
    (arg : Any.t.{g})
    (HSUB : msk_sub kb.1 top) :
    SB.sandbox top (SB.sandbox_body kb arg) =
      SB.sandbox_body kb arg := by
  unfold SB.sandbox_body
  exact sandbox_sandbox (t := kb.2 arg) (msk1 := kb.1) (msk2 := top) HSUB

private theorem msk_filter_out_sub
    (bl : GSet String) (msk1 msk2 : emask.{g} «Σ») :
    msk_sub msk1 msk2 →
      msk_sub (msk_filter_out bl msk1) (msk_filter_out bl msk2) := by
  intro HSUB X ev Hmask
  rcases ev with ag | rest
  · exact HSUB X (sum1.inl1 ag) Hmask
  · rcases rest with call | rest
    · cases call with
      | Call fn arg =>
          unfold msk_filter_out at Hmask ⊢
          simp at Hmask ⊢
          rcases (bool_decide_eq_true _).mp Hmask with ⟨Hfn, Hmsk⟩
          exact (bool_decide_eq_true _).mpr ⟨Hfn, HSUB _ _ Hmsk⟩
      | Spawn fn arg =>
          unfold msk_filter_out at Hmask ⊢
          simp at Hmask ⊢
          rcases (bool_decide_eq_true _).mp Hmask with ⟨Hfn, Hmsk⟩
          exact (bool_decide_eq_true _).mpr ⟨Hfn, HSUB _ _ Hmsk⟩
      | Yield tid =>
          exact HSUB _ _ Hmask
      | GetTid =>
          exact HSUB _ _ Hmask
    · rcases rest with pg | core
      · exact HSUB _ _ Hmask
      · exact HSUB _ _ Hmask

private theorem msk_sub_refl (msk : emask.{g} «Σ») : msk_sub msk msk := by
  intro X e h
  exact h

private theorem msk_scp_sput_mem
    (scp : List String) (k : key) (v : Any.t.{g}) :
    cfilter_mask_check (msk_scp scp msk_true) (EventUnit.{g})
      (subevent (E := pgE) (F := crisE «Σ») (EventUnit.{g})
        (pgE.SPut k v)) = true →
    k.scope ∈ scp := by
  intro H
  simp [cfilter_mask_check, msk_scp, SB.msk_default, subevent_pg_cris_eq] at H
  exact bool_decide_eq_true_1 _ H

private theorem msk_scp_sget_mem
    (scp : List String) (k : key) :
    cfilter_mask_check (msk_scp scp msk_true) (Any.t.{g})
      (subevent (E := pgE) (F := crisE «Σ»)
        (Any.t.{g}) (pgE.SGet k)) = true →
    k.scope ∈ scp := by
  intro H
  simp [cfilter_mask_check, msk_scp, SB.msk_default, subevent_pg_cris_eq] at H
  exact bool_decide_eq_true_1 _ H

private theorem intro_module_mod_fnsem_msk_sub_msk_scp
    (m : Mod.t «Σ») (scp : List String)
    (Hscp : List.Subperm (Mod.scopes m) scp)
    (fno : fname) (msk : emask.{g} «Σ») (bd : fbody «Σ») :
    PartialMap.get? (Mod.fnsems m) fno = some (some (msk, bd)) →
    msk_sub msk (msk_scp scp msk_true) := by
  intro Hlookup
  have HlookupOmap :
      PartialMap.get? (omap_id (Mod.fnsems m)) fno = some (msk, bd) := by
    rw [lookup_omap_id, Hlookup]
    rfl
  have Hscope := Mod.well_scoped_fns m fno (msk, bd) HlookupOmap
  intro X ev Hmsk
  rcases ev with ag | rest
  · cases ag <;> simp [msk_scp, msk_true]
  · rcases rest with call | rest
    · cases call <;> simp [msk_scp, msk_true]
    · rcases rest with pg | core
      · cases pg with
      | SPut k v =>
          unfold msk_scp
          simp
          exact (bool_decide_eq_true _).mpr
            (Hscp.subset (Hscope.1 k v Hmsk))
      | SGet k =>
          unfold msk_scp
          simp
          exact (bool_decide_eq_true _).mpr
            (Hscp.subset (Hscope.2 k Hmsk))
      · cases core <;> simp [msk_scp, msk_true]

private theorem insert_union_with_l_of_not_right
    {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] {V : Type v}
    (m1 m2 : GMap K (Option V)) (k : K) (v : Option V)
    (Hnone : PartialMap.get? m2 k = none) :
    PartialMap.insert (union_with_uwnd m1 m2) k v =
      union_with_uwnd (PartialMap.insert m1 k v) m2 := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro j
  by_cases hkj : k = j
  · subst hkj
    change PartialMap.get? (PartialMap.insert (union_with_uwnd m1 m2) k v) k =
      PartialMap.get? (union_with_uwnd (PartialMap.insert m1 k v) m2) k
    rw [Iris.Std.lookup_insert, lookup_union_with_uwnd, Iris.Std.lookup_insert, Hnone]
  · change PartialMap.get? (PartialMap.insert (union_with_uwnd m1 m2) k v) j =
      PartialMap.get? (union_with_uwnd (PartialMap.insert m1 k v) m2) j
    simp [lookup_union_with_uwnd, Iris.Std.lookup_insert_ne hkj]

private theorem stateGetDefault_union_right_none
    (st stc : GMap key (Option (Any.t.{g}))) (k : key)
    (Hnone : PartialMap.get? stc k = none) :
    stateGetDefault (union_with_uwnd st stc) k = stateGetDefault st k := by
  unfold stateGetDefault
  rw [lookup_union_with_uwnd, Hnone]
  cases PartialMap.get? st k <;> rfl

private abbrev introModuleTopMask (bl : GSet String) (m : Mod.t «Σ») :
    emask.{g} «Σ» :=
  msk_filter_out bl (msk_scp (Mod.scopes m) msk_true)

private theorem introModule_stc_none_of_sput_mask
    (bl : GSet String) (m mc : Mod.t «Σ»)
    (stc : GMap key (Option (Any.t.{g})))
    (DISJ : List.Disjoint (Mod.scopes m) (Mod.scopes mc))
    (SCPc : ∀ k : key, k ∈ FinMapDom.dom stc → k.scope ∈ Mod.scopes mc)
    (k : key) (v : Any.t.{g}) :
    cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
        (subevent (E := pgE) (F := crisE «Σ»)
          (EventUnit.{g}) (pgE.SPut k v)) = true →
    PartialMap.get? stc k = none := by
  intro Hmask
  apply Iris.Std.not_elem_of_dom_1
  intro Hdom
  have Hm : k.scope ∈ Mod.scopes m := by
    have Hmask' := Hmask
    simp [introModuleTopMask, cfilter_mask_check, msk_filter_out, msk_scp,
      SB.msk_default, subevent_pg_cris_eq] at Hmask'
    exact bool_decide_eq_true_1 _ Hmask'
  exact (List.disjoint_left.mp DISJ) Hm (SCPc k Hdom)

private theorem introModule_stc_none_of_sget_mask
    (bl : GSet String) (m mc : Mod.t «Σ»)
    (stc : GMap key (Option (Any.t.{g})))
    (DISJ : List.Disjoint (Mod.scopes m) (Mod.scopes mc))
    (SCPc : ∀ k : key, k ∈ FinMapDom.dom stc → k.scope ∈ Mod.scopes mc)
    (k : key) :
    cfilter_mask_check (introModuleTopMask bl m) (Any.t.{g})
        (subevent (E := pgE) (F := crisE «Σ»)
          (Any.t.{g}) (pgE.SGet k)) = true →
    PartialMap.get? stc k = none := by
  intro Hmask
  apply Iris.Std.not_elem_of_dom_1
  intro Hdom
  have Hm : k.scope ∈ Mod.scopes m := by
    have Hmask' := Hmask
    simp [introModuleTopMask, cfilter_mask_check, msk_filter_out, msk_scp,
      SB.msk_default, subevent_pg_cris_eq] at Hmask'
    exact bool_decide_eq_true_1 _ Hmask'
  exact (List.disjoint_left.mp DISJ) Hm (SCPc k Hdom)

private theorem introModule_call_notin_of_mask
    (bl : GSet String) (m : Mod.t «Σ»)
    (fn : String) (arg : Any.t.{g}) :
    cfilter_mask_check (introModuleTopMask bl m) (Any.t.{g})
        (subevent (E := callE) (F := crisE «Σ»)
          (Any.t.{g}) (callE.Call fn arg)) = true →
    fn ∉ bl := by
  intro Hmask
  have Hmask' := Hmask
  simp [introModuleTopMask, cfilter_mask_check, msk_filter_out, msk_scp,
    msk_true, SB.msk_default, subevent_call_cris_eq] at Hmask'
  exact bool_decide_eq_true_1 _ Hmask'

private theorem introModule_spawn_notin_of_mask
    (bl : GSet String) (m : Mod.t «Σ»)
    (fn : String) (arg : Any.t.{g}) :
    cfilter_mask_check (introModuleTopMask bl m) (EventNat.{g})
        (subevent (E := callE) (F := crisE «Σ»)
          (EventNat.{g}) (callE.Spawn fn arg)) = true →
    fn ∉ bl := by
  intro Hmask
  have Hmask' := Hmask
  simp [introModuleTopMask, cfilter_mask_check, msk_filter_out, msk_scp,
    msk_true, SB.msk_default, subevent_call_cris_eq] at Hmask'
  exact bool_decide_eq_true_1 _ Hmask'

private theorem introModule_prog_filter_add_eq_of_notin
    (bl : GSet String) (m mc : Mod.t «Σ») (rs : GRAUR «Σ»)
    (Hwfadd : Mod.wf (filter bl m ★ mc))
    (EXCL2 : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems mc) : GSet fname) ⊆ bl)
    (fn : String) :
    fn ∉ bl →
    LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs) fn =
      LMod.prog (Mod.to_lmod (filter bl m) rs) fn := by
  intro Hnotin
  have Hmc_none : PartialMap.get? (Mod.fnsems mc) (fname.funid fn) = none := by
    apply Iris.Std.not_elem_of_dom_1
    intro Hdom
    exact Hnotin (EXCL2 fn (by
      rw [elem_of_get_fids_dom]
      exact Hdom))
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems, Mod.to_lmod_fnsems]
  rw [lookup_fnsems_None_r (filter bl m) mc (fname.funid fn) Hwfadd Hmc_none]

private theorem introModule_filter_prog_some_inv
    (bl : GSet String) (m : Mod.t «Σ») (rs : GRAUR «Σ»)
    (fn : String) (bd : Any.t.{g} → lmodThread.{g} «Σ») :
    LMod.prog (Mod.to_lmod (filter bl m) rs) fn = some bd →
    ∃ (msk : emask.{g} «Σ») (body : fbody «Σ»),
      PartialMap.get? (Mod.fnsems m) (fname.funid fn) = some (some (msk, body)) ∧
      bd = ModTr.trans_fnsem (SB.sandbox_body (filter_fnsem bl (msk, body))) := by
  intro Hfn
  unfold LMod.prog at Hfn
  rw [Mod.to_lmod_fnsems] at Hfn
  unfold filter Mod.fnsems at Hfn
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at Hfn
  cases hraw : (Mod.fnsems m)[fname.funid fn]? with
  | none =>
      simp [hraw] at Hfn
  | some opt =>
      cases opt with
      | none =>
          simp [hraw] at Hfn
      | some kb =>
          rcases kb with ⟨msk, body⟩
          simp [hraw, filter_fnsem] at Hfn
          cases Hfn
          refine ⟨msk, body, ?_, rfl⟩
          simpa [PartialMap.get?] using hraw

private theorem introModule_callThread_body_sandbox
    (top : emask.{g} «Σ») (kb : emask.{g} «Σ» × fbody «Σ»)
    (arg : Any.t.{g})
    (k : Any.t.{g} → Citree (crisE «Σ») (Any.t.{g}))
    (HSUB : msk_sub kb.1 top)
    (HK : ∀ v, SB.sandbox top (k v) = k v) :
    ITree.bind (ModTr.trans_fnsem (SB.sandbox_body kb) arg)
        (fun x : lmodThreadRet =>
          Tau (⇓cris (k x))) =
      ⇓cris
        (SB.sandbox top
          (ITree.bind (SB.sandbox_body kb arg)
            (fun x : Any.t.{g} => Tau (k x)))) := by
  rw [introModule_sandbox_body_bind_id top kb arg k HSUB HK]
  unfold crisTrans ModTr.trans_fnsem
  rw [Red.bind]
  simp [Red.tau]

private def introModuleSchedRel
    (bl : GSet String) (m mc : Mod.t «Σ») : GSimRel.{g,g+1,g+1} :=
  fun R_src R_tgt RR ps pt itr_src itr_tgt =>
    ∃ hRsrc : R_src = threadRet «Σ»,
    ∃ hRtgt : R_tgt = threadRet «Σ»,
    HEq RR (fun ret_src ret_tgt : threadRet «Σ» =>
      ret_src.2 = ret_tgt.2) ∧
    ∃ (rt rs : GRAUR «Σ») (cid : Nat) (ths : List (lmodThread «Σ»))
      (st stc : GMap key (Option (Any.t.{g}))),
      rt ≼ rs ∧
      HEq itr_src
        (interpThread (LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs)) cid ths
          (union_with_uwnd st stc, rs)) ∧
      HEq itr_tgt
        (interpThread (LMod.prog (Mod.to_lmod (filter bl m) rt)) cid ths (st, rt)) ∧
      FinMap.map_Forall (fun _ (v : Option (Any.t.{g})) => v.isSome = true)
        (union_with_uwnd st stc) ∧
      FinMap.map_Forall (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st ∧
      (∀ k : key, k ∈ FinMapDom.dom stc → k.scope ∈ Mod.scopes mc) ∧
      (∀ (tid : Nat) (t : lmodThread «Σ»), ths[tid]? = some t →
        ∃ ht : Citree (crisE «Σ») (Any.t.{g}),
          t = ⇓cris
            (SB.sandbox (introModuleTopMask bl m) ht))

private theorem introModule_thread_inv_set
    (top : emask.{g} «Σ») (ths : List (lmodThread «Σ»))
    (cid : Nat) (old new : lmodThread «Σ»)
    (new_ht : Citree (crisE «Σ») (Any.t.{g}))
    (LKS : ths[cid]? = some old)
    (Hnew : new =
      ⇓cris (SB.sandbox top new_ht))
    (WFTHS : ∀ (tid : Nat) (t : lmodThread «Σ»), ths[tid]? = some t →
      ∃ ht : Citree (crisE «Σ») (Any.t.{g}),
        t = ⇓cris (SB.sandbox top ht)) :
    ∀ (tid : Nat) (t : lmodThread «Σ»), (ths.set cid new)[tid]? = some t →
      ∃ ht : Citree (crisE «Σ») (Any.t.{g}),
        t = ⇓cris (SB.sandbox top ht) := by
  intro tid t IN
  by_cases htid : tid = cid
  · subst tid
    have hlt : cid < ths.length := (List.getElem?_eq_some_iff.mp LKS).1
    have hset : (ths.set cid new)[cid]? = some new := List.getElem?_set_self hlt
    rw [hset] at IN
    cases IN
    exact ⟨new_ht, Hnew⟩
  · have hne : cid ≠ tid := by
      intro h
      exact htid h.symm
    have IN0 : ths[tid]? = some t := by
      simpa [List.getElem?_set, hne] using IN
    exact WFTHS tid t IN0

private theorem introModule_thread_inv_spawn
    (top : emask.{g} «Σ») (ths : List (lmodThread «Σ»))
    (cid : Nat) (old new_cur new_child : lmodThread «Σ»)
    (cur_ht child_ht :
      Citree (crisE «Σ») (Any.t.{g}))
    (LKS : ths[cid]? = some old)
    (Hcur : new_cur =
      ⇓cris (SB.sandbox top cur_ht))
    (Hchild : new_child =
      ⇓cris (SB.sandbox top child_ht))
    (WFTHS : ∀ (tid : Nat) (t : lmodThread «Σ»), ths[tid]? = some t →
      ∃ ht : Citree (crisE «Σ») (Any.t.{g}),
        t = ⇓cris (SB.sandbox top ht)) :
    ∀ (tid : Nat) (t : lmodThread «Σ»),
      ((ths.set cid new_cur) ++ [new_child])[tid]? = some t →
      ∃ ht : Citree (crisE «Σ») (Any.t.{g}),
        t = ⇓cris (SB.sandbox top ht) := by
  intro tid t IN
  have Hset := introModule_thread_inv_set top ths cid old new_cur cur_ht LKS Hcur WFTHS
  by_cases hlt : tid < (ths.set cid new_cur).length
  · have hlt0 : tid < ths.length := by
      simpa [List.length_set] using hlt
    have INbase : (ths.set cid new_cur)[tid]? = some t := by
      simpa [List.getElem?_append, hlt0] using IN
    exact Hset tid t INbase
  · have hlt_app : tid < ((ths.set cid new_cur) ++ [new_child]).length :=
      (List.getElem?_eq_some_iff.mp IN).1
    have htid : tid = (ths.set cid new_cur).length := by
      have hle : (ths.set cid new_cur).length ≤ tid := Nat.le_of_not_gt hlt
      have hlt1 : tid < (ths.set cid new_cur).length + 1 := by
        simpa [List.length_append] using hlt_app
      omega
    subst tid
    have Hlast :
        ((ths.set cid new_cur) ++ [new_child])[(ths.set cid new_cur).length]? =
          some new_child := by
      simp
    rw [Hlast] at IN
    cases IN
    exact ⟨child_ht, Hchild⟩

private theorem intro_module_fnsems_disjoint
    (bl : GSet String) (m mc : Mod.t «Σ»)
    (EXCL : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems m) : GSet fname) ## bl)
    (EXCL2 : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems mc) : GSet fname) ⊆ bl)
    (EXCL3 : fname.entry ∉ FinMapDom.dom (Mod.fnsems mc)) :
    PartialMap.disjoint (Mod.fnsems (filter bl m)) (Mod.fnsems mc) := by
  intro fn hboth
  cases fn with
  | entry =>
      exact EXCL3 hboth.2
  | funid fn =>
      apply EXCL fn
      constructor
      · rw [elem_of_get_fids_dom]
        unfold filter Mod.fnsems at hboth
        simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hboth
        cases h : (Mod.fnsems m)[fname.funid fn]? with
        | none =>
            simp [h] at hboth
        | some opt =>
            exact Iris.Std.elem_of_dom_2 h
      · exact EXCL2 fn (by
          rw [elem_of_get_fids_dom]
          exact hboth.2)

set_option maxHeartbeats 2000000 in
private theorem intro_module_sched_gsim
    (bl : GSet String) (m mc : Mod.t «Σ») (rt rs : GRAUR «Σ»)
    (Hr : rt ≼ rs)
    (Hwfadd : Mod.wf (filter bl m ★ mc))
    (WFM : Mod.wf (filter bl m)) (WF : Mod.wf mc)
    (DISJ : List.Disjoint (Mod.scopes m) (Mod.scopes mc))
    (EXCL2 : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems mc) : GSet fname) ⊆ bl)
    (cid : Nat) (ths : List (lmodThread «Σ»))
    (st stc : GMap key (Option (Any.t.{g})))
    (HstsU : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true) (union_with_uwnd st stc))
    (Hsts : FinMap.map_Forall (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st)
    (SCPc : ∀ k : key, k ∈ FinMapDom.dom stc → k.scope ∈ Mod.scopes mc)
    (WFTHS : ∀ (tid : Nat) (t : lmodThread «Σ»), ths[tid]? = some t →
      ∃ ht : Citree (crisE «Σ») (Any.t.{g}),
        t = ⇓cris
          (SB.sandbox (introModuleTopMask bl m) ht)) :
    @gsim (threadRet «Σ») (threadRet «Σ»)
      (fun ret_src ret_tgt : threadRet «Σ» => ret_src.2 = ret_tgt.2)
      (b2smj false) (b2smj false)
      (interpThread (LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs)) cid ths
        (union_with_uwnd st stc, rs))
      (interpThread (LMod.prog (Mod.to_lmod (filter bl m) rt)) cid ths (st, rt)) := by
  apply Paco.gpaco7_init
    (gf := @_gsim.{g,g+1,g+1})
    (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
    (gf_mon := gsim_mon)
    (wcom := Paco.cpn7_wcompat (@_gsim.{g,g+1,g+1}) gsim_mon)
  apply Paco.gpaco7_cofix
    (gf := @_gsim.{g,g+1,g+1})
    (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
    (gf_mon := gsim_mon)
  case l =>
    exact introModuleSchedRel bl m mc
  case a =>
    refine ⟨rfl, rfl, HEq.rfl, rt, rs, cid, ths, st, stc, Hr, HEq.rfl, HEq.rfl,
      HstsU, Hsts, SCPc, WFTHS⟩
  case obg =>
    intro rr _ CIH
    intro R_src R_tgt RR psG ptG itr_src itr_tgt Hrel
    rcases Hrel with ⟨hRsrc, hRtgt, hRR, rt0, rs0, cid0, ths0, st0, stc0,
      Hr0, hsrc, htgt, HstsU0, Hsts0, SCPc0, WFTHS0⟩
    cases hRsrc
    cases hRtgt
    cases hRR
    cases hsrc
    cases htgt
    cases LKS : ths0[cid0]? with
    | none =>
        rw [introModule_interpThread_none
          (prog := LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0))
          (tid := cid0) (tp := ths0) (st := (union_with_uwnd st0 stc0, rs0))
          (Hi := LKS)]
        apply (Paco.gpaco7_step (gf_mon := gsim_mon))
        apply _gsim.gsim_tauL (ps0 := psG)
        unfold triggerUB unwrapU impossibleU
        apply _gsim.gsim_takeL (ps0 := psG)
        intro x
        cases x.down.down
    | some t =>
        rcases WFTHS0 cid0 t LKS with ⟨ht, Ht⟩
        subst t
        rcases case_itrH (R := Any.t.{g}) ht with
            ⟨rv, Hit⟩ | ⟨ht_tau, Hit⟩ | Hrest
        · subst ht
          cases cid0 with
          | zero =>
              have HcurRet :
                  ths0[0]? =
                    some (⇓cris (Ret (E := crisE «Σ») rv)) := by
                simpa [SBRed.ret] using LKS
              rw [introModule_interpThread_ret_zero
                (prog := LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0))
                (tp := ths0) (st := (union_with_uwnd st0 stc0, rs0))
                (rv := rv) (Hi := HcurRet)]
              rw [introModule_interpThread_ret_zero
                (prog := LMod.prog (Mod.to_lmod (filter bl m) rt0))
                (tp := ths0) (st := (st0, rt0))
                (rv := rv) (Hi := HcurRet)]
              apply (Paco.gpaco7_step (gf_mon := gsim_mon))
              apply _gsim.gsim_tauL (ps0 := psG)
              apply _gsim.gsim_tauR (pt0 := ptG)
              apply _gsim.gsim_ret
              rfl
          | succ tid =>
              have HcurRet :
                  ths0[tid.succ]? =
                    some (⇓cris (Ret (E := crisE «Σ») rv)) := by
                simpa [SBRed.ret] using LKS
              rw [introModule_interpThread_ret_succ
                (prog := LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0))
                (tid := tid) (tp := ths0) (st := (union_with_uwnd st0 stc0, rs0))
                (rv := rv) (Hi := HcurRet)]
              apply (Paco.gpaco7_step (gf_mon := gsim_mon))
              apply _gsim.gsim_tauL (ps0 := psG)
              unfold triggerUB unwrapU impossibleU
              apply _gsim.gsim_takeL (ps0 := psG)
              intro x
              cases x.down.down
        · subst ht
          have HcurTau :
              ths0[cid0]? =
                some (⇓cris
                  (Tau (SB.sandbox (introModuleTopMask bl m) ht_tau))) := by
            simpa only [SBRed.tau] using LKS
          rw [interpThread_tau (Hi := HcurTau)]
          rw [interpThread_tau (Hi := HcurTau)]
          apply Paco.gpaco7_uclo _ _ _ (by exact gsim_mon) _ _ gsim_indC_spec
          apply gsim_def.gsim_tauL (ps0 := smj_top)
          apply Paco.gpaco7_uclo _ _ _ (by exact gsim_mon) _ _ gsim_indC_spec
          apply gsim_def.gsim_tauR (pt0 := smj_top)
          apply (Paco.gpaco7_step (gf_mon := gsim_mon))
          apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
          · apply Paco.gpaco7_base
            apply CIH
            refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, cid0,
              ths0.set cid0
                (⇓cris (SB.sandbox (introModuleTopMask bl m) ht_tau)),
              st0, stc0, Hr0, HEq.rfl, HEq.rfl, HstsU0, Hsts0, SCPc0, ?_⟩
            exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
              (⇓cris
                (SB.sandbox (introModuleTopMask bl m) (Tau ht_tau)))
              (⇓cris
                (SB.sandbox (introModuleTopMask bl m) ht_tau))
              ht_tau LKS rfl WFTHS0
          · rfl
          · rfl
        · rcases Hrest with ⟨P0, itr_assume, Hit⟩ | Hrest
          · by_cases Hmask :
              cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
                (subevent (E := agE «Σ») (F := crisE «Σ»)
                  (EventUnit.{g}) (agE.Assume P0)) = true
            · have HcurAssume :
                  ths0[cid0]? =
                    some (⇓cris
                      (crisAssume P0
                        (fun _ : Unit =>
                          SB.sandbox (introModuleTopMask bl m) itr_assume))) := by
                have LKS' := LKS
                rw [Hit] at LKS'
                rw [sandbox_ag_assume_true_src
                  (introModuleTopMask bl m) P0 itr_assume Hmask] at LKS'
                simpa [crisAssume, msim_assume_src] using LKS'
              refine gsim_Assume_src (Hi := HcurAssume) ?_
              intro rs2 Hrs2
              refine gsim_Assume_tgt (Hi := HcurAssume) ?_
              refine ⟨rs2, Hrs2.1, ?_, ?_⟩
              · iintro H
                ihave H := Hrs2.2 $$ H
                imod H as ⟨HP, OWN⟩
                imodintro
                isplitl [HP]
                · iexact HP
                · iapply (Own_extends rt0 rs0 Hr0)
                  iexact OWN
              apply (Paco.gpaco7_step (gf_mon := gsim_mon))
              apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
              · apply Paco.gpaco7_base
                apply CIH
                refine ⟨rfl, rfl, HEq.rfl, rs2, rs2, cid0,
                  ths0.set cid0
                    (⇓cris
                      (SB.sandbox (introModuleTopMask bl m) itr_assume)),
                  st0, stc0, Discrete.CMRA.inc_refl rs2, HEq.rfl, HEq.rfl,
                  HstsU0, Hsts0, SCPc0, ?_⟩
                exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                  (⇓cris
                    (SB.sandbox (introModuleTopMask bl m) ht))
                  (⇓cris
                    (SB.sandbox (introModuleTopMask bl m) itr_assume))
                  itr_assume LKS rfl WFTHS0
              · rfl
              · rfl
            · have Hmask_false :
                cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
                  (subevent (E := agE «Σ») (F := crisE «Σ»)
                    (EventUnit.{g}) (agE.Assume P0)) = false := by
                cases h :
                  cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
                    (subevent (E := agE «Σ») (F := crisE «Σ»)
                      (EventUnit.{g}) (agE.Assume P0)) <;> simp_all
              have HcurTake :
                  ths0[cid0]? =
                    some (⇓cris
                      (introModuleTakeFalse («Σ» := «Σ»))) := by
                have LKS' := LKS
                rw [Hit] at LKS'
                rw [sandbox_ag_assume_false_src
                  (introModuleTopMask bl m) P0 itr_assume Hmask_false] at LKS'
                simpa [introModuleTakeFalse, crisTake, msim_take_src] using LKS'
              refine gsim_Take_src (X := EventProp.{g} False) (Hi := HcurTake) ?_
              intro x
              cases x.down.down
          · rcases Hrest with ⟨res, ktr_assume, Hit⟩ | Hrest
            · have HcurAssumeRes :
                  ths0[cid0]? =
                    some (⇓cris
                      (crisAssumeRes res
                        (fun _ : Unit =>
                          SB.sandbox (introModuleTopMask bl m)
                            (ktr_assume
                              PUnit.unit)))) := by
                have LKS' := LKS
                rw [Hit] at LKS'
                rw [sandbox_ag_assume_res_src
                  (introModuleTopMask bl m) res ktr_assume] at LKS'
                simpa [crisAssumeRes, msim_assume_res_src] using LKS'
              refine gsim_AssumeRes_src (Hi := HcurAssumeRes) ?_
              intro Hvalid
              refine gsim_AssumeRes_tgt (Hi := HcurAssumeRes) ?_
              refine ⟨Discrete.CMRA.valid_of_included (Discrete.CMRA.op_mono_right res Hr0) Hvalid, ?_⟩
              apply (Paco.gpaco7_step (gf_mon := gsim_mon))
              apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
              · apply Paco.gpaco7_base
                apply CIH
                refine ⟨rfl, rfl, HEq.rfl, res • rt0, res • rs0, cid0,
                  ths0.set cid0
                    (⇓cris
                      (SB.sandbox (introModuleTopMask bl m)
                        (ktr_assume
                          PUnit.unit))),
                  st0, stc0, Discrete.CMRA.op_mono_right res Hr0, HEq.rfl, HEq.rfl,
                  HstsU0, Hsts0, SCPc0, ?_⟩
                exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                  (⇓cris
                    (SB.sandbox (introModuleTopMask bl m) ht))
                  (⇓cris
                    (SB.sandbox (introModuleTopMask bl m)
                      (ktr_assume
                        PUnit.unit)))
                  (ktr_assume
                    PUnit.unit)
                  LKS rfl WFTHS0
              · rfl
              · rfl
            · rcases Hrest with ⟨P1, itr_guarantee, Hit⟩ | Hrest
              · have HcurGuarantee :
                    ths0[cid0]? =
                      some (⇓cris
                        (crisGuarantee P1
                          (fun _ : Unit =>
                            SB.sandbox (introModuleTopMask bl m) itr_guarantee))) := by
                  have LKS' := LKS
                  rw [Hit] at LKS'
                  rw [sandbox_ag_guarantee_src
                    (introModuleTopMask bl m) P1 itr_guarantee] at LKS'
                  simpa [crisGuarantee, msim_guarantee_src] using LKS'
                refine gsim_Guarantee_tgt (Hi := HcurGuarantee) ?_
                intro rs2 Hrs2
                refine gsim_Guarantee_src (Hi := HcurGuarantee) ?_
                refine ⟨rs2, Hrs2.1, ?_, ?_⟩
                · iintro H
                  iapply Hrs2.2
                  iapply (Own_extends rt0 rs0 Hr0)
                  iexact H
                apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                · apply Paco.gpaco7_base
                  apply CIH
                  refine ⟨rfl, rfl, HEq.rfl, rs2, rs2, cid0,
                    ths0.set cid0
                      (⇓cris
                        (SB.sandbox (introModuleTopMask bl m) itr_guarantee)),
                    st0, stc0, Discrete.CMRA.inc_refl rs2, HEq.rfl, HEq.rfl,
                    HstsU0, Hsts0, SCPc0, ?_⟩
                  exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                    (⇓cris
                      (SB.sandbox (introModuleTopMask bl m) ht))
                    (⇓cris
                      (SB.sandbox (introModuleTopMask bl m) itr_guarantee))
                    itr_guarantee LKS rfl WFTHS0
                · rfl
                · rfl
              · rcases Hrest with ⟨V, c, ktr_call, Hit⟩ | Hrest
                · cases c with
                  | Call fn0 arg0 =>
                      by_cases Hmask :
                          cfilter_mask_check (introModuleTopMask bl m) (Any.t.{g})
                            (subevent (E := callE) (F := crisE «Σ»)
                              (Any.t.{g}) (callE.Call fn0 arg0)) = true
                      · have HcurCall :
                            ths0[cid0]? =
                              some (⇓cris
                                (crisCall fn0 arg0
                                  (fun ret : Any.t.{g} =>
                                    SB.sandbox (introModuleTopMask bl m)
                                      (ktr_call
                                        ret)))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_call_call_true_src
                            (introModuleTopMask bl m) fn0 arg0 ktr_call Hmask] at LKS'
                          simpa [crisCall, crisCallCore, msim_call_src] using LKS'
                        refine gsim_Call_src (Hi := HcurCall) ?_
                        have Hnotin :
                            fn0 ∉ bl :=
                          introModule_call_notin_of_mask bl m fn0 arg0 Hmask
                        have Hprog_add :
                            LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0) fn0 =
                              LMod.prog (Mod.to_lmod (filter bl m) rt0) fn0 :=
                          introModule_prog_filter_add_eq_of_notin bl m mc rs0
                            Hwfadd EXCL2 fn0 Hnotin
                        cases Hfn : LMod.prog (Mod.to_lmod (filter bl m) rt0) fn0 with
                        | none =>
                            have Hfn_add :
                                LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0) fn0 = none := by
                              rw [Hprog_add, Hfn]
                            rw [introModule_callThreadCont_none
                              (prog := LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0))
                              (tid := cid0) (tp := ths0)
                              (st := (union_with_uwnd st0 stc0, rs0))
                              (fn := fn0) (args := arg0)
                              (k := fun ret : Any.t.{g} =>
                                SB.sandbox (introModuleTopMask bl m)
                                  (ktr_call
                                    ret))
                              (Hfn := Hfn_add)]
                            apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                            unfold triggerUB unwrapU impossibleU
                            apply _gsim.gsim_takeL (ps0 := smj_top)
                            intro x
                            cases x.down.down
                        | some bd =>
                            have Hfn_add :
                                LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0) fn0 = some bd := by
                              rw [Hprog_add, Hfn]
                            rcases introModule_filter_prog_some_inv bl m rs0 fn0 bd Hfn with
                              ⟨cmsk, cbd, Hm_fn, Hbd⟩
                            subst bd
                            have HSUB :
                                msk_sub (msk_filter_out bl cmsk) (introModuleTopMask bl m) := by
                              exact msk_filter_out_sub bl cmsk (msk_scp (Mod.scopes m) msk_true)
                                (intro_module_mod_fnsem_msk_sub_msk_scp m (Mod.scopes m)
                                  (List.Subperm.refl (Mod.scopes m))
                                  (fname.funid fn0) cmsk cbd Hm_fn)
                            have HK :
                                ∀ v : Any.t.{g},
                                  SB.sandbox (introModuleTopMask bl m)
                                    (SB.sandbox (introModuleTopMask bl m)
                                      (ktr_call
                                        v)) =
                                    SB.sandbox (introModuleTopMask bl m)
                                      (ktr_call
                                        v) := by
                              intro v
                              rw [sandbox_sandbox
                                (t := ktr_call
                                  v)
                                (msk1 := introModuleTopMask bl m)
                                (msk2 := introModuleTopMask bl m)
                                (msk_sub_refl (introModuleTopMask bl m))]
                            have HnewCall :
                                ITree.bind
                                    (ModTr.trans_fnsem
                                      (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))) arg0)
                                    (fun x : lmodThreadRet =>
                                      Tau
                                        (⇓cris
                                          (SB.sandbox (introModuleTopMask bl m)
                                            (ktr_call
                                              x)))) =
                                  ⇓cris
                                    (SB.sandbox (introModuleTopMask bl m)
                                      (ITree.bind
                                        (SB.sandbox_body
                                          (filter_fnsem bl (cmsk, cbd)) arg0)
                                        (fun x : Any.t.{g} =>
                                          Tau
                                            (SB.sandbox (introModuleTopMask bl m)
                                              (ktr_call
                                                x))))) := by
                              exact introModule_callThread_body_sandbox
                                (introModuleTopMask bl m) (filter_fnsem bl (cmsk, cbd))
                                arg0
                                (fun v : Any.t.{g} =>
                                  SB.sandbox (introModuleTopMask bl m)
                                    (ktr_call
                                      v))
                                HSUB HK
                            rw [introModule_callThreadCont_some
                              (prog := LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0))
                              (tid := cid0) (tp := ths0)
                              (st := (union_with_uwnd st0 stc0, rs0))
                              (fn := fn0) (args := arg0)
                              (k := fun ret : Any.t.{g} =>
                                SB.sandbox (introModuleTopMask bl m)
                                  (ktr_call
                                    ret))
                              (bd := ModTr.trans_fnsem
                                (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))))
                              (Hfn := Hfn_add)]
                            refine gsim_Call_tgt (Hi := HcurCall) ?_
                            rw [introModule_callThreadCont_some
                              (prog := LMod.prog (Mod.to_lmod (filter bl m) rt0))
                              (tid := cid0) (tp := ths0) (st := (st0, rt0))
                              (fn := fn0) (args := arg0)
                              (k := fun ret : Any.t.{g} =>
                                SB.sandbox (introModuleTopMask bl m)
                                  (ktr_call
                                    ret))
                              (bd := ModTr.trans_fnsem
                                (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))))
                              (Hfn := Hfn)]
                            apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                            apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                            · apply Paco.gpaco7_base
                              apply CIH
                              refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, cid0,
                                ths0.set cid0
                                  (ITree.bind
                                    (ModTr.trans_fnsem
                                      (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))) arg0)
                                    (fun x : lmodThreadRet =>
                                      Tau
                                        (⇓cris
                                          (SB.sandbox (introModuleTopMask bl m)
                                            (ktr_call
                                              x))))),
                                st0, stc0, Hr0, HEq.rfl, HEq.rfl,
                                HstsU0, Hsts0, SCPc0, ?_⟩
                              exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                                (⇓cris
                                  (SB.sandbox (introModuleTopMask bl m) ht))
                                (ITree.bind
                                  (ModTr.trans_fnsem
                                    (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))) arg0)
                                  (fun x : lmodThreadRet =>
                                    Tau
                                      (⇓cris
                                        (SB.sandbox (introModuleTopMask bl m)
                                          (ktr_call
                                            x)))))
                                (ITree.bind
                                  (SB.sandbox_body
                                    (filter_fnsem bl (cmsk, cbd)) arg0)
                                  (fun x : Any.t.{g} =>
                                    Tau
                                      (SB.sandbox (introModuleTopMask bl m)
                                        (ktr_call
                                          x))))
                                LKS HnewCall WFTHS0
                            · rfl
                            · rfl
                      · have Hmask_false :
                            cfilter_mask_check (introModuleTopMask bl m) (Any.t.{g})
                              (subevent (E := callE) (F := crisE «Σ»)
                                (Any.t.{g}) (callE.Call fn0 arg0)) = false := by
                          cases h :
                            cfilter_mask_check (introModuleTopMask bl m) (Any.t.{g})
                              (subevent (E := callE) (F := crisE «Σ»)
                                (Any.t.{g}) (callE.Call fn0 arg0)) <;> simp_all
                        have HcurTake :
                            ths0[cid0]? =
                              some (⇓cris
                                (introModuleTakeFalse («Σ» := «Σ»))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_call_call_false_src
                            (introModuleTopMask bl m) fn0 arg0 ktr_call Hmask_false] at LKS'
                          simpa [introModuleTakeFalse, crisTake, msim_take_src] using LKS'
                        refine gsim_Take_src (X := EventProp.{g} False) (Hi := HcurTake) ?_
                        intro x
                        cases x.down.down
                  | Spawn fn0 arg0 =>
                      by_cases Hmask :
                          cfilter_mask_check (introModuleTopMask bl m) (EventNat.{g})
                            (subevent (E := callE) (F := crisE «Σ»)
                              (EventNat.{g}) (callE.Spawn fn0 arg0)) = true
                      · have HcurSpawn :
                            ths0[cid0]? =
                              some (⇓cris
                                (crisSpawn fn0 arg0
                                  (fun tid : Nat =>
                                    SB.sandbox (introModuleTopMask bl m)
                                      (ktr_call
                                        (ULift.up tid : EventNat.{g}))))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_call_spawn_true_src
                            (introModuleTopMask bl m) fn0 arg0 ktr_call Hmask] at LKS'
                          simpa [crisSpawn, crisCallCore, msim_spawn_src] using LKS'
                        refine gsim_Spawn_src (Hi := HcurSpawn) ?_
                        have Hnotin :
                            fn0 ∉ bl :=
                          introModule_spawn_notin_of_mask bl m fn0 arg0 Hmask
                        have Hprog_add :
                            LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0) fn0 =
                              LMod.prog (Mod.to_lmod (filter bl m) rt0) fn0 :=
                          introModule_prog_filter_add_eq_of_notin bl m mc rs0
                            Hwfadd EXCL2 fn0 Hnotin
                        cases Hfn : LMod.prog (Mod.to_lmod (filter bl m) rt0) fn0 with
                        | none =>
                            have Hfn_add :
                                LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0) fn0 = none := by
                              rw [Hprog_add, Hfn]
                            rw [introModule_spawnThreadCont_none
                              (prog := LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0))
                              (tid := cid0) (tp := ths0)
                              (st := (union_with_uwnd st0 stc0, rs0))
                              (fn := fn0) (args := arg0)
                              (k := fun tid : Nat =>
                                SB.sandbox (introModuleTopMask bl m)
                                  (ktr_call
                                    (ULift.up tid : EventNat.{g})))
                              (Hfn := Hfn_add)]
                            apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                            unfold triggerUB unwrapU impossibleU
                            apply _gsim.gsim_takeL (ps0 := smj_top)
                            intro x
                            cases x.down.down
                        | some bd =>
                            have Hfn_add :
                                LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0) fn0 = some bd := by
                              rw [Hprog_add, Hfn]
                            rcases introModule_filter_prog_some_inv bl m rs0 fn0 bd Hfn with
                              ⟨cmsk, cbd, Hm_fn, Hbd⟩
                            subst bd
                            have HSUB :
                                msk_sub (msk_filter_out bl cmsk) (introModuleTopMask bl m) := by
                              exact msk_filter_out_sub bl cmsk (msk_scp (Mod.scopes m) msk_true)
                                (intro_module_mod_fnsem_msk_sub_msk_scp m (Mod.scopes m)
                                  (List.Subperm.refl (Mod.scopes m))
                                  (fname.funid fn0) cmsk cbd Hm_fn)
                            have Hchild :
                                ModTr.trans_fnsem
                                    (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))) arg0 =
                                  ⇓cris
                                    (SB.sandbox (introModuleTopMask bl m)
                                      (SB.sandbox_body
                                        (filter_fnsem bl (cmsk, cbd)) arg0)) := by
                              rw [introModule_sandbox_body_sandbox_id
                                (introModuleTopMask bl m) (filter_fnsem bl (cmsk, cbd))
                                arg0 HSUB]
                              rfl
                            rw [introModule_spawnThreadCont_some
                              (prog := LMod.prog (Mod.to_lmod (filter bl m ★ mc) rs0))
                              (tid := cid0) (tp := ths0)
                              (st := (union_with_uwnd st0 stc0, rs0))
                              (fn := fn0) (args := arg0)
                              (k := fun tid : Nat =>
                                SB.sandbox (introModuleTopMask bl m)
                                  (ktr_call
                                    (ULift.up tid : EventNat.{g})))
                              (bd := ModTr.trans_fnsem
                                (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))))
                              (Hfn := Hfn_add)]
                            refine gsim_Spawn_tgt (Hi := HcurSpawn) ?_
                            rw [introModule_spawnThreadCont_some
                              (prog := LMod.prog (Mod.to_lmod (filter bl m) rt0))
                              (tid := cid0) (tp := ths0) (st := (st0, rt0))
                              (fn := fn0) (args := arg0)
                              (k := fun tid : Nat =>
                                SB.sandbox (introModuleTopMask bl m)
                                  (ktr_call
                                    (ULift.up tid : EventNat.{g})))
                              (bd := ModTr.trans_fnsem
                                (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))))
                              (Hfn := Hfn)]
                            apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                            apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                            · apply Paco.gpaco7_base
                              apply CIH
                              refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, cid0,
                                (ths0.set cid0
                                  (⇓cris
                                    (SB.sandbox (introModuleTopMask bl m)
                                      (ktr_call
                                        (ULift.up ths0.length : EventNat.{g}))))) ++
                                  [ModTr.trans_fnsem
                                    (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))) arg0],
                                st0, stc0, Hr0, HEq.rfl, HEq.rfl,
                                HstsU0, Hsts0, SCPc0, ?_⟩
                              exact introModule_thread_inv_spawn (introModuleTopMask bl m) ths0 cid0
                                (⇓cris
                                  (SB.sandbox (introModuleTopMask bl m) ht))
                                (⇓cris
                                  (SB.sandbox (introModuleTopMask bl m)
                                    (ktr_call
                                      (ULift.up ths0.length : EventNat.{g}))))
                                (ModTr.trans_fnsem
                                  (SB.sandbox_body (filter_fnsem bl (cmsk, cbd))) arg0)
                                (ktr_call
                                  (ULift.up ths0.length : EventNat.{g}))
                                (SB.sandbox_body (filter_fnsem bl (cmsk, cbd)) arg0)
                                LKS rfl Hchild WFTHS0
                            · rfl
                            · rfl
                      · have Hmask_false :
                            cfilter_mask_check (introModuleTopMask bl m) (EventNat.{g})
                              (subevent (E := callE) (F := crisE «Σ»)
                                (EventNat.{g}) (callE.Spawn fn0 arg0)) = false := by
                          cases h :
                            cfilter_mask_check (introModuleTopMask bl m) (EventNat.{g})
                              (subevent (E := callE) (F := crisE «Σ»)
                                (EventNat.{g}) (callE.Spawn fn0 arg0)) <;> simp_all
                        have HcurTake :
                            ths0[cid0]? =
                              some (⇓cris
                                (introModuleTakeFalse («Σ» := «Σ»))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_call_spawn_false_src
                            (introModuleTopMask bl m) fn0 arg0 ktr_call Hmask_false] at LKS'
                          simpa [introModuleTakeFalse, crisTake, msim_take_src] using LKS'
                        refine gsim_Take_src (X := EventProp.{g} False) (Hi := HcurTake) ?_
                        intro x
                        cases x.down.down
                  | Yield tid0 =>
                      by_cases Hmask :
                          cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
                            (subevent (E := callE) (F := crisE «Σ»)
                              (EventUnit.{g}) (callE.Yield tid0)) = true
                      · have HcurYield :
                            ths0[cid0]? =
                              some (⇓cris
                                (crisYield tid0
                                  (fun _ : Unit =>
                                    SB.sandbox (introModuleTopMask bl m)
                                      (ktr_call
                                        PUnit.unit)))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_call_yield_true_src
                            (introModuleTopMask bl m) tid0 ktr_call Hmask] at LKS'
                          simpa [crisYield, crisCallCore, msim_yield_src] using LKS'
                        refine gsim_Yield_src (tid_s2 := tid0) (Hi := HcurYield) ?_
                        refine gsim_Yield_tgt (tid_t2 := tid0) (Hi := HcurYield) ?_
                        apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                        apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                        · apply Paco.gpaco7_base
                          apply CIH
                          refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, tid0,
                            ths0.set cid0
                              (⇓cris
                                (SB.sandbox (introModuleTopMask bl m)
                                  (ktr_call
                                    PUnit.unit))),
                            st0, stc0, Hr0, HEq.rfl, HEq.rfl, HstsU0, Hsts0, SCPc0, ?_⟩
                          exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m) ht))
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m)
                                (ktr_call
                                  PUnit.unit)))
                            (ktr_call
                              PUnit.unit)
                            LKS rfl WFTHS0
                        · rfl
                        · rfl
                      · have Hmask_false :
                            cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
                              (subevent (E := callE) (F := crisE «Σ»)
                                (EventUnit.{g}) (callE.Yield tid0)) = false := by
                          cases h :
                            cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
                              (subevent (E := callE) (F := crisE «Σ»)
                                (EventUnit.{g}) (callE.Yield tid0)) <;> simp_all
                        have HcurTake :
                            ths0[cid0]? =
                              some (⇓cris
                                (introModuleTakeFalse («Σ» := «Σ»))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_call_yield_false_src
                            (introModuleTopMask bl m) tid0 ktr_call Hmask_false] at LKS'
                          simpa [introModuleTakeFalse, crisTake, msim_take_src] using LKS'
                        refine gsim_Take_src (X := EventProp.{g} False) (Hi := HcurTake) ?_
                        intro x
                        cases x.down.down
                  | GetTid =>
                      by_cases Hmask :
                          cfilter_mask_check (introModuleTopMask bl m) (EventNat.{g})
                            (subevent (E := callE) (F := crisE «Σ»)
                              (EventNat.{g}) callE.GetTid) = true
                      · have HcurGetTid :
                            ths0[cid0]? =
                              some (⇓cris
                                (crisGetTid
                                  (fun tid : Nat =>
                                    SB.sandbox (introModuleTopMask bl m)
                                      (ktr_call
                                        (ULift.up tid : EventNat.{g}))))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_call_gettid_true_src
                            (introModuleTopMask bl m) ktr_call Hmask] at LKS'
                          simpa [crisGetTid, crisCallCore, msim_gettid_src] using LKS'
                        refine gsim_GetTid_src (Hi := HcurGetTid) ?_
                        refine gsim_GetTid_tgt (Hi := HcurGetTid) ?_
                        apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                        apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                        · apply Paco.gpaco7_base
                          apply CIH
                          refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, cid0,
                            ths0.set cid0
                              (⇓cris
                                (SB.sandbox (introModuleTopMask bl m)
                                  (ktr_call
                                    (ULift.up cid0 : EventNat.{g})))),
                            st0, stc0, Hr0, HEq.rfl, HEq.rfl, HstsU0, Hsts0, SCPc0, ?_⟩
                          exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m) ht))
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m)
                                (ktr_call
                                  (ULift.up cid0 : EventNat.{g}))))
                            (ktr_call
                              (ULift.up cid0 : EventNat.{g}))
                            LKS rfl WFTHS0
                        · rfl
                        · rfl
                      · have Hmask_false :
                            cfilter_mask_check (introModuleTopMask bl m) (EventNat.{g})
                              (subevent (E := callE) (F := crisE «Σ»)
                                (EventNat.{g}) callE.GetTid) = false := by
                          cases h :
                            cfilter_mask_check (introModuleTopMask bl m) (EventNat.{g})
                              (subevent (E := callE) (F := crisE «Σ»)
                                (EventNat.{g}) callE.GetTid) <;> simp_all
                        have HcurTake :
                            ths0[cid0]? =
                              some (⇓cris
                                (introModuleTakeFalse («Σ» := «Σ»))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_call_gettid_false_src
                            (introModuleTopMask bl m) ktr_call Hmask_false] at LKS'
                          simpa [introModuleTakeFalse, crisTake, msim_take_src] using LKS'
                        refine gsim_Take_src (X := EventProp.{g} False) (Hi := HcurTake) ?_
                        intro x
                        cases x.down.down
                · rcases Hrest with ⟨V, s, ktr, Hit⟩ | Hrest
                  · cases s with
                    | SPut k v =>
                        by_cases Hmask :
                            cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
                              (subevent (E := pgE) (F := crisE «Σ»)
                                (EventUnit.{g}) (pgE.SPut k v)) = true
                        · have Hstc_none :
                              PartialMap.get? stc0 k = none :=
                            introModule_stc_none_of_sput_mask bl m mc stc0 DISJ SCPc0 k v Hmask
                          have HcurSPut :
                              ths0[cid0]? =
                                some (⇓cris
                                  (crisSPut k v
                                    (fun _ : Unit =>
                                      SB.sandbox (introModuleTopMask bl m)
                                        (ktr
                                          PUnit.unit)))) := by
                            have LKS' := LKS
                            rw [Hit] at LKS'
                            rw [sandbox_pg_sput_true_src
                              (introModuleTopMask bl m) k v ktr Hmask] at LKS'
                            simpa [crisSPut, msim_sput_src] using LKS'
                          refine gsim_SPut_src (Hin := HcurSPut) HstsU0 ?_
                          rw [insert_union_with_l_of_not_right st0 stc0 k (some v) Hstc_none]
                          refine gsim_SPut_tgt (Hin := HcurSPut) Hsts0 ?_
                          apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                          apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                          · apply Paco.gpaco7_base
                            apply CIH
                            refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, cid0,
                              ths0.set cid0
                                (⇓cris
                                  (SB.sandbox (introModuleTopMask bl m)
                                    (ktr
                                      PUnit.unit))),
                              PartialMap.insert st0 k (some v), stc0,
                              Hr0, HEq.rfl, HEq.rfl, ?_, ?_, SCPc0, ?_⟩
                            · rw [← insert_union_with_l_of_not_right st0 stc0 k (some v) Hstc_none]
                              exact map_Forall_insert_union_with st0 stc0 k v HstsU0
                            · intro i x hx
                              rw [Iris.Std.lookup_insert_Some] at hx
                              rcases hx with ⟨rfl, rfl⟩ | ⟨_, hget⟩
                              · rfl
                              · exact Hsts0 i x hget
                            · exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                                (⇓cris
                                  (SB.sandbox (introModuleTopMask bl m) ht))
                                (⇓cris
                                  (SB.sandbox (introModuleTopMask bl m)
                                    (ktr
                                      PUnit.unit)))
                                (ktr
                                  PUnit.unit)
                                LKS rfl WFTHS0
                          · rfl
                          · rfl
                        · have Hmask_false :
                              cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
                                (subevent (E := pgE) (F := crisE «Σ»)
                                  (EventUnit.{g}) (pgE.SPut k v)) = false := by
                            cases h :
                              cfilter_mask_check (introModuleTopMask bl m) (EventUnit.{g})
                                (subevent (E := pgE) (F := crisE «Σ»)
                                  (EventUnit.{g}) (pgE.SPut k v)) <;> simp_all
                          have HcurTake :
                              ths0[cid0]? =
                                some (⇓cris
                                  (introModuleTakeFalse («Σ» := «Σ»))) := by
                            have LKS' := LKS
                            rw [Hit] at LKS'
                            rw [sandbox_pg_sput_false_src
                              (introModuleTopMask bl m) k v ktr Hmask_false] at LKS'
                            simpa [introModuleTakeFalse, crisTake, msim_take_src] using LKS'
                          refine gsim_Take_src (X := EventProp.{g} False) (Hi := HcurTake) ?_
                          intro x
                          cases x.down.down
                    | SGet k =>
                        by_cases Hmask :
                            cfilter_mask_check (introModuleTopMask bl m) (Any.t.{g})
                              (subevent (E := pgE) (F := crisE «Σ»)
                                (Any.t.{g}) (pgE.SGet k)) = true
                        · have Hstc_none :
                              PartialMap.get? stc0 k = none :=
                            introModule_stc_none_of_sget_mask bl m mc stc0 DISJ SCPc0 k Hmask
                          have HcurSGet :
                              ths0[cid0]? =
                                some (⇓cris
                                  (crisSGet k
                                    (fun v : Any.t.{g} =>
                                      SB.sandbox (introModuleTopMask bl m)
                                        (ktr
                                          v)))) := by
                            have LKS' := LKS
                            rw [Hit] at LKS'
                            rw [sandbox_pg_sget_true_src
                              (introModuleTopMask bl m) k ktr Hmask] at LKS'
                            simpa [crisSGet, msim_sget_src] using LKS'
                          refine gsim_SGet_src (Hin := HcurSGet) HstsU0 ?_
                          rw [stateGetDefault_union_right_none st0 stc0 k Hstc_none]
                          refine gsim_SGet_tgt (Hin := HcurSGet) Hsts0 ?_
                          apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                          apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                          · apply Paco.gpaco7_base
                            apply CIH
                            refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, cid0,
                              ths0.set cid0
                                (⇓cris
                                  (SB.sandbox (introModuleTopMask bl m)
                                    (ktr
                                      (stateGetDefault st0 k)))),
                              st0, stc0, Hr0, HEq.rfl, HEq.rfl,
                              HstsU0, Hsts0, SCPc0, ?_⟩
                            exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                              (⇓cris
                                (SB.sandbox (introModuleTopMask bl m) ht))
                              (⇓cris
                                (SB.sandbox (introModuleTopMask bl m)
                                  (ktr
                                    (stateGetDefault st0 k))))
                              (ktr (stateGetDefault st0 k))
                              LKS rfl WFTHS0
                          · rfl
                          · rfl
                        · have Hmask_false :
                              cfilter_mask_check (introModuleTopMask bl m) (Any.t.{g})
                                (subevent (E := pgE) (F := crisE «Σ»)
                                  (Any.t.{g}) (pgE.SGet k)) = false := by
                            cases h :
                              cfilter_mask_check (introModuleTopMask bl m) (Any.t.{g})
                                (subevent (E := pgE) (F := crisE «Σ»)
                                  (Any.t.{g}) (pgE.SGet k)) <;> simp_all
                          have HcurTake :
                              ths0[cid0]? =
                                some (⇓cris
                                  (introModuleTakeFalse («Σ» := «Σ»))) := by
                            have LKS' := LKS
                            rw [Hit] at LKS'
                            rw [sandbox_pg_sget_false_src
                              (introModuleTopMask bl m) k ktr Hmask_false] at LKS'
                            simpa [introModuleTakeFalse, crisTake, msim_take_src] using LKS'
                          refine gsim_Take_src (X := EventProp.{g} False) (Hi := HcurTake) ?_
                          intro x
                          cases x.down.down
                  · rcases Hrest with ⟨V, ev, ktr, Hit⟩
                    cases ev with
                    | Choose =>
                        have HcurChoose :
                            ths0[cid0]? =
                              some (⇓cris
                                (crisChoose (V)
                                  (fun x : V =>
                                    SB.sandbox (introModuleTopMask bl m)
                                      (ktr x)))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_core_choose_src
                            (introModuleTopMask bl m) V ktr] at LKS'
                          simpa [crisChoose, msim_choose_src] using LKS'
                        refine gsim_Choose_tgt (X := V) (Hi := HcurChoose) ?_
                        intro x
                        refine gsim_Choose_src (X := V) (Hi := HcurChoose) ?_
                        refine ⟨x, ?_⟩
                        apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                        apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                        · apply Paco.gpaco7_base
                          apply CIH
                          refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, cid0,
                            ths0.set cid0
                              (⇓cris
                                (SB.sandbox (introModuleTopMask bl m)
                                  (ktr x))),
                            st0, stc0, Hr0, HEq.rfl, HEq.rfl,
                            HstsU0, Hsts0, SCPc0, ?_⟩
                          exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m) ht))
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m)
                                (ktr x)))
                            (ktr x)
                            LKS rfl WFTHS0
                        · rfl
                        · rfl
                    | Take =>
                        have Hpass :
                            cfilter_mask_check (introModuleTopMask bl m) V
                              (subevent (E := coreE) (F := crisE «Σ»)
                                V (coreE.Take V)) = true := by
                          rfl
                        have HcurTake :
                            ths0[cid0]? =
                              some (⇓cris
                                (crisTake (V)
                                  (fun x : V =>
                                    SB.sandbox (introModuleTopMask bl m)
                                      (ktr x)))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_core_take_true_src
                            (introModuleTopMask bl m) V ktr Hpass] at LKS'
                          simpa [introModuleTakeFalse, crisTake, msim_take_src] using LKS'
                        refine gsim_Take_src (X := V) (Hi := HcurTake) ?_
                        intro x
                        refine gsim_Take_tgt (X := V) (Hi := HcurTake) ?_
                        refine ⟨x, ?_⟩
                        apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                        apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                        · apply Paco.gpaco7_base
                          apply CIH
                          refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, cid0,
                            ths0.set cid0
                              (⇓cris
                                (SB.sandbox (introModuleTopMask bl m)
                                  (ktr x))),
                            st0, stc0, Hr0, HEq.rfl, HEq.rfl,
                            HstsU0, Hsts0, SCPc0, ?_⟩
                          exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m) ht))
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m)
                                (ktr x)))
                            (ktr x)
                            LKS rfl WFTHS0
                        · rfl
                        · rfl
                    | @IO O _ fn arg =>
                        have Hmask :
                            cfilter_mask_check (introModuleTopMask bl m) V
                              (subevent (E := coreE) (F := crisE «Σ»)
                                V
                                (coreE.IO (O := O) (I := V) fn arg)) = true := by
                          rfl
                        have HcurIO :
                            ths0[cid0]? =
                              some (⇓cris
                                (crisIO fn arg
                                  (fun ret : V =>
                                    SB.sandbox (introModuleTopMask bl m)
                                      (ktr
                                        ret)))) := by
                          have LKS' := LKS
                          rw [Hit] at LKS'
                          rw [sandbox_core_io_true_src
                            (introModuleTopMask bl m) fn arg ktr Hmask] at LKS'
                          simpa [crisIO, msim_io_src] using LKS'
                        refine gsim_IO (His := HcurIO) (Hit := HcurIO) ?_
                        intro ret
                        apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                        apply _gsim.gsim_progress (ps0 := b2smj true) (pt0 := b2smj true)
                        · apply Paco.gpaco7_base
                          apply CIH
                          refine ⟨rfl, rfl, HEq.rfl, rt0, rs0, cid0,
                            ths0.set cid0
                              (⇓cris
                                (SB.sandbox (introModuleTopMask bl m)
                                  (ktr
                                    ret))),
                            st0, stc0, Hr0, HEq.rfl, HEq.rfl,
                            HstsU0, Hsts0, SCPc0, ?_⟩
                          exact introModule_thread_inv_set (introModuleTopMask bl m) ths0 cid0
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m) ht))
                            (⇓cris
                              (SB.sandbox (introModuleTopMask bl m)
                                (ktr
                                  ret)))
                            (ktr
                              ret)
                            LKS rfl WFTHS0
                        · rfl
                        · rfl

set_option maxHeartbeats 2000000 in
private theorem introModule_entry_add_none_of_m_none
    (bl : GSet String) (m mc : Mod.t «Σ») (rs : GRAUR «Σ»)
    (Hmc_entry : PartialMap.get? (Mod.fnsems mc) fname.entry = none)
    (Hm_entry : PartialMap.get? (Mod.fnsems m) fname.entry = none) :
    PartialMap.get? (LMod.fnsems (Mod.to_lmod (filter bl m ★ mc) rs))
      fname.entry = none := by
  have Hm_raw : (Mod.fnsems m)[fname.entry]? = none := by
    simpa [PartialMap.get?] using Hm_entry
  rw [Mod.to_lmod_fnsems, Mod.fnsems_add, lookup_union_with_uwnd, Hmc_entry]
  unfold filter Mod.fnsems
  simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hm_raw]

set_option maxHeartbeats 2000000 in
private theorem introModule_entry_add_none_of_m_some_none
    (bl : GSet String) (m mc : Mod.t «Σ») (rs : GRAUR «Σ»)
    (Hmc_entry : PartialMap.get? (Mod.fnsems mc) fname.entry = none)
    (Hm_entry : PartialMap.get? (Mod.fnsems m) fname.entry = some none) :
    PartialMap.get? (LMod.fnsems (Mod.to_lmod (filter bl m ★ mc) rs))
      fname.entry = none := by
  have Hm_raw : (Mod.fnsems m)[fname.entry]? = some none := by
    simpa [PartialMap.get?] using Hm_entry
  rw [Mod.to_lmod_fnsems, Mod.fnsems_add, lookup_union_with_uwnd, Hmc_entry]
  unfold filter Mod.fnsems
  simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hm_raw]

set_option maxHeartbeats 2000000 in
private theorem introModule_entry_add_some
    (bl : GSet String) (m mc : Mod.t «Σ») (rs : GRAUR «Σ»)
    (msk : emask.{g} «Σ») (bd : fbody «Σ»)
    (Hmc_entry : PartialMap.get? (Mod.fnsems mc) fname.entry = none)
    (Hm_entry : PartialMap.get? (Mod.fnsems m) fname.entry = some (some (msk, bd))) :
    PartialMap.get? (LMod.fnsems (Mod.to_lmod (filter bl m ★ mc) rs))
      fname.entry =
        some (ModTr.trans_fnsem
          (SB.sandbox_body (filter_fnsem bl (msk, bd)))) := by
  have Hm_raw : (Mod.fnsems m)[fname.entry]? = some (some (msk, bd)) := by
    simpa [PartialMap.get?] using Hm_entry
  rw [Mod.to_lmod_fnsems, Mod.fnsems_add, lookup_union_with_uwnd, Hmc_entry]
  unfold filter Mod.fnsems
  simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hm_raw]

set_option maxHeartbeats 2000000 in
private theorem introModule_entry_filter_some
    (bl : GSet String) (m : Mod.t «Σ») (rs : GRAUR «Σ»)
    (msk : emask.{g} «Σ») (bd : fbody «Σ»)
    (Hm_entry : PartialMap.get? (Mod.fnsems m) fname.entry = some (some (msk, bd))) :
    PartialMap.get? (LMod.fnsems (Mod.to_lmod (filter bl m) rs))
      fname.entry =
        some (ModTr.trans_fnsem
          (SB.sandbox_body (filter_fnsem bl (msk, bd)))) := by
  change (Mod.fnsems m)[fname.entry]? = some (some (msk, bd)) at Hm_entry
  rw [Mod.to_lmod_fnsems]
  unfold filter Mod.fnsems
  simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hm_entry]

set_option maxHeartbeats 1200000 in
@[rocq_alias CFilter.intro_module]
theorem intro_module {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    (bl : GSet String) (m mc : Mod.t.{g} «Σ»)
    (WF : Mod.wf mc)
    (DISJ : List.Disjoint (Mod.scopes m) (Mod.scopes mc))
    (EXCL : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems m) : GSet fname) ## bl)
    (EXCL2 : get_fids (Iris.Std.FiniteMap.dom_set (Mod.fnsems mc) : GSet fname) ⊆ bl)
    (EXCL3 : fname.entry ∉ FinMapDom.dom (Mod.fnsems mc)) :
    ⊢@{iProp «Σ»} refines (Γ := Γ) (α := α) (β := β)
      (filter bl m) (filter bl m ★ mc) := by
  iapply (gsim_closed_adequacy (Γ := Γ) (α := α) (β := β)
    (filter bl m) (filter bl m ★ mc))
  apply (gsim_mod_intro (Γ := Γ) (α := α) (β := β)
    (filter bl m ★ mc) (filter bl m) emp)
  intro WFM
  have Hwfadd : Mod.wf (filter bl m ★ mc) := by
    apply Mod.add_wf
    · exact WFM
    · exact WF
    · exact intro_module_fnsems_disjoint bl m mc EXCL EXCL2 EXCL3
    · exact List.nodup_append.mpr ⟨WFM.wf_scopes, WF.wf_scopes, by
        intro a ha b hb hab
        subst b
        exact DISJ ha hb⟩
  refine ⟨Hwfadd, ?_⟩
  intro rt rs VALID_rs SPLIT
  have Hr_own : (Own rs : iProp «Σ») ⊢ Own rt := by
    iintro H
    ihave ⟨Hrt, _HEmp, _Hwinv⟩ := SPLIT $$ H
    iexact Hrt
  have Hr : rt ≼ rs := by
    have Hown := Own_general_soundness VALID_rs Hr_own
    rw [Own_eq] at Hown
    unfold Own_def at Hown
    rw [UPred.ownM_apply] at Hown
    exact Hown VALID_rs
  let entryArg : Any.t.{g} :=
    Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())
  have Hmc_entry : PartialMap.get? (Mod.fnsems mc) fname.entry = none := by
    exact Option.not_isSome_iff_eq_none.mp EXCL3
  cases hm_entry : PartialMap.get? (Mod.fnsems m) fname.entry with
  | none =>
      change (Mod.fnsems m)[fname.entry]? = none at hm_entry
      have Hsrc_entry :
          PartialMap.get? (LMod.fnsems (Mod.to_lmod (filter bl m ★ mc) rs))
            fname.entry = none := by
        exact introModule_entry_add_none_of_m_none bl m mc rs Hmc_entry hm_entry
      exact gsim_compile_none_src
        (Mod.to_lmod (filter bl m ★ mc) rs) (Mod.to_lmod (filter bl m) rt)
        entryArg smj_bot smj_bot Hsrc_entry
  | some opt =>
      cases opt with
      | none =>
          change (Mod.fnsems m)[fname.entry]? = some none at hm_entry
          have Hsrc_entry :
              PartialMap.get? (LMod.fnsems (Mod.to_lmod (filter bl m ★ mc) rs))
                fname.entry = none := by
            exact introModule_entry_add_none_of_m_some_none bl m mc rs Hmc_entry hm_entry
          exact gsim_compile_none_src
            (Mod.to_lmod (filter bl m ★ mc) rs) (Mod.to_lmod (filter bl m) rt)
            entryArg smj_bot smj_bot Hsrc_entry
      | some kb =>
          rcases kb with ⟨msk, bd⟩
          change (Mod.fnsems m)[fname.entry]? = some (some (msk, bd)) at hm_entry
          let fentry : Any.t.{g} → lmodThread.{g} «Σ» :=
            ModTr.trans_fnsem (SB.sandbox_body (filter_fnsem bl (msk, bd)))
          have Hsrc_entry :
              PartialMap.get? (LMod.fnsems (Mod.to_lmod (filter bl m ★ mc) rs))
                fname.entry = some fentry := by
            exact introModule_entry_add_some bl m mc rs msk bd Hmc_entry hm_entry
          have Htgt_entry :
              PartialMap.get? (LMod.fnsems (Mod.to_lmod (filter bl m) rt))
                fname.entry = some fentry := by
            exact introModule_entry_filter_some bl m rt msk bd hm_entry
          rw [compile_some_eq_thread
            (Mod.to_lmod (filter bl m ★ mc) rs) fentry entryArg Hsrc_entry]
          rw [compile_some_eq_thread
            (Mod.to_lmod (filter bl m) rt) fentry entryArg Htgt_entry]
          apply Paco.gpaco7_init
            (gf := @_gsim.{g,g+1,g+1})
            (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
            (gf_mon := gsim_mon)
            (wcom := Paco.cpn7_wcompat (@_gsim.{g,g+1,g+1}) gsim_mon)
          apply Paco.gpaco7_uclo
            (gf := @_gsim.{g,g+1,g+1})
            (uclo := @bindC.{g,g+1,g+1})
            (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
            (gf_mon := gsim_mon)
            (leclo := bindC_spec)
          unfold bindC
          apply bindR.bindR_intro
            (RR := fun ret_src ret_tgt => ret_src.2 = ret_tgt.2)
          · have HSUB_entry :
                msk_sub (msk_filter_out bl msk) (introModuleTopMask bl m) := by
              exact msk_filter_out_sub bl msk (msk_scp (Mod.scopes m) msk_true)
                (intro_module_mod_fnsem_msk_sub_msk_scp m (Mod.scopes m)
                  (List.Subperm.refl (Mod.scopes m)) fname.entry msk bd hm_entry)
            have HstsU : FinMap.map_Forall
                (fun _ (v : Option (Any.t.{g})) => v.isSome = true)
                (union_with_uwnd (Mod.initial_st m) (Mod.initial_st mc)) := by
              simpa [filter, Mod.add, Mod.initial_st] using
                Mod.nodup_init (filter bl m ★ mc) Hwfadd.wf_scopes
            have Hsts : FinMap.map_Forall
                (fun _ (v : Option (Any.t.{g})) => v.isSome = true)
                (Mod.initial_st m) := by
              exact Mod.nodup_init m (by simpa [filter, Mod.scopes] using WFM.wf_scopes)
            have WFTHS0 :
                ∀ (tid : Nat) (t : lmodThread «Σ»),
                  [fentry entryArg][tid]? = some t →
                  ∃ ht : Citree (crisE «Σ»)
                      (Any.t.{g}),
                    t = ⇓cris
                      (SB.sandbox (introModuleTopMask bl m) ht) := by
              intro tid t IN
              cases tid with
              | zero =>
                  simp at IN
                  cases IN
                  refine ⟨SB.sandbox_body (filter_fnsem bl (msk, bd)) entryArg, ?_⟩
                  unfold fentry ModTr.trans_fnsem crisTrans
                  rw [introModule_sandbox_body_sandbox_id
                    (introModuleTopMask bl m) (filter_fnsem bl (msk, bd))
                    entryArg HSUB_entry]
              | succ tid =>
                  simp at IN
            apply Paco.gpaco7_final
              (gf := @_gsim.{g,g+1,g+1})
              (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
              (gf_mon := gsim_mon)
            right
            exact intro_module_sched_gsim bl m mc rt rs Hr Hwfadd WFM WF DISJ EXCL2 0
              [fentry entryArg] (Mod.initial_st m) (Mod.initial_st mc)
              HstsU Hsts (Mod.well_scoped_init mc) WFTHS0
          · intro _ _ _
            apply (Paco.gpaco7_step (gf_mon := gsim_mon))
            apply _gsim.gsim_ret
            assumption

@[rocq_alias CFilter.smod_filter_intro]
theorem smod_filter_intro {Γ : HRA.{g+1}} [α : GAT.t.{g+1}]
    {τ : TypG.t.{g+1}}
    [β : GATIntp.t (iProp «Σ») α] [subHG Γ «Σ»] [invGS Γ «Σ» α]
    [crisG0 : crisG Γ «Σ» α β τ]
    (bl : GSet String) (sp : specmap.{g} «Σ») (md : SMod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md)
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
        (SMod.filter (msk_filter_out bl) md)) := by
  have Hmod :
      filter bl (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md) =
        SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
          (SMod.filter (msk_filter_out bl) md) := by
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
  exact intro_filter (Γ := Γ) (α := α) (β := β) (τ := τ) bl
    (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp md)

end CFilter

/-- Coq `cfilter_solver` tactic surface. -/
syntax "cfilter_solver" : tactic
macro_rules
  | `(tactic| cfilter_solver) =>
      `(tactic|
        (apply Mod.t_eq <;> try rfl
         · unfold CFilter.filter Mod.fnsems
           simp only [Std.ExtTreeMap.getElem?_map]
         · rfl))

end CRIS
