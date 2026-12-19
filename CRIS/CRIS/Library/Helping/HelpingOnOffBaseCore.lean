/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Library.Helping.HelpingOnOffBaseRoles
public import CRIS.Library.Helping.HelpingOnOffResource
public import CRIS.Filter.CallFilter
public import CRIS.Simulations.CtxRefine.CtxRefine
public import Std.Data.ExtTreeMap.Lemmas
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off proof layer

Program lookups, scheduler state and yield simulation from `library/helping/HelpingOnOffBase.v`.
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

theorem bind_unit_eta_cris {R : Type r}
    (tr : itree (crisE.{g+1} «Σ») Unit)
    (k : Unit → itree (crisE.{g+1} «Σ») R) :
    ITree.bind tr (fun _ => k ()) = ITree.bind tr k := by
  apply congrArg (fun k' : Unit → itree (crisE.{g+1} «Σ») R => ITree.bind tr k')
  funext x
  cases x
  rfl

theorem isSome_get?_extTreeMap_map
    {K : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V W : Type _} (f : K → V → W) (m : GMap K V) (k : K) :
    (PartialMap.get? (M := GMap K) (Std.ExtTreeMap.map f m) k).isSome =
      (PartialMap.get? (M := GMap K) m k).isSome := by
  simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map]

theorem get?_extTreeMap_map_none
    {K : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V W : Type _} (f : K → V → W) (m : GMap K V) (k : K) :
    PartialMap.get? (M := GMap K) m k = none →
      PartialMap.get? (M := GMap K) (Std.ExtTreeMap.map f m) k = none := by
  intro h
  cases hmap :
      PartialMap.get? (M := GMap K) (Std.ExtTreeMap.map f m) k with
  | none => rfl
  | some v =>
      have hsome := congrArg Option.isSome hmap
      rw [isSome_get?_extTreeMap_map f m k, h] at hsome
      simp at hsome

omit hsub hinv hcris hsch in
theorem sandbox_impossibleU_eq (msk : emask.{g+1} «Σ») {R : Type r} :
    SB.sandbox msk (impossibleU (E := crisE.{g+1} «Σ») (A := R)) =
      impossibleU (E := crisE.{g+1} «Σ») (A := R) := by
  unfold impossibleU
  rw [bind_trigger_vis]
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  congr
  funext v
  exact False.elim v.down.down

omit hsub hinv hcris hsch in
theorem sandbox_impossibleN_eq (msk : emask.{g+1} «Σ») {R : Type r} :
    SB.sandbox msk (impossibleN (E := crisE.{g+1} «Σ») (A := R)) =
      impossibleN (E := crisE.{g+1} «Σ») (A := R) := by
  unfold impossibleN
  rw [bind_trigger_vis]
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  congr
  funext v
  exact False.elim v.down.down

omit hsch in
theorem smod_impossibleU_eq (sp : specmap.{g+1} «Σ») {R : Type r} :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (impossibleU (E := crisE.{g+1} «Σ») (A := R)) =
      impossibleU (E := crisE.{g+1} «Σ») (A := R) := by
  unfold impossibleU
  rw [SRed.bind]
  rw [SRed.core]
  apply congrArg (fun k => ITree.bind
    (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») (EventProp.{g+1} False)
      (coreE.Take (EventProp.{g+1} False))) k)
  funext h
  exact False.elim h.down.down

omit hsch in
theorem smod_impossibleN_eq (sp : specmap.{g+1} «Σ») {R : Type r} :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (impossibleN (E := crisE.{g+1} «Σ») (A := R)) =
      impossibleN (E := crisE.{g+1} «Σ») (A := R) := by
  unfold impossibleN
  rw [SRed.bind]
  rw [SRed.core]
  apply congrArg (fun k => ITree.bind
    (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») (EventProp.{g+1} False)
      (coreE.Choose (EventProp.{g+1} False))) k)
  funext h
  exact False.elim h.down.down

omit hsub hinv hcris hsch in
theorem false_take_vis_eq_impossibleU {A : Type (g+2)} :
    itreeS.vis (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (coreE.Take (EventProp.{g+1} False))
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») A)
            h.down.down) =
      impossibleU (E := crisE.{g+1} «Σ») (A := A) := by
  unfold impossibleU
  rw [vis_trigger]

omit hsub hinv hcris hsch in
theorem false_take_vis_eq_crisTake :
    itreeS.vis (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (coreE.Take (EventProp.{g+1} False))
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) =
      crisTake («Σ» := «Σ») (EventProp.{g+1} False)
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) := by
  unfold crisTake crisCore
  rw [← vis_trigger]

omit hsub hinv hcris hsch in
theorem false_take_vis_bind_eq_crisTake
    {A : Type (g+2)}
    (k : A → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1}) :
    ITree.bind
        (itreeS.vis (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
          (coreE.Take (EventProp.{g+1} False))
          (fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1} (crisE.{g+1} «Σ») A)
              h.down.down)) k =
      crisTake («Σ» := «Σ») (EventProp.{g+1} False)
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) := by
  rw [false_take_vis_eq_impossibleU]
  rw [impossibleU_bind]
  unfold impossibleU crisTake crisCore
  rfl

omit hsub hinv hcris hsch in
theorem crisTake_false_bind_eq
    (k : Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1}) :
    ITree.bind
        (crisTake («Σ» := «Σ») (EventProp.{g+1} False)
          (fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
              h.down.down)) k =
      crisTake («Σ» := «Σ») (EventProp.{g+1} False)
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) := by
  rw [← false_take_vis_eq_crisTake]
  exact (false_take_vis_bind_eq_crisTake k).trans false_take_vis_eq_crisTake.symm

omit hsub hinv hcris hsch in
theorem impossibleU_eq_crisTake :
    impossibleU (E := crisE.{g+1} «Σ») (A := Any.t.{g+1}) =
      crisTake («Σ» := «Σ») (EventProp.{g+1} False)
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) := by
  exact false_take_vis_eq_impossibleU.symm.trans false_take_vis_eq_crisTake

theorem sandbox_smod_crisTake_false_bind_eq
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ»)
    (k : Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1}) :
    ITree.bind
        (SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (crisTake («Σ» := «Σ») (EventProp.{g+1} False)
              (fun h : EventProp.{g+1} False =>
                False.elim
                  (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
                  h.down.down)))) k =
      crisTake («Σ» := «Σ») (EventProp.{g+1} False)
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) := by
  rw [← impossibleU_eq_crisTake]
  rw [smod_impossibleU_eq (Γ := Γ) (α := α) (β := β) (sp := sp)]
  rw [sandbox_impossibleU_eq (msk := msk)]
  rw [impossibleU_bind]

theorem sandbox_inner_spawn_bad_arg_eq_crisTake
    (msk : emask.{g+1} «Σ») (arg : Any.t.{g+1})
    (k : Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (Harg : Any.downcast (T := String × SAny.t.{g}) arg = none) :
    (x <- ⇓sb(msk)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr._spawn.{g})
            (SchI.inner_spawn («Σ» := «Σ»)) arg)) ;;
      k x) =
      crisTake («Σ» := «Σ») (EventProp.{g+1} False)
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) := by
  unfold cfunU
  rw [Harg]
  simp only [unwrapU, impossibleU_bind]
  rw [smod_impossibleU_eq (Γ := Γ) (α := α) (β := β)
    (sp := (∅ : specmap.{g+1} «Σ»))]
  rw [sandbox_impossibleU_eq (msk := msk)]
  rw [impossibleU_bind]
  rw [impossibleU_eq_crisTake]

def sched_inner_spawn_after (msk : emask.{g+1} «Σ»)
    (arg : Any.t.{g+1})
    (k : Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1}) :
    Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
  x <- ⇓sb(msk)
    (SModTr.trans (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr._spawn.{g})
        (SchI.inner_spawn («Σ» := «Σ»)) arg)) ;;
  k x

def sched_inner_spawn_pend_rest (ret : Any.t.{g+1}) :
    itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  arg' <- unwrapU
    (E := crisE.{g+1} «Σ»)
    (X := SAny.t.{g})
    (Any.downcast (T := SAny.t.{g}) ret) ;;
  ths <- cgetU
    (E := crisE.{g+1} «Σ»)
    (T := thpool.{g}) SchI.v_ths ;;
  tid <- cgetU
    (E := crisE.{g+1} «Σ»)
    (T := SchNat.{g}) SchI.v_tid ;;
  r <- match ths[tid.down]? with
    | some (stid, _) =>
        cput (E := crisE.{g+1} «Σ»)
          SchI.v_ths
          (ths.set tid.down (stid, some arg')) ;;;
        Sch.terminate
          (E := crisE.{g+1} «Σ»)
    | none =>
        triggerUB
          (E := crisE.{g+1} «Σ»)
          (A := Unit) ;;
  Ret (E := crisE.{g+1} «Σ»)
    (R := Any.t.{g+1})
    (Any.upcast (T := SchUnit.{g})
      (ULift.up r))

theorem sched_inner_spawn_after_bad_arg_eq_crisTake
    (msk : emask.{g+1} «Σ») (arg : Any.t.{g+1})
    (k : Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (Harg : Any.downcast (T := String × SAny.t.{g}) arg = none) :
    sched_inner_spawn_after (Γ := Γ) (α := α) (β := β) (τ := τ)
        msk arg k =
      crisTake («Σ» := «Σ») (EventProp.{g+1} False)
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) := by
  exact sandbox_inner_spawn_bad_arg_eq_crisTake
    (Γ := Γ) (α := α) (β := β) (τ := τ)
    (msk := msk) (arg := arg) (k := k) Harg

theorem sandbox_spawn_bad_arg_eq_crisTake
    (msk : emask.{g+1} «Σ») (arg : Any.t.{g+1})
    (k : Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (Harg : Any.downcast (T := String × SAny.t.{g}) arg = none) :
    (x <- ⇓sb(msk)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.spawn.{g})
            (SchI.spawn («Σ» := «Σ»)) arg)) ;;
      k x) =
      crisTake («Σ» := «Σ») (EventProp.{g+1} False)
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) := by
  unfold cfunU
  rw [Harg]
  simp only [unwrapU, impossibleU_bind]
  rw [smod_impossibleU_eq (Γ := Γ) (α := α) (β := β)
    (sp := (∅ : specmap.{g+1} «Σ»))]
  rw [sandbox_impossibleU_eq (msk := msk)]
  rw [impossibleU_bind]
  rw [impossibleU_eq_crisTake]

omit hsub hinv hcris hsch in
theorem sandbox_core_choose_eq
    (msk : emask.{g+1} «Σ») (X : Type (g+2)) :
    SB.sandbox msk
        (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
          (coreE.Choose X)) =
      trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
        (coreE.Choose X) := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq, SBRed.ret]

omit hsub hinv hcris hsch in
theorem false_take_trigger_bind_eq_crisTake
    (k : Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1}) :
    ITree.bind
        (ITree.bind
          (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
            (EventProp.{g+1} False)
            (coreE.Take (EventProp.{g+1} False)))
          (fun h : EventProp.{g+1} False =>
            False.elim
              (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
              h.down.down)) k =
      crisTake («Σ» := «Σ») (EventProp.{g+1} False)
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) := by
  rw [bind_trigger_vis]
  exact false_take_vis_bind_eq_crisTake k

omit hsub hinv hcris hsch in
theorem sandbox_trigger_reject_eq_false_take
    {E : iEvent.{g+1}} [E -< crisE.{g+1} «Σ»]
    (msk : emask.{g+1} «Σ») {X : Type (g+2)} (ev : E X)
    (Hmask : (msk X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev)) =
      false) :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g+1} «Σ») X ev) =
      itreeS.vis (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (coreE.Take (EventProp.{g+1} False))
        (fun h : EventProp.{g+1} False =>
          False.elim
            (C := Citree.{g+1} (crisE.{g+1} «Σ») X)
            h.down.down) := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp [Hmask]

theorem bool_or_eq_false_of_not_or {a b : Bool}
    (h : ¬ (a = true ∨ b = true)) :
    (a || b) = false := by
  cases a <;> cases b <;> simp at h ⊢

theorem bool_eq_false_of_not_true {a : Bool} (h : ¬ a = true) :
    a = false := by
  cases a <;> simp at h ⊢

omit hsub hinv hcris hsch in
theorem match_sum_eq_on_left
    {E : iEvent.{g+1}} {I R : Type (g+1)}
    (lr : I ⊕ R) (body : I → itree E R) :
    (match lr with
    | Sum.inl l => body l
    | Sum.inr r => Ret (E := E) r) =
      ITree.on_left lr body := by
  cases lr <;> rfl

theorem insert_union_with_r_of_left_none
    {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {V : Type v} (m1 m2 : GMap K (Option V)) (k : K) (v : Option V)
    (h1 : PartialMap.get? m1 k = none) :
    PartialMap.insert (m1 +# m2) k v =
      m1 +# PartialMap.insert m2 k v := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro j
  by_cases hkj : k = j
  · subst j
    change PartialMap.get? (PartialMap.insert (m1 +# m2) k v) k =
      PartialMap.get? (m1 +# PartialMap.insert m2 k v) k
    rw [Iris.Std.lookup_insert, lookup_union_with_uwnd, h1, Iris.Std.lookup_insert]
  · change PartialMap.get? (PartialMap.insert (m1 +# m2) k v) j =
      PartialMap.get? (m1 +# PartialMap.insert m2 k v) j
    rw [Iris.Std.lookup_insert_ne hkj, lookup_union_with_uwnd,
      lookup_union_with_uwnd, Iris.Std.lookup_insert_ne hkj]

omit hsub hinv hcris hsch in
theorem compile_none_eq_triggerUB
    (ms : LMod.t.{g+1} (GRAUR «Σ»)) (arg : Any.t.{g+1})
    (ENTRY : PartialMap.get? (LMod.fnsems ms) fname.entry = none) :
    LMod.compile ms arg =
      triggerUB (E := coreE.{g+1}) (A := Any.t.{g+1}) := by
  unfold LMod.compile
  rw [ENTRY]
  simp [unwrapU, impossibleU_bind]
  rfl

omit hsub hinv hcris hsch in
theorem compile_some_eq_thread
    (ms : LMod.t.{g+1} (GRAUR «Σ»)) (it : Any.t.{g+1} → lmodThread.{g+1} «Σ»)
    (arg : Any.t.{g+1})
    (ENTRY : PartialMap.get? (LMod.fnsems ms) fname.entry = some it) :
    LMod.compile ms arg =
      ITree.bind
        (interpThread (LMod.prog ms) 0 [it arg] (LMod.initial_st ms))
        (fun ret : threadRet «Σ» =>
          Ret (E := coreE.{g+1}) (R := Any.t.{g+1}) ret.2) := by
  unfold LMod.compile LModTr.trans LModTr.interp_callE interpThread
  rw [ENTRY]
  simp [unwrapU, itreeS.bind_ret_l]
  rfl

omit hsub hinv hcris hsch in
theorem gsim_triggerUB_src
    (ps pt : smj) (itr_tgt : Beh.L.{g+1}) :
    @gsim.{g+1} (Any.t.{g+1}) (Any.t.{g+1})
      (@retEq.{g+1}) ps pt
      (triggerUB (E := coreE.{g+1}) (A := Any.t.{g+1})) itr_tgt := by
  apply Paco.gpaco7_init
    (gf := @_gsim.{g+1,g+2,g+2})
    (clo := Paco.cpn7 (@_gsim.{g+1,g+2,g+2}))
    (gf_mon := gsim_mon)
    (wcom := Paco.cpn7_wcompat (@_gsim.{g+1,g+2,g+2}) gsim_mon)
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  unfold triggerUB unwrapU impossibleU
  apply _gsim.gsim_takeL (ps0 := ps)
  intro x
  cases x.down.down

omit hsub hinv hcris hsch in
theorem helping_interpThread_state_triggerUB_tail
    {«Σ» : GRA.{g+2}}
    (k : (thsState.{g+1} «Σ» ⊕ lmodThreadRet.{g+1}) →
      Citree.{g+1} (lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1}) lmodThreadRet.{g+1})
    (st : lstateT.{g+1} (GRAUR «Σ»)) :
    LModTr.interp_stateE (E := coreE.{g+1}) lmodThreadRet.{g+1}
      (ITree.bind
        (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := thsState.{g+1} «Σ» ⊕ lmodThreadRet.{g+1})) k)
      st =
    triggerUB (E := coreE.{g+1}) (A := threadRet.{g+1} «Σ») := by
  unfold LModTr.interp_stateE
  unfold triggerUB unwrapU impossibleU
  simp only
  have Hraw :
      ITree.bind
        (ITree.bind
          (trigger (E := coreE.{g+1}) (F := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
            (EventProp.{g+1} False) (coreE.Take (EventProp.{g+1} False)))
          (fun h => False.elim h.down.down))
        k =
      ITree.bind
        (trigger (E := coreE.{g+1}) (F := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (EventProp.{g+1} False) (coreE.Take (EventProp.{g+1} False)))
        (fun h => False.elim h.down.down) := by
    rw [itreeS.bind_bind]
    apply congrArg (fun f =>
      ITree.bind
        (trigger (E := coreE.{g+1}) (F := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (EventProp.{g+1} False) (coreE.Take (EventProp.{g+1} False))) f)
    funext h
    exact False.elim h.down.down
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
  exact False.elim h.down.down

omit hsub hinv hcris hsch in
theorem helping_interpThread_state_tau_triggerUB_tail
    {«Σ» : GRA.{g+2}}
    (k : (thsState.{g+1} «Σ» ⊕ lmodThreadRet.{g+1}) →
      Citree.{g+1} (lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1}) lmodThreadRet.{g+1})
    (st : lstateT.{g+1} (GRAUR «Σ»)) :
    LModTr.interp_stateE (E := coreE.{g+1}) lmodThreadRet.{g+1}
      (Tau
        (ITree.bind
          (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
            (A := thsState.{g+1} «Σ» ⊕ lmodThreadRet.{g+1})) k))
      st =
    Tau (triggerUB (E := coreE.{g+1}) (A := threadRet.{g+1} «Σ»)) := by
  rw [show LModTr.interp_stateE (E := coreE.{g+1}) lmodThreadRet.{g+1}
      (Tau
        (ITree.bind
          (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
            (A := thsState.{g+1} «Σ» ⊕ lmodThreadRet.{g+1})) k))
      st =
        Tau (LModTr.interp_stateE (E := coreE.{g+1}) lmodThreadRet.{g+1}
          (ITree.bind
            (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
              (A := thsState.{g+1} «Σ» ⊕ lmodThreadRet.{g+1})) k)
          st) by
    unfold LModTr.interp_stateE
    rw [itreeS.interp_state_tau]]
  rw [helping_interpThread_state_triggerUB_tail]

omit hsub hinv hcris hsch in
theorem helping_interpThread_none
    {«Σ» : GRA.{g+2}} (prog : lmodProg.{g+1} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g+1} «Σ»)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (Hi : tp[tid]? = none) :
    interpThread prog tid tp st =
      Tau (triggerUB (E := coreE.{g+1}) (A := threadRet.{g+1} «Σ»)) := by
  unfold interpThread
  rw [unfold_iterV]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi, itreeV_itree]
  rw [itreeS.bind_tau]
  rw [helping_interpThread_state_tau_triggerUB_tail]

omit hsub hinv hcris hsch in
theorem helping_interpThread_ret_zero
    {«Σ» : GRA.{g+2}} (prog : lmodProg.{g+1} «Σ»)
    (tp : List (lmodThread.{g+1} «Σ»)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (rv : Any.t.{g+1})
    (Hi : tp[0]? = some (Ret (E := (lmodE.{g+1} (GRAUR «Σ»))) rv)) :
    interpThread prog 0 tp st =
      Tau (Ret (E := coreE.{g+1}) (R := threadRet.{g+1} «Σ») (st, rv)) := by
  unfold interpThread
  rw [unfold_iterV (handleCallE prog) (0, tp)]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi]
  rw [show observe (Ret (E := (lmodE.{g+1} (GRAUR «Σ»))) (R := lmodThreadRet.{g+1}) rv) =
        itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp only [ite_true, itreeV_itree]
  simp [LModTr.interp_stateE, itreeS.bind_tau, itreeS.bind_ret_l,
    itreeS.interp_state_tau, itreeS.interp_state_ret]

omit hsub hinv hcris hsch in
theorem helping_interpThread_ret_succ
    {«Σ» : GRA.{g+2}} (prog : lmodProg.{g+1} «Σ») (tid : Nat)
    (tp : List (lmodThread.{g+1} «Σ»)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (rv : Any.t.{g+1})
    (Hi : tp[tid.succ]? = some (Ret (E := (lmodE.{g+1} (GRAUR «Σ»))) rv)) :
    interpThread prog tid.succ tp st =
      Tau (triggerUB (E := coreE.{g+1}) (A := threadRet.{g+1} «Σ»)) := by
  unfold interpThread
  rw [unfold_iterV (handleCallE prog) (tid.succ, tp)]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi]
  rw [show observe (Ret (E := (lmodE.{g+1} (GRAUR «Σ»))) (R := lmodThreadRet.{g+1}) rv) =
        itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp only [Nat.succ_ne_zero, reduceIte, itreeV_itree]
  rw [itreeS.bind_tau]
  rw [helping_interpThread_state_tau_triggerUB_tail]

omit hsub hinv hcris hsch in
theorem helping_gsim_thread_triggerUB_src
    {«Σ» : GRA.{g+2}} {rel co : GSimRel.{g+1,g+2,g+2}}
    {RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop}
    (ps pt : smj) (itr_tgt : Citree.{g+1} coreE.{g+1} (threadRet.{g+1} «Σ»)) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) rel co
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR ps pt
      (triggerUB (E := coreE.{g+1}) (A := threadRet.{g+1} «Σ»)) itr_tgt := by
  apply Paco.gpaco7_step (gf_mon := gsim_mon)
  unfold triggerUB unwrapU impossibleU
  apply _gsim.gsim_takeL (ps0 := ps)
  intro x
  cases x.down.down

omit hsub hinv hcris hsch in
theorem helping_callThreadCont_none
    {«Σ» : GRA.{g+2}} (prog : lmodProg.{g+1} «Σ») (tid : Nat)
    (tp : List (lmodThread.{g+1} «Σ»)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (args : Any.t.{g+1})
    (k : Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (Hfn : prog fn = none) :
    callThreadCont prog tid tp st fn args k =
      triggerUB (E := coreE.{g+1}) (A := threadRet.{g+1} «Σ») := by
  unfold callThreadCont
  rw [Hfn]
  simp [unwrapU, impossibleU_bind]
  simpa [triggerUB, unwrapU, impossibleU_bind] using
    (helping_interpThread_state_triggerUB_tail
      (fun _ : thsState.{g+1} «Σ» ⊕ lmodThreadRet.{g+1} =>
        triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := lmodThreadRet.{g+1})) st)

omit hsub hinv hcris hsch in
theorem helping_callThreadCont_some
    {«Σ» : GRA.{g+2}} (prog : lmodProg.{g+1} «Σ») (tid : Nat)
    (tp : List (lmodThread.{g+1} «Σ»)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (args : Any.t.{g+1})
    (k : Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (bd : Any.t.{g+1} → lmodThread.{g+1} «Σ»)
    (Hfn : prog fn = some bd) :
    callThreadCont prog tid tp st fn args k =
      interpThread prog tid
        (tp.set tid
          (ITree.bind (bd args)
            (fun x : lmodThreadRet.{g+1} => Tau (⇓cris (k x))))) st := by
  unfold callThreadCont interpThread
  rw [Hfn]
  simp [unwrapU, itreeS.bind_ret_l]

omit hsub hinv hcris hsch in
theorem helping_spawnThreadCont_none
    {«Σ» : GRA.{g+2}} (prog : lmodProg.{g+1} «Σ») (tid : Nat)
    (tp : List (lmodThread.{g+1} «Σ»)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (args : Any.t.{g+1})
    (k : Nat → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (Hfn : prog fn = none) :
    spawnThreadCont prog tid tp st fn args k =
      triggerUB (E := coreE.{g+1}) (A := threadRet.{g+1} «Σ») := by
  unfold spawnThreadCont
  rw [Hfn]
  simp [unwrapU, impossibleU_bind]
  simpa [triggerUB, unwrapU, impossibleU_bind] using
    (helping_interpThread_state_triggerUB_tail
      (fun _ : thsState.{g+1} «Σ» ⊕ lmodThreadRet.{g+1} =>
        triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := lmodThreadRet.{g+1})) st)

omit hsub hinv hcris hsch in
theorem helping_spawnThreadCont_some
    {«Σ» : GRA.{g+2}} (prog : lmodProg.{g+1} «Σ») (tid : Nat)
    (tp : List (lmodThread.{g+1} «Σ»)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (args : Any.t.{g+1})
    (k : Nat → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (bd : Any.t.{g+1} → lmodThread.{g+1} «Σ»)
    (Hfn : prog fn = some bd) :
    spawnThreadCont prog tid tp st fn args k =
      interpThread prog tid ((tp.set tid (⇓cris (k tp.length))) ++ [bd args]) st := by
  unfold spawnThreadCont interpThread
  rw [Hfn]
  simp [unwrapU, itreeS.bind_ret_l]

omit hsub hinv hcris hsch in
theorem lookup_insert_funid_entry {V : Type v}
    (m : GMap fname V) (fn : String) (x : V) :
    PartialMap.get? (M := GMap fname) (PartialMap.insert m (fname.funid fn) x)
        fname.entry =
      PartialMap.get? (M := GMap fname) m fname.entry := by
  rw [Iris.Std.lookup_insert_ne]
  intro h
  cases h

omit hsub hinv hcris hsch in
theorem lookup_singleton_funid_entry {V : Type v}
    (fn : String) (x : V) :
    PartialMap.get? (M := GMap fname)
      (PartialMap.singleton (fname.funid fn) x : GMap fname V) fname.entry =
      none := by
  rw [Iris.Std.lookup_singleton_ne]
  intro h
  cases h

abbrev concInst : concGS «Σ» :=
  crisG_conc (Γ := Γ) (α := α) (β := β) (τ := τ)

@[rocq_alias HelpingOnOff.mod_src]
abbrev mod_src : Mod.t.{g+1} «Σ» :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs ★
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))

@[rocq_alias HelpingOnOff.mod_tgt]
abbrev mod_tgt : Mod.t.{g+1} «Σ» :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs ★
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))

theorem mod_src_entry_none :
    PartialMap.get?
      (Mod.fnsems (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs))
      fname.entry = none := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  change PartialMap.get?
    (Mod.fnsems
      (HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs ★
        CFilter.filter msk
          (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
    fname.entry = none
  rw [Mod.fnsems_add, lookup_union_with_uwnd]
  have Hoff : PartialMap.get?
      (Mod.fnsems (HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs))
      fname.entry = none := by
    unfold HelpingOff.t SMod.to_mod Mod.fnsems SMod.fnsems
      HelpingOff.Mod HelpingOff.fnsems
    apply get?_extTreeMap_map_none
    rw [lookup_insert_funid_entry, lookup_singleton_funid_entry]
  have Hsch : PartialMap.get?
      (Mod.fnsems (CFilter.filter msk
        (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
      fname.entry = none := by
    unfold CFilter.filter Mod.fnsems SchI.t SMod.to_mod SMod.fnsems
      SchI.smod SchI.fnsems
    apply get?_extTreeMap_map_none
    apply get?_extTreeMap_map_none
    rw [lookup_insert_funid_entry, lookup_insert_funid_entry,
      lookup_insert_funid_entry, lookup_singleton_funid_entry]
  rw [Hoff, Hsch]

theorem mod_tgt_entry_none :
    PartialMap.get?
      (Mod.fnsems (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs))
      fname.entry = none := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  change PartialMap.get?
    (Mod.fnsems
      (HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs ★
        CFilter.filter msk
          (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
    fname.entry = none
  rw [Mod.fnsems_add, lookup_union_with_uwnd]
  have Hon : PartialMap.get?
      (Mod.fnsems (HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs))
      fname.entry = none := by
    unfold HelpingOn.t SMod.to_mod Mod.fnsems SMod.fnsems
      HelpingOn.Mod HelpingOn.fnsems
    apply get?_extTreeMap_map_none
    rw [lookup_insert_funid_entry, lookup_singleton_funid_entry]
  have Hsch : PartialMap.get?
      (Mod.fnsems (CFilter.filter msk
        (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
      fname.entry = none := by
    unfold CFilter.filter Mod.fnsems SchI.t SMod.to_mod SMod.fnsems
      SchI.smod SchI.fnsems
    apply get?_extTreeMap_map_none
    apply get?_extTreeMap_map_none
    rw [lookup_insert_funid_entry, lookup_insert_funid_entry,
      lookup_insert_funid_entry, lookup_singleton_funid_entry]
  rw [Hon, Hsch]

@[rocq_alias HelpingOnOff.msk_ctx]
def msk_ctx (msk' : emask.{g+1} «Σ») : Prop :=
  (∀ k, msk' _ (subevent _ (pgE.SGet k)) = true →
      k.scope ∉ SchI.scopes ++ HelpingOn.scopes mn) ∧
    (∀ k v, msk' _ (subevent _ (pgE.SPut k v)) = true →
      k.scope ∉ SchI.scopes ++ HelpingOn.scopes mn)

@[rocq_alias HelpingOnOff.prog_s]
def prog_s (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    String → Option (Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}) :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  LMod.prog (Mod.to_lmod
    (((SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (HelpingOff.Mod (Γ := Γ) (α := α) (β := β) mn jobs) ★
        CFilter.filter msk
          (SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
            (SchI.smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))) ★ ctx)) rs)

@[rocq_alias HelpingOnOff.prog_t]
def prog_t (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    String → Option (Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}) :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  LMod.prog (Mod.to_lmod
    (((SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (HelpingOn.Mod (Γ := Γ) (α := α) (β := β) mn jobs) ★
        CFilter.filter msk
          (SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
            (SchI.smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))) ★ ctx)) rs)

@[rocq_alias HelpingOnOff.run_s]
def run_s : Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  fun x =>
    ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (HelpingOff.run (Γ := Γ) (α := α) (β := β) jobs x))))

@[rocq_alias HelpingOnOff.run_t]
def run_t : Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  fun x =>
    ⇓cris (⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs x))))

@[rocq_alias HelpingOnOff.help_s]
def help_s : Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  fun x =>
    ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (HelpingOff.help (Γ := Γ) (α := α) (β := β) x))))

@[rocq_alias HelpingOnOff.help_t]
def help_t : Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  fun x =>
    ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (HelpingOn.help (Γ := Γ) (α := α) (β := β) mn jobs x))))

@[rocq_alias HelpingOnOff.yield]
def yield : Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  fun x =>
    ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
          (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) x))))

@[rocq_alias HelpingOnOff.inner_spawn]
def inner_spawn : Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  fun x =>
    ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr._spawn.{g})
          (SchI.inner_spawn («Σ» := «Σ»)) x))))

@[rocq_alias HelpingOnOff.spawn]
def spawn : Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  fun x =>
    ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.spawn.{g})
          (SchI.spawn («Σ» := «Σ»)) x))))

@[rocq_alias HelpingOnOff.join]
def join : Any.t.{g+1} → Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  fun x =>
    ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.join.{g})
          (SchI.join («Σ» := «Σ»)) x))))

theorem helping_off_wf :
    Mod.wf (HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs) := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  constructor
  · intro fno x hx
    simp [HelpingOff.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      HelpingOff.Mod, HelpingOff.fnsems, PartialMap.get?,
      Std.ExtTreeMap.getElem?_map] at hx
    rcases hx with ⟨y, hlookup, hx⟩
    subst x
    change PartialMap.get? (M := GMap fname) _ fno = some y at hlookup
    rw [Iris.Std.lookup_insert_Some] at hlookup
    rcases hlookup with ⟨_, hlookup⟩ | ⟨_, hlookup⟩
    · subst y
      rfl
    · rw [Iris.Std.lookup_singleton_Some] at hlookup
      rcases hlookup with ⟨_, hlookup⟩
      subst y
      rfl
  · simp [HelpingOff.t, SMod.to_mod, Mod.scopes, SMod.scopes,
      HelpingOff.Mod, HelpingOff.scopes]

theorem helping_on_off_dom_eq :
    ∀ fno,
      (PartialMap.get? (Mod.fnsems
        (HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs)) fno).isSome =
        (PartialMap.get? (Mod.fnsems
          (HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs)) fno).isSome := by
  intro fno
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let on : Mod.t.{g+1} «Σ» :=
    HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs
  let off : Mod.t.{g+1} «Σ» :=
    HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs
  change (PartialMap.get? (Mod.fnsems off) fno).isSome =
    (PartialMap.get? (Mod.fnsems on) fno).isSome
  have hhelp_run :
      fname.funid (Helping.help mn) ≠ fname.funid (Helping.run mn) := by
    intro h
    injection h with h'
    have hlist := congrArg String.toList h'
    simp [Helping.help, Helping.run] at hlist
  by_cases hhelp : fname.funid (Helping.help mn) = fno
  · subst fno
    simp only [on, off, HelpingOn.t, HelpingOff.t, HelpingOn.Mod, HelpingOff.Mod,
      HelpingOn.fnsems, HelpingOff.fnsems, SMod.to_mod, Mod.fnsems, SMod.fnsems]
    rw [isSome_get?_extTreeMap_map, isSome_get?_extTreeMap_map]
    rw [Iris.Std.lookup_insert, Iris.Std.lookup_insert]
    rfl
  · by_cases hrun : fname.funid (Helping.run mn) = fno
    · subst fno
      simp only [on, off, HelpingOn.t, HelpingOff.t, HelpingOn.Mod, HelpingOff.Mod,
        HelpingOn.fnsems, HelpingOff.fnsems, SMod.to_mod, Mod.fnsems, SMod.fnsems]
      rw [isSome_get?_extTreeMap_map, isSome_get?_extTreeMap_map]
      rw [Iris.Std.lookup_insert_ne hhelp_run, Iris.Std.lookup_insert_ne hhelp_run]
      rw [Iris.Std.lookup_singleton, Iris.Std.lookup_singleton]
      rfl
    · simp only [on, off, HelpingOn.t, HelpingOff.t, HelpingOn.Mod, HelpingOff.Mod,
        HelpingOn.fnsems, HelpingOff.fnsems, SMod.to_mod, Mod.fnsems, SMod.fnsems]
      rw [isSome_get?_extTreeMap_map, isSome_get?_extTreeMap_map]
      rw [Iris.Std.lookup_insert_ne hhelp, Iris.Std.lookup_insert_ne hhelp]
      rw [Iris.Std.lookup_singleton_ne hrun, Iris.Std.lookup_singleton_ne hrun]

theorem helping_on_off_scopes_eq :
    Mod.scopes (HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs) =
      Mod.scopes (HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs) := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simp [HelpingOn.t, HelpingOff.t, SMod.to_mod, Mod.scopes, SMod.scopes,
    HelpingOn.Mod, HelpingOff.Mod, HelpingOn.scopes, HelpingOff.scopes]

theorem mod_add_scopes_congr_left
    (m1 m2 m3 : Mod.t.{g+1} «Σ»)
    (h : Mod.scopes m1 = Mod.scopes m2) :
    Mod.scopes (m1 ★ m3) = Mod.scopes (m2 ★ m3) := by
  simp [Mod.add, Mod.scopes, h]

theorem sch_yield_lookup :
    PartialMap.get? (Mod.fnsems
      (CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
        (fname.funid (fn_name SchHdr.yield.{g})) =
      some (some (CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
            (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))) := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simp [CFilter.filter, CFilter.filter_fnsem, SchI.t, SchI.smod, SchI.fnsems,
    SMod.to_mod, Mod.fnsems, SMod.fnsems, SMod.fnsem_to_mod, PartialMap.get?,
    Std.ExtTreeMap.getElem?_map]
  refine ⟨msk_real (msk_scp SchI.scopes msk_true), none,
    cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
      (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)), ?_, rfl, rfl⟩
  change PartialMap.get? (M := GMap fname)
      (PartialMap.insert
        (PartialMap.insert
          (PartialMap.insert
            (PartialMap.singleton (fname.funid (fn_name SchHdr._spawn.{g}))
              (some (msk_real (msk_scp SchI.scopes msk_true), none,
                cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr._spawn.{g})
                  (SchI.inner_spawn («Σ» := «Σ»)))))
            (fname.funid (fn_name SchHdr.spawn.{g}))
            (some (msk_real (msk_scp SchI.scopes msk_true), none,
              cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.spawn.{g})
                (SchI.spawn («Σ» := «Σ»)))))
          (fname.funid (fn_name SchHdr.yield.{g}))
          (some (msk_real (msk_scp SchI.scopes msk_true), none,
            cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
              (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))))
        (fname.funid (fn_name SchHdr.join.{g}))
        (some (msk_real (msk_scp SchI.scopes msk_true), none,
          cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.join.{g})
            (SchI.join («Σ» := «Σ»)))))
      (fname.funid (fn_name SchHdr.yield.{g})) =
    some (some (msk_real (msk_scp SchI.scopes msk_true), none,
      cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
        (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
  rw [Iris.Std.lookup_insert_ne (by decide), Iris.Std.lookup_insert]

theorem sch_inner_spawn_lookup :
    PartialMap.get? (Mod.fnsems
      (CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
        (fname.funid (fn_name SchHdr._spawn.{g})) =
      some (some (CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr._spawn.{g})
            (SchI.inner_spawn («Σ» := «Σ»))))) := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simp [CFilter.filter, CFilter.filter_fnsem, SchI.t, SchI.smod, SchI.fnsems,
    SMod.to_mod, Mod.fnsems, SMod.fnsems, SMod.fnsem_to_mod, PartialMap.get?,
    Std.ExtTreeMap.getElem?_map]
  refine ⟨msk_real (msk_scp SchI.scopes msk_true), none,
    cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr._spawn.{g})
      (SchI.inner_spawn («Σ» := «Σ»)), ?_, rfl, rfl⟩
  change PartialMap.get? (M := GMap fname)
      (SchI.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
      (fname.funid (fn_name SchHdr._spawn.{g})) =
    some (some (msk_real (msk_scp SchI.scopes msk_true), none,
      cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr._spawn.{g})
        (SchI.inner_spawn («Σ» := «Σ»))))
  unfold SchI.fnsems
  rw [Iris.Std.lookup_insert_ne (by decide), Iris.Std.lookup_insert_ne (by decide),
    Iris.Std.lookup_insert_ne (by decide), Iris.Std.lookup_singleton]

theorem sch_spawn_lookup :
    PartialMap.get? (Mod.fnsems
      (CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
        (fname.funid (fn_name SchHdr.spawn.{g})) =
      some (some (CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.spawn.{g})
            (SchI.spawn («Σ» := «Σ»))))) := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simp [CFilter.filter, CFilter.filter_fnsem, SchI.t, SchI.smod, SchI.fnsems,
    SMod.to_mod, Mod.fnsems, SMod.fnsems, SMod.fnsem_to_mod, PartialMap.get?,
    Std.ExtTreeMap.getElem?_map]
  refine ⟨msk_real (msk_scp SchI.scopes msk_true), none,
    cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.spawn.{g})
      (SchI.spawn («Σ» := «Σ»)), ?_, rfl, rfl⟩
  change PartialMap.get? (M := GMap fname)
      (SchI.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
      (fname.funid (fn_name SchHdr.spawn.{g})) =
    some (some (msk_real (msk_scp SchI.scopes msk_true), none,
      cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.spawn.{g})
        (SchI.spawn («Σ» := «Σ»))))
  unfold SchI.fnsems
  rw [Iris.Std.lookup_insert_ne (by decide), Iris.Std.lookup_insert_ne (by decide),
    Iris.Std.lookup_insert]

theorem sch_join_lookup :
    PartialMap.get? (Mod.fnsems
      (CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
        (fname.funid (fn_name SchHdr.join.{g})) =
      some (some (CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.join.{g})
            (SchI.join («Σ» := «Σ»))))) := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simp [CFilter.filter, CFilter.filter_fnsem, SchI.t, SchI.smod, SchI.fnsems,
    SMod.to_mod, Mod.fnsems, SMod.fnsems, SMod.fnsem_to_mod, PartialMap.get?,
    Std.ExtTreeMap.getElem?_map]
  refine ⟨msk_real (msk_scp SchI.scopes msk_true), none,
    cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.join.{g})
      (SchI.join («Σ» := «Σ»)), ?_, rfl, rfl⟩
  change PartialMap.get? (M := GMap fname)
      (SchI.fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
      (fname.funid (fn_name SchHdr.join.{g})) =
    some (some (msk_real (msk_scp SchI.scopes msk_true), none,
      cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.join.{g})
        (SchI.join («Σ» := «Σ»))))
  unfold SchI.fnsems
  rw [Iris.Std.lookup_insert]

@[rocq_alias HelpingOnOff.wf_src]
theorem wf_src (ctx : Mod.t.{g+1} «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) := by
  intro WF
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let on : Mod.t.{g+1} «Σ» :=
    HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs
  let off : Mod.t.{g+1} «Σ» :=
    HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
  have Honoff_dom : ∀ fno,
      (PartialMap.get? (Mod.fnsems off) fno).isSome =
        (PartialMap.get? (Mod.fnsems on) fno).isSome := by
    intro fno
    simpa [on, off] using
      helping_on_off_dom_eq (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs fno
  have Hleft_dom : ∀ fno,
      (PartialMap.get? (Mod.fnsems (off ★ sch)) fno).isSome =
        (PartialMap.get? (Mod.fnsems (on ★ sch)) fno).isSome := by
    intro fno
    rw [Mod.fnsems_add, Mod.fnsems_add, lookup_union_with_uwnd, lookup_union_with_uwnd]
    generalize hoff : PartialMap.get? (Mod.fnsems off) fno = offv
    generalize hon : PartialMap.get? (Mod.fnsems on) fno = onv
    generalize hsch : PartialMap.get? (Mod.fnsems sch) fno = schv
    have hdom : offv.isSome = onv.isSome := by
      simpa [hoff, hon] using Honoff_dom fno
    cases offv <;> cases onv <;> cases schv <;> simp [uwnd] at hdom ⊢
  have Hoff_wf : Mod.wf off := by
    simpa [off] using
      helping_off_wf (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
  have Hscopes_eq : Mod.scopes off = Mod.scopes on := by
    simpa [off, on] using
      helping_on_off_scopes_eq (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
  change Mod.wf ((on ★ sch) ★ ctx) at WF
  have Houter := Mod.add_wf_inv (on ★ sch) ctx WF
  have Hleft_wf : Mod.wf (on ★ sch) := Houter.1
  have Hctx_wf : Mod.wf ctx := Houter.2.1
  have Hleft_ctx_disj : PartialMap.disjoint (Mod.fnsems (on ★ sch)) (Mod.fnsems ctx) :=
    Houter.2.2.1
  have Hleft_ctx_nodup : (Mod.scopes (on ★ sch) ++ Mod.scopes ctx).Nodup :=
    Houter.2.2.2
  have Hinner := Mod.add_wf_inv on sch Hleft_wf
  have Hsch_wf : Mod.wf sch := Hinner.2.1
  have Hon_sch_disj : PartialMap.disjoint (Mod.fnsems on) (Mod.fnsems sch) :=
    Hinner.2.2.1
  have Hon_sch_nodup : (Mod.scopes on ++ Mod.scopes sch).Nodup :=
    Hinner.2.2.2
  have Hoff_sch_disj : PartialMap.disjoint (Mod.fnsems off) (Mod.fnsems sch) := by
    intro fno hboth
    exact Hon_sch_disj fno ⟨by simpa [Honoff_dom fno] using hboth.1, hboth.2⟩
  have Hoff_sch_nodup : (Mod.scopes off ++ Mod.scopes sch).Nodup := by
    rw [Hscopes_eq]
    exact Hon_sch_nodup
  have Hsrc_left_wf : Mod.wf (off ★ sch) :=
    Mod.add_wf off sch Hoff_wf Hsch_wf Hoff_sch_disj Hoff_sch_nodup
  have Hsrc_ctx_disj : PartialMap.disjoint (Mod.fnsems (off ★ sch)) (Mod.fnsems ctx) := by
    intro fno hboth
    exact Hleft_ctx_disj fno ⟨by simpa [Hleft_dom fno] using hboth.1, hboth.2⟩
  have Hsrc_ctx_nodup : (Mod.scopes (off ★ sch) ++ Mod.scopes ctx).Nodup := by
    rw [mod_add_scopes_congr_left off on sch Hscopes_eq]
    exact Hleft_ctx_nodup
  have Hsrc : Mod.wf ((off ★ sch) ★ ctx) :=
    Mod.add_wf (off ★ sch) ctx Hsrc_left_wf Hctx_wf Hsrc_ctx_disj Hsrc_ctx_nodup
  change Mod.wf ((off ★ sch) ★ ctx)
  exact Hsrc

theorem helping_entry_none_gsim
    (ctx : Mod.t.{g+1} «Σ») (rt rs : GRAUR «Σ») (arg : Any.t.{g+1})
    (WF : Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (Hctx : PartialMap.get? (Mod.fnsems ctx) fname.entry = none) :
    @gsim.{g+1} (Any.t.{g+1}) (Any.t.{g+1}) (@retEq.{g+1}) smj_bot smj_bot
      (LMod.compile (Mod.to_lmod
        (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) rs) arg)
      (LMod.compile (Mod.to_lmod
        (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) rt) arg) := by
  have WFS := wf_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx WF
  have Hsrc_mod : PartialMap.get?
      (Mod.fnsems (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
      fname.entry = none := by
    rw [lookup_fnsems_None_l
      (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs)
      ctx fname.entry WFS]
    · exact Hctx
    · exact mod_src_entry_none (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
  have Hsrc_lmod : PartialMap.get?
      (LMod.fnsems (Mod.to_lmod
        (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) rs))
      fname.entry = none := by
    rw [Mod.to_lmod_fnsems, Hsrc_mod]
    rfl
  rw [compile_none_eq_triggerUB _ _ Hsrc_lmod]
  exact gsim_triggerUB_src smj_bot smj_bot _

theorem helping_entry_disabled_gsim
    (ctx : Mod.t.{g+1} «Σ») (rt rs : GRAUR «Σ») (arg : Any.t.{g+1})
    (WF : Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
    (Hctx : PartialMap.get? (Mod.fnsems ctx) fname.entry = some none) :
    @gsim.{g+1} (Any.t.{g+1}) (Any.t.{g+1}) (@retEq.{g+1}) smj_bot smj_bot
      (LMod.compile (Mod.to_lmod
        (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) rs) arg)
      (LMod.compile (Mod.to_lmod
        (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) rt) arg) := by
  have WFS := wf_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx WF
  have Hsrc_mod : PartialMap.get?
      (Mod.fnsems (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx))
      fname.entry = some none := by
    rw [lookup_fnsems_None_l
      (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs)
      ctx fname.entry WFS]
    · exact Hctx
    · exact mod_src_entry_none (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
  have Hsrc_lmod : PartialMap.get?
      (LMod.fnsems (Mod.to_lmod
        (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) rs))
      fname.entry = none := by
    rw [Mod.to_lmod_fnsems, Hsrc_mod]
    rfl
  rw [compile_none_eq_triggerUB _ _ Hsrc_lmod]
  exact gsim_triggerUB_src smj_bot smj_bot _

@[rocq_alias HelpingOnOff.prog_s_run]
theorem prog_s_run (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (Helping.run mn) =
        some (run_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let off : Mod.t.{g+1} «Σ» :=
    HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
  change Mod.wf ((off ★ sch) ★ ctx) at Hwf
  have Hleft_wf : Mod.wf (off ★ sch) := (Mod.add_wf_inv (off ★ sch) ctx Hwf).1
  have Hlookup_off :
      PartialMap.get? (Mod.fnsems off) (fname.funid (Helping.run mn)) =
        some (some (msk_scp (HelpingOff.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOff.run (Γ := Γ) (α := α) (β := β) jobs))) := by
    have hhelp_run :
        fname.funid (Helping.help mn) ≠ fname.funid (Helping.run mn) := by
      intro h
      injection h with h'
      have hlist := congrArg String.toList h'
      simp [Helping.help, Helping.run] at hlist
    simp [off, HelpingOff.t, HelpingOff.Mod, HelpingOff.fnsems, SMod.to_mod,
      Mod.fnsems, SMod.fnsems, SMod.fnsem_to_mod, PartialMap.get?,
      Std.ExtTreeMap.getElem?_map]
    refine ⟨none, HelpingOff.run (Γ := Γ) (α := α) (β := β) jobs, ?_, rfl⟩
    change PartialMap.get? (M := GMap fname)
        (PartialMap.insert
          (PartialMap.singleton (fname.funid (Helping.run mn))
            (some (msk_scp (HelpingOff.scopes mn) msk_true,
              (none, HelpingOff.run (Γ := Γ) (α := α) (β := β) jobs))))
          (fname.funid (Helping.help mn))
          (some (msk_scp (HelpingOff.scopes mn) msk_true,
            (none, HelpingOff.help (Γ := Γ) (α := α) (β := β)))))
        (fname.funid (Helping.run mn)) =
      some (some (msk_scp (HelpingOff.scopes mn) msk_true,
        (none, HelpingOff.run (Γ := Γ) (α := α) (β := β) jobs)))
    rw [Iris.Std.lookup_insert_ne hhelp_run, Iris.Std.lookup_singleton]
  have Hlookup_left :
      PartialMap.get? (Mod.fnsems (off ★ sch)) (fname.funid (Helping.run mn)) =
        some (some (msk_scp (HelpingOff.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOff.run (Γ := Γ) (α := α) (β := β) jobs))) :=
    lookup_fnsems_l off sch (fname.funid (Helping.run mn)) _ Hleft_wf Hlookup_off
  have Hlookup :
      PartialMap.get? (Mod.fnsems ((off ★ sch) ★ ctx)) (fname.funid (Helping.run mn)) =
        some (some (msk_scp (HelpingOff.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOff.run (Γ := Γ) (α := α) (β := β) jobs))) :=
    lookup_fnsems_l (off ★ sch) ctx (fname.funid (Helping.run mn)) _ Hwf Hlookup_left
  unfold prog_s run_s LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod ((off ★ sch) ★ ctx) rs))
      (fname.funid (Helping.run mn)) =
    some (fun x =>
      ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (HelpingOff.run (Γ := Γ) (α := α) (β := β) jobs x)))))
  rw [Mod.to_lmod_fnsems, Hlookup]
  rfl

@[rocq_alias HelpingOnOff.prog_t_run]
theorem prog_t_run (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (Helping.run mn) =
        some (run_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let on : Mod.t.{g+1} «Σ» :=
    HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
  change Mod.wf ((on ★ sch) ★ ctx) at Hwf
  have Hleft_wf : Mod.wf (on ★ sch) := (Mod.add_wf_inv (on ★ sch) ctx Hwf).1
  have Hlookup_on :
      PartialMap.get? (Mod.fnsems on) (fname.funid (Helping.run mn)) =
        some (some (msk_scp (HelpingOn.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs))) := by
    have hhelp_run :
        fname.funid (Helping.help mn) ≠ fname.funid (Helping.run mn) := by
      intro h
      injection h with h'
      have hlist := congrArg String.toList h'
      simp [Helping.help, Helping.run] at hlist
    simp [on, HelpingOn.t, HelpingOn.Mod, HelpingOn.fnsems, SMod.to_mod,
      Mod.fnsems, SMod.fnsems, SMod.fnsem_to_mod, PartialMap.get?,
      Std.ExtTreeMap.getElem?_map]
    refine ⟨none, HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs, ?_, rfl⟩
    change PartialMap.get? (M := GMap fname)
        (PartialMap.insert
          (PartialMap.singleton (fname.funid (Helping.run mn))
            (some (msk_scp (HelpingOn.scopes mn) msk_true,
              (none, HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs))))
          (fname.funid (Helping.help mn))
          (some (msk_scp (HelpingOn.scopes mn) msk_true,
            (none, HelpingOn.help (Γ := Γ) (α := α) (β := β) mn jobs))))
        (fname.funid (Helping.run mn)) =
      some (some (msk_scp (HelpingOn.scopes mn) msk_true,
        (none, HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs)))
    rw [Iris.Std.lookup_insert_ne hhelp_run, Iris.Std.lookup_singleton]
  have Hlookup_left :
      PartialMap.get? (Mod.fnsems (on ★ sch)) (fname.funid (Helping.run mn)) =
        some (some (msk_scp (HelpingOn.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs))) :=
    lookup_fnsems_l on sch (fname.funid (Helping.run mn)) _ Hleft_wf Hlookup_on
  have Hlookup :
      PartialMap.get? (Mod.fnsems ((on ★ sch) ★ ctx)) (fname.funid (Helping.run mn)) =
        some (some (msk_scp (HelpingOn.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs))) :=
    lookup_fnsems_l (on ★ sch) ctx (fname.funid (Helping.run mn)) _ Hwf Hlookup_left
  unfold prog_t run_t LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod ((on ★ sch) ★ ctx) rs))
      (fname.funid (Helping.run mn)) =
    some (fun x =>
      ⇓cris (⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs x)))))
  rw [Mod.to_lmod_fnsems, Hlookup]
  rfl

@[rocq_alias HelpingOnOff.prog_s_help]
theorem prog_s_help (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (Helping.help mn) =
        some (help_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let off : Mod.t.{g+1} «Σ» :=
    HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
  change Mod.wf ((off ★ sch) ★ ctx) at Hwf
  have Hleft_wf : Mod.wf (off ★ sch) := (Mod.add_wf_inv (off ★ sch) ctx Hwf).1
  have Hlookup_off :
      PartialMap.get? (Mod.fnsems off) (fname.funid (Helping.help mn)) =
        some (some (msk_scp (HelpingOff.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOff.help (Γ := Γ) (α := α) (β := β)))) := by
    simp [off, HelpingOff.t, HelpingOff.Mod, HelpingOff.fnsems, SMod.to_mod,
      Mod.fnsems, SMod.fnsems, SMod.fnsem_to_mod, PartialMap.get?,
      Std.ExtTreeMap.getElem?_map]
    refine ⟨none, HelpingOff.help (Γ := Γ) (α := α) (β := β), ?_, rfl⟩
    change PartialMap.get? (M := GMap fname)
        (PartialMap.insert
          (PartialMap.singleton (fname.funid (Helping.run mn))
            (some (msk_scp (HelpingOff.scopes mn) msk_true,
              (none, HelpingOff.run (Γ := Γ) (α := α) (β := β) jobs))))
          (fname.funid (Helping.help mn))
          (some (msk_scp (HelpingOff.scopes mn) msk_true,
            (none, HelpingOff.help (Γ := Γ) (α := α) (β := β)))))
        (fname.funid (Helping.help mn)) =
      some (some (msk_scp (HelpingOff.scopes mn) msk_true,
        (none, HelpingOff.help (Γ := Γ) (α := α) (β := β))))
    rw [Iris.Std.lookup_insert]
  have Hlookup_left :
      PartialMap.get? (Mod.fnsems (off ★ sch)) (fname.funid (Helping.help mn)) =
        some (some (msk_scp (HelpingOff.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOff.help (Γ := Γ) (α := α) (β := β)))) :=
    lookup_fnsems_l off sch (fname.funid (Helping.help mn)) _ Hleft_wf Hlookup_off
  have Hlookup :
      PartialMap.get? (Mod.fnsems ((off ★ sch) ★ ctx)) (fname.funid (Helping.help mn)) =
        some (some (msk_scp (HelpingOff.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOff.help (Γ := Γ) (α := α) (β := β)))) :=
    lookup_fnsems_l (off ★ sch) ctx (fname.funid (Helping.help mn)) _ Hwf Hlookup_left
  unfold prog_s help_s LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod ((off ★ sch) ★ ctx) rs))
      (fname.funid (Helping.help mn)) =
    some (fun x =>
      ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (HelpingOff.help (Γ := Γ) (α := α) (β := β) x)))))
  rw [Mod.to_lmod_fnsems, Hlookup]
  rfl

@[rocq_alias HelpingOnOff.prog_t_help]
theorem prog_t_help (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (Helping.help mn) =
        some (help_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let on : Mod.t.{g+1} «Σ» :=
    HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
  change Mod.wf ((on ★ sch) ★ ctx) at Hwf
  have Hleft_wf : Mod.wf (on ★ sch) := (Mod.add_wf_inv (on ★ sch) ctx Hwf).1
  have Hlookup_on :
      PartialMap.get? (Mod.fnsems on) (fname.funid (Helping.help mn)) =
        some (some (msk_scp (HelpingOn.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOn.help (Γ := Γ) (α := α) (β := β) mn jobs))) := by
    simp [on, HelpingOn.t, HelpingOn.Mod, HelpingOn.fnsems, SMod.to_mod,
      Mod.fnsems, SMod.fnsems, SMod.fnsem_to_mod, PartialMap.get?,
      Std.ExtTreeMap.getElem?_map]
    refine ⟨none, HelpingOn.help (Γ := Γ) (α := α) (β := β) mn jobs, ?_, rfl⟩
    change PartialMap.get? (M := GMap fname)
        (PartialMap.insert
          (PartialMap.singleton (fname.funid (Helping.run mn))
            (some (msk_scp (HelpingOn.scopes mn) msk_true,
              (none, HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs))))
          (fname.funid (Helping.help mn))
          (some (msk_scp (HelpingOn.scopes mn) msk_true,
            (none, HelpingOn.help (Γ := Γ) (α := α) (β := β) mn jobs))))
        (fname.funid (Helping.help mn)) =
      some (some (msk_scp (HelpingOn.scopes mn) msk_true,
        (none, HelpingOn.help (Γ := Γ) (α := α) (β := β) mn jobs)))
    rw [Iris.Std.lookup_insert]
  have Hlookup_left :
      PartialMap.get? (Mod.fnsems (on ★ sch)) (fname.funid (Helping.help mn)) =
        some (some (msk_scp (HelpingOn.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOn.help (Γ := Γ) (α := α) (β := β) mn jobs))) :=
    lookup_fnsems_l on sch (fname.funid (Helping.help mn)) _ Hleft_wf Hlookup_on
  have Hlookup :
      PartialMap.get? (Mod.fnsems ((on ★ sch) ★ ctx)) (fname.funid (Helping.help mn)) =
        some (some (msk_scp (HelpingOn.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, HelpingOn.help (Γ := Γ) (α := α) (β := β) mn jobs))) :=
    lookup_fnsems_l (on ★ sch) ctx (fname.funid (Helping.help mn)) _ Hwf Hlookup_left
  unfold prog_t help_t LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod ((on ★ sch) ★ ctx) rs))
      (fname.funid (Helping.help mn)) =
    some (fun x =>
      ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (HelpingOn.help (Γ := Γ) (α := α) (β := β) mn jobs x)))))
  rw [Mod.to_lmod_fnsems, Hlookup]
  simp [HelpingOn.scopes, HelpingOff.scopes]
  funext x
  rfl

@[rocq_alias HelpingOnOff.prog_s_yield]
theorem prog_s_yield (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (fn_name SchHdr.yield.{g}) =
        some (yield (Γ := Γ) (α := α) (β := β) (τ := τ) msk) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let off : Mod.t.{g+1} «Σ» :=
    HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
  change Mod.wf ((off ★ sch) ★ ctx) at Hwf
  have Hleft_wf : Mod.wf (off ★ sch) := (Mod.add_wf_inv (off ★ sch) ctx Hwf).1
  have Hlookup_sch := sch_yield_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) msk
  have Hlookup_left :
      PartialMap.get? (Mod.fnsems (off ★ sch)) (fname.funid (fn_name SchHdr.yield.{g})) =
        some (some (CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
              (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))) :=
    lookup_fnsems_r off sch (fname.funid (fn_name SchHdr.yield.{g})) _ Hleft_wf Hlookup_sch
  have Hlookup :
      PartialMap.get? (Mod.fnsems ((off ★ sch) ★ ctx)) (fname.funid (fn_name SchHdr.yield.{g})) =
        some (some (CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
              (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))) :=
    lookup_fnsems_l (off ★ sch) ctx (fname.funid (fn_name SchHdr.yield.{g})) _ Hwf Hlookup_left
  unfold prog_s yield LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod ((off ★ sch) ★ ctx) rs))
      (fname.funid (fn_name SchHdr.yield.{g})) =
    some (fun x =>
      ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
        (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
            (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) x)))))
  rw [Mod.to_lmod_fnsems, Hlookup]
  rfl

@[rocq_alias HelpingOnOff.prog_t_yield]
theorem prog_t_yield (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (fn_name SchHdr.yield.{g}) =
        some (yield (Γ := Γ) (α := α) (β := β) (τ := τ) msk) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let on : Mod.t.{g+1} «Σ» :=
    HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
  change Mod.wf ((on ★ sch) ★ ctx) at Hwf
  have Hleft_wf : Mod.wf (on ★ sch) := (Mod.add_wf_inv (on ★ sch) ctx Hwf).1
  have Hlookup_sch := sch_yield_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) msk
  have Hlookup_left :
      PartialMap.get? (Mod.fnsems (on ★ sch)) (fname.funid (fn_name SchHdr.yield.{g})) =
        some (some (CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
              (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))) :=
    lookup_fnsems_r on sch (fname.funid (fn_name SchHdr.yield.{g})) _ Hleft_wf Hlookup_sch
  have Hlookup :
      PartialMap.get? (Mod.fnsems ((on ★ sch) ★ ctx)) (fname.funid (fn_name SchHdr.yield.{g})) =
        some (some (CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
              (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))) :=
    lookup_fnsems_l (on ★ sch) ctx (fname.funid (fn_name SchHdr.yield.{g})) _ Hwf Hlookup_left
  unfold prog_t yield LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod ((on ★ sch) ★ ctx) rs))
      (fname.funid (fn_name SchHdr.yield.{g})) =
    some (fun x =>
      ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
        (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
            (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) x)))))
  rw [Mod.to_lmod_fnsems, Hlookup]
  rfl

theorem prog_s_sch_of_lookup
    (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») (fn : String)
    (kb : mod_fnsem.{g+1} «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
    PartialMap.get? (Mod.fnsems
      (CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
        (fname.funid fn) = some (some kb) →
      prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs fn =
        some (ModTr.trans_fnsem (SB.sandbox_body kb)) := by
  intro Hwf Hsch
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let off : Mod.t.{g+1} «Σ» :=
    HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
  change Mod.wf ((off ★ sch) ★ ctx) at Hwf
  change PartialMap.get? (Mod.fnsems sch) (fname.funid fn) = some (some kb) at Hsch
  have Hleft_wf : Mod.wf (off ★ sch) := (Mod.add_wf_inv (off ★ sch) ctx Hwf).1
  have Hlookup_left :
      PartialMap.get? (Mod.fnsems (off ★ sch)) (fname.funid fn) = some (some kb) :=
    lookup_fnsems_r off sch (fname.funid fn) _ Hleft_wf Hsch
  have Hlookup :
      PartialMap.get? (Mod.fnsems ((off ★ sch) ★ ctx)) (fname.funid fn) = some (some kb) :=
    lookup_fnsems_l (off ★ sch) ctx (fname.funid fn) _ Hwf Hlookup_left
  unfold prog_s LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod ((off ★ sch) ★ ctx) rs)) (fname.funid fn) =
    some (ModTr.trans_fnsem (SB.sandbox_body kb))
  rw [Mod.to_lmod_fnsems, Hlookup]
  rfl

theorem prog_t_sch_of_lookup
    (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») (fn : String)
    (kb : mod_fnsem.{g+1} «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
    PartialMap.get? (Mod.fnsems
      (CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))
        (fname.funid fn) = some (some kb) →
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs fn =
        some (ModTr.trans_fnsem (SB.sandbox_body kb)) := by
  intro Hwf Hsch
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let on : Mod.t.{g+1} «Σ» :=
    HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
  change Mod.wf ((on ★ sch) ★ ctx) at Hwf
  change PartialMap.get? (Mod.fnsems sch) (fname.funid fn) = some (some kb) at Hsch
  have Hleft_wf : Mod.wf (on ★ sch) := (Mod.add_wf_inv (on ★ sch) ctx Hwf).1
  have Hlookup_left :
      PartialMap.get? (Mod.fnsems (on ★ sch)) (fname.funid fn) = some (some kb) :=
    lookup_fnsems_r on sch (fname.funid fn) _ Hleft_wf Hsch
  have Hlookup :
      PartialMap.get? (Mod.fnsems ((on ★ sch) ★ ctx)) (fname.funid fn) = some (some kb) :=
    lookup_fnsems_l (on ★ sch) ctx (fname.funid fn) _ Hwf Hlookup_left
  unfold prog_t LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod ((on ★ sch) ★ ctx) rs)) (fname.funid fn) =
    some (ModTr.trans_fnsem (SB.sandbox_body kb))
  rw [Mod.to_lmod_fnsems, Hlookup]
  rfl

@[rocq_alias HelpingOnOff.prog_s_inner_spawn]
theorem prog_s_inner_spawn (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (fn_name SchHdr._spawn.{g}) =
        some (inner_spawn (Γ := Γ) (α := α) (β := β) (τ := τ) msk) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simpa [inner_spawn, ModTr.trans_fnsem, SB.sandbox_body, SModTr.trans_fnsem,
    SModTr.HoareFun] using!
    prog_s_sch_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
      ctx rs (fn_name SchHdr._spawn.{g}) _ Hwf
      (sch_inner_spawn_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) msk)

@[rocq_alias HelpingOnOff.prog_t_inner_spawn]
theorem prog_t_inner_spawn (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (fn_name SchHdr._spawn.{g}) =
        some (inner_spawn (Γ := Γ) (α := α) (β := β) (τ := τ) msk) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simpa [inner_spawn, ModTr.trans_fnsem, SB.sandbox_body, SModTr.trans_fnsem,
    SModTr.HoareFun] using!
    prog_t_sch_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
      ctx rs (fn_name SchHdr._spawn.{g}) _ Hwf
      (sch_inner_spawn_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) msk)

@[rocq_alias HelpingOnOff.prog_s_spawn]
theorem prog_s_spawn (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (fn_name SchHdr.spawn.{g}) =
        some (spawn (Γ := Γ) (α := α) (β := β) (τ := τ) msk) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simpa [spawn, ModTr.trans_fnsem, SB.sandbox_body, SModTr.trans_fnsem,
    SModTr.HoareFun] using!
    prog_s_sch_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
      ctx rs (fn_name SchHdr.spawn.{g}) _ Hwf
      (sch_spawn_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) msk)

@[rocq_alias HelpingOnOff.prog_t_spawn]
theorem prog_t_spawn (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (fn_name SchHdr.spawn.{g}) =
        some (spawn (Γ := Γ) (α := α) (β := β) (τ := τ) msk) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simpa [spawn, ModTr.trans_fnsem, SB.sandbox_body, SModTr.trans_fnsem,
    SModTr.HoareFun] using!
    prog_t_sch_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
      ctx rs (fn_name SchHdr.spawn.{g}) _ Hwf
      (sch_spawn_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) msk)

@[rocq_alias HelpingOnOff.prog_s_join]
theorem prog_s_join (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (fn_name SchHdr.join.{g}) =
        some (join (Γ := Γ) (α := α) (β := β) (τ := τ) msk) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simpa [join, ModTr.trans_fnsem, SB.sandbox_body, SModTr.trans_fnsem,
    SModTr.HoareFun] using!
    prog_s_sch_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
      ctx rs (fn_name SchHdr.join.{g}) _ Hwf
      (sch_join_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) msk)

@[rocq_alias HelpingOnOff.prog_t_join]
theorem prog_t_join (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs
        (fn_name SchHdr.join.{g}) =
        some (join (Γ := Γ) (α := α) (β := β) (τ := τ) msk) := by
  intro Hwf
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  simpa [join, ModTr.trans_fnsem, SB.sandbox_body, SModTr.trans_fnsem,
    SModTr.HoareFun] using!
    prog_t_sch_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs
      ctx rs (fn_name SchHdr.join.{g}) _ Hwf
      (sch_join_lookup (Γ := Γ) (α := α) (β := β) (τ := τ) msk)

theorem mem_scopes_add_left
    {m1 m2 : Mod.t.{g+1} «Σ»} {scp : String} :
    scp ∈ Mod.scopes m1 → scp ∈ Mod.scopes (m1 ★ m2) := by
  intro h
  have hinner : scp ∈ merge_sort Iris.Std.String.le (Mod.scopes m1 ++ Mod.scopes m2) :=
    (List.Perm.mem_iff
        (merge_sort_Permutation Iris.Std.String.le
          (Mod.scopes m1 ++ Mod.scopes m2))).mpr
      (List.mem_append_left _ h)
  unfold Mod.scopes Mod.add
  exact hinner

theorem mem_scopes_add_right
    {m1 m2 : Mod.t.{g+1} «Σ»} {scp : String} :
    scp ∈ Mod.scopes m2 → scp ∈ Mod.scopes (m1 ★ m2) := by
  intro h
  have hinner : scp ∈ merge_sort Iris.Std.String.le (Mod.scopes m1 ++ Mod.scopes m2) :=
    (List.Perm.mem_iff
        (merge_sort_Permutation Iris.Std.String.le
          (Mod.scopes m1 ++ Mod.scopes m2))).mpr
      (List.mem_append_right _ h)
  unfold Mod.scopes Mod.add
  exact hinner

theorem dom_helping_on (fno : fname) :
    fno ∈ FinMapDom.dom (Mod.fnsems
      (HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs)) ↔
      fno = fname.funid (Helping.run mn) ∨ fno = fname.funid (Helping.help mn) := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  change (PartialMap.get? (Mod.fnsems
    (HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs)) fno).isSome ↔
      fno = fname.funid (Helping.run mn) ∨ fno = fname.funid (Helping.help mn)
  simp only [HelpingOn.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, HelpingOn.Mod]
  rw [isSome_get?_extTreeMap_map]
  unfold HelpingOn.fnsems
  by_cases hhelp : fname.funid (Helping.help mn) = fno
  · subst fno
    rw [Iris.Std.lookup_insert]
    simp
  · rw [Iris.Std.lookup_insert_ne hhelp]
    by_cases hrun : fname.funid (Helping.run mn) = fno
    · subst fno
      rw [Iris.Std.lookup_singleton]
      simp
    · rw [Iris.Std.lookup_singleton_ne hrun]
      constructor
      · intro h
        cases h
      · intro h
        rcases h with h | h
        · exact False.elim (hrun h.symm)
        · exact False.elim (hhelp h.symm)

theorem dom_helping_off (fno : fname) :
    fno ∈ FinMapDom.dom (Mod.fnsems
      (HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs)) ↔
      fno = fname.funid (Helping.run mn) ∨ fno = fname.funid (Helping.help mn) := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  change (PartialMap.get? (Mod.fnsems
    (HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs)) fno).isSome ↔
      fno = fname.funid (Helping.run mn) ∨ fno = fname.funid (Helping.help mn)
  simp only [HelpingOff.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, HelpingOff.Mod]
  rw [isSome_get?_extTreeMap_map]
  unfold HelpingOff.fnsems
  by_cases hhelp : fname.funid (Helping.help mn) = fno
  · subst fno
    rw [Iris.Std.lookup_insert]
    simp
  · rw [Iris.Std.lookup_insert_ne hhelp]
    by_cases hrun : fname.funid (Helping.run mn) = fno
    · subst fno
      rw [Iris.Std.lookup_singleton]
      simp
    · rw [Iris.Std.lookup_singleton_ne hrun]
      constructor
      · intro h
        cases h
      · intro h
        rcases h with h | h
        · exact False.elim (hrun h.symm)
        · exact False.elim (hhelp h.symm)

theorem dom_sch (fno : fname) :
    fno ∈ FinMapDom.dom (Mod.fnsems
      (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ↔
      fno = fname.funid (fn_name SchHdr._spawn.{g}) ∨
      fno = fname.funid (fn_name SchHdr.spawn.{g}) ∨
      fno = fname.funid (fn_name SchHdr.yield.{g}) ∨
      fno = fname.funid (fn_name SchHdr.join.{g}) := by
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  change (PartialMap.get? (Mod.fnsems
    (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) fno).isSome ↔
      fno = fname.funid (fn_name SchHdr._spawn.{g}) ∨
      fno = fname.funid (fn_name SchHdr.spawn.{g}) ∨
      fno = fname.funid (fn_name SchHdr.yield.{g}) ∨
      fno = fname.funid (fn_name SchHdr.join.{g})
  simp only [SchI.t, SchI.smod, SMod.to_mod, Mod.fnsems, SMod.fnsems]
  rw [isSome_get?_extTreeMap_map]
  unfold SchI.fnsems
  by_cases hjoin : fname.funid (fn_name SchHdr.join.{g}) = fno
  · subst fno
    rw [Iris.Std.lookup_insert]
    simp
  · rw [Iris.Std.lookup_insert_ne hjoin]
    by_cases hyield : fname.funid (fn_name SchHdr.yield.{g}) = fno
    · subst fno
      rw [Iris.Std.lookup_insert]
      simp
    · rw [Iris.Std.lookup_insert_ne hyield]
      by_cases hspawn : fname.funid (fn_name SchHdr.spawn.{g}) = fno
      · subst fno
        rw [Iris.Std.lookup_insert]
        simp
      · rw [Iris.Std.lookup_insert_ne hspawn]
        by_cases hinner : fname.funid (fn_name SchHdr._spawn.{g}) = fno
        · subst fno
          rw [Iris.Std.lookup_singleton]
          simp
        · rw [Iris.Std.lookup_singleton_ne hinner]
          constructor
          · intro h
            cases h
          · intro h
            rcases h with h | h | h | h
            · exact False.elim (hinner h.symm)
            · exact False.elim (hspawn h.symm)
            · exact False.elim (hyield h.symm)
            · exact False.elim (hjoin h.symm)

theorem prog_s_of_lookup (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ»)
    (fn : String) (lk : Option (Option (mod_fnsem.{g+1} «Σ»))) :
    PartialMap.get? (Mod.fnsems
      ((HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs ★
        CFilter.filter msk
          (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ★ ctx))
        (fname.funid fn) = lk →
      prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs fn =
        lk.bind (fun kb => Option.map (fun kb => ModTr.trans_fnsem (SB.sandbox_body kb)) kb) := by
  intro Hlookup
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  unfold prog_s LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod
        ((HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs ★
          CFilter.filter msk
            (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ★ ctx) rs))
      (fname.funid fn) =
        lk.bind (fun kb => Option.map (fun kb => ModTr.trans_fnsem (SB.sandbox_body kb)) kb)
  rw [Mod.to_lmod_fnsems, Hlookup]
  cases lk with
  | none => rfl
  | some kb =>
      cases kb <;> rfl

theorem prog_t_of_lookup (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ»)
    (fn : String) (lk : Option (Option (mod_fnsem.{g+1} «Σ»))) :
    PartialMap.get? (Mod.fnsems
      ((HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs ★
        CFilter.filter msk
          (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ★ ctx))
        (fname.funid fn) = lk →
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs fn =
        lk.bind (fun kb => Option.map (fun kb => ModTr.trans_fnsem (SB.sandbox_body kb)) kb) := by
  intro Hlookup
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  unfold prog_t LMod.prog
  change PartialMap.get?
      (LMod.fnsems (Mod.to_lmod
        ((HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs ★
          CFilter.filter msk
            (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ★ ctx) rs))
      (fname.funid fn) =
        lk.bind (fun kb => Option.map (fun kb => ModTr.trans_fnsem (SB.sandbox_body kb)) kb)
  rw [Mod.to_lmod_fnsems, Hlookup]
  cases lk with
  | none => rfl
  | some kb =>
      cases kb <;> rfl

@[rocq_alias HelpingOnOff.prog_s_prog_t]
theorem prog_s_prog_t (fn : String) (ctx : Mod.t.{g+1} «Σ»)
    (rs_s rs_t : GRAUR «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
    (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s fn = none ∧
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t fn = none) ∨
    ((fn = Helping.run mn ∧
        prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s fn =
          some (run_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs) ∧
        prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t fn =
          some (run_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs)) ∨
      (fn = Helping.help mn ∧
        prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s fn =
          some (help_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn) ∧
        prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t fn =
          some (help_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs))) ∨
    (fname.funid fn ∈ FinMapDom.dom (Mod.fnsems
        (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ∧
      (∃ bd : mod_fnsem.{g+1} «Σ»,
        prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s fn =
          some (ModTr.trans_fnsem (SB.sandbox_body
            (CFilter.filter_fnsem msk bd)))) ∧
      prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t fn =
        prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s fn) ∨
    (fname.funid fn ∈ FinMapDom.dom (Mod.fnsems ctx) ∧
      (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t fn =
        prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s fn) ∧
      (∃ (msk' : emask.{g+1} «Σ») (bd : fbody.{g+1} «Σ»),
        prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s fn =
          some (ModTr.trans_fnsem (SB.sandbox_body (msk', bd))) ∧
        msk_ctx mn msk')) := by
  intro HwfT
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let on : Mod.t.{g+1} «Σ» :=
    HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs
  let off : Mod.t.{g+1} «Σ» :=
    HelpingOff.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch0 : Mod.t.{g+1} «Σ» :=
    SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk sch0
  have HwfS : Mod.wf ((off ★ sch) ★ ctx) := by
    simpa [off, on, sch, sch0, mod_src, mod_tgt] using
      wf_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx HwfT
  change Mod.wf ((on ★ sch) ★ ctx) at HwfT
  by_cases Hrun : fn = Helping.run mn
  · subst fn
    right
    left
    left
    exact ⟨rfl,
      prog_s_run (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s HwfS,
      prog_t_run (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t HwfT⟩
  by_cases Hhelp : fn = Helping.help mn
  · subst fn
    right
    left
    right
    exact ⟨rfl,
      prog_s_help (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s HwfS,
      prog_t_help (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t HwfT⟩
  have Hon_none :
      PartialMap.get? (Mod.fnsems on) (fname.funid fn) = none := by
    apply Iris.Std.not_elem_of_dom_1
    intro hdom
    have hc :
        fname.funid fn = fname.funid (Helping.run mn) ∨
          fname.funid fn = fname.funid (Helping.help mn) := by
      simpa [on] using
        (dom_helping_on (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
          (fname.funid fn)).mp hdom
    rcases hc with hc | hc
    · injection hc with hfn
      exact Hrun hfn
    · injection hc with hfn
      exact Hhelp hfn
  have Hoff_none :
      PartialMap.get? (Mod.fnsems off) (fname.funid fn) = none := by
    apply Iris.Std.not_elem_of_dom_1
    intro hdom
    have hc :
        fname.funid fn = fname.funid (Helping.run mn) ∨
          fname.funid fn = fname.funid (Helping.help mn) := by
      simpa [off] using
        (dom_helping_off (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
          (fname.funid fn)).mp hdom
    rcases hc with hc | hc
    · injection hc with hfn
      exact Hrun hfn
    · injection hc with hfn
      exact Hhelp hfn
  have HouterT := Mod.add_wf_inv (on ★ sch) ctx HwfT
  have HleftT : Mod.wf (on ★ sch) := HouterT.1
  have Hctx_wf : Mod.wf ctx := HouterT.2.1
  have Hleft_ctx_nodup : (Mod.scopes (on ★ sch) ++ Mod.scopes ctx).Nodup :=
    HouterT.2.2.2
  have HinnerT := Mod.add_wf_inv on sch HleftT
  have Hsch_wf : Mod.wf sch := HinnerT.2.1
  have HouterS := Mod.add_wf_inv (off ★ sch) ctx HwfS
  have HleftS : Mod.wf (off ★ sch) := HouterS.1
  cases Hsch0 : PartialMap.get? (Mod.fnsems sch0) (fname.funid fn) with
  | some opt =>
      cases opt with
      | none =>
          have Hsch0' : (Mod.fnsems sch0)[fname.funid fn]? = some none := by
            simpa [PartialMap.get?] using Hsch0
          have Hsch_bad : PartialMap.get? (Mod.fnsems sch) (fname.funid fn) = some none := by
            change PartialMap.get? (Mod.fnsems (CFilter.filter msk sch0)) (fname.funid fn) =
              some none
            simp [sch0, CFilter.filter, Mod.fnsems, PartialMap.get?,
              Std.ExtTreeMap.getElem?_map, Hsch0']
          have Hwf_bad := Hsch_wf.wf_fns (fname.funid fn) none Hsch_bad
          simp at Hwf_bad
      | some bd =>
          have Hsch0' : (Mod.fnsems sch0)[fname.funid fn]? = some (some bd) := by
            simpa [PartialMap.get?] using Hsch0
          have Hsch :
              PartialMap.get? (Mod.fnsems sch) (fname.funid fn) =
                some (some (CFilter.filter_fnsem msk bd)) := by
            change PartialMap.get? (Mod.fnsems (CFilter.filter msk sch0)) (fname.funid fn) =
              some (some (CFilter.filter_fnsem msk bd))
            simp [sch0, CFilter.filter, Mod.fnsems, PartialMap.get?,
              Std.ExtTreeMap.getElem?_map, Hsch0']
          have HleftS_lookup :
              PartialMap.get? (Mod.fnsems (off ★ sch)) (fname.funid fn) =
                some (some (CFilter.filter_fnsem msk bd)) :=
            lookup_fnsems_r off sch (fname.funid fn) _ HleftS Hsch
          have Hsrc_lookup :
              PartialMap.get? (Mod.fnsems ((off ★ sch) ★ ctx)) (fname.funid fn) =
                some (some (CFilter.filter_fnsem msk bd)) :=
            lookup_fnsems_l (off ★ sch) ctx (fname.funid fn) _ HwfS HleftS_lookup
          have HleftT_lookup :
              PartialMap.get? (Mod.fnsems (on ★ sch)) (fname.funid fn) =
                some (some (CFilter.filter_fnsem msk bd)) :=
            lookup_fnsems_r on sch (fname.funid fn) _ HleftT Hsch
          have Htgt_lookup :
              PartialMap.get? (Mod.fnsems ((on ★ sch) ★ ctx)) (fname.funid fn) =
                some (some (CFilter.filter_fnsem msk bd)) :=
            lookup_fnsems_l (on ★ sch) ctx (fname.funid fn) _ HwfT HleftT_lookup
          have Hps := prog_s_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_s fn (some (some (CFilter.filter_fnsem msk bd))) Hsrc_lookup
          have Hpt := prog_t_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_t fn (some (some (CFilter.filter_fnsem msk bd))) Htgt_lookup
          right
          right
          left
          refine ⟨?_, ?_, ?_⟩
          · exact Iris.Std.elem_of_dom_2 Hsch0
          · exact ⟨bd, by simpa using Hps⟩
          · rw [Hpt, Hps]
  | none =>
      have Hsch0' : (Mod.fnsems sch0)[fname.funid fn]? = none := by
        simpa [PartialMap.get?] using Hsch0
      have Hsch_none : PartialMap.get? (Mod.fnsems sch) (fname.funid fn) = none := by
        change PartialMap.get? (Mod.fnsems (CFilter.filter msk sch0)) (fname.funid fn) = none
        simp [sch0, CFilter.filter, Mod.fnsems, PartialMap.get?,
          Std.ExtTreeMap.getElem?_map, Hsch0']
      cases Hctx : PartialMap.get? (Mod.fnsems ctx) (fname.funid fn) with
      | none =>
          have HleftS_none :
              PartialMap.get? (Mod.fnsems (off ★ sch)) (fname.funid fn) = none :=
            lookup_fnsems_None off sch (fname.funid fn) Hoff_none Hsch_none
          have Hsrc_none :
              PartialMap.get? (Mod.fnsems ((off ★ sch) ★ ctx)) (fname.funid fn) = none :=
            lookup_fnsems_None (off ★ sch) ctx (fname.funid fn) HleftS_none Hctx
          have HleftT_none :
              PartialMap.get? (Mod.fnsems (on ★ sch)) (fname.funid fn) = none :=
            lookup_fnsems_None on sch (fname.funid fn) Hon_none Hsch_none
          have Htgt_none :
              PartialMap.get? (Mod.fnsems ((on ★ sch) ★ ctx)) (fname.funid fn) = none :=
            lookup_fnsems_None (on ★ sch) ctx (fname.funid fn) HleftT_none Hctx
          have Hps := prog_s_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_s fn none Hsrc_none
          have Hpt := prog_t_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_t fn none Htgt_none
          left
          exact ⟨by simpa using Hps, by simpa using Hpt⟩
      | some opt =>
          cases opt with
          | none =>
              have Hwf_bad := Hctx_wf.wf_fns (fname.funid fn) none Hctx
              simp at Hwf_bad
          | some bd =>
              rcases bd with ⟨msk', bd⟩
              have HleftS_none :
                  PartialMap.get? (Mod.fnsems (off ★ sch)) (fname.funid fn) = none :=
                lookup_fnsems_None off sch (fname.funid fn) Hoff_none Hsch_none
              have Hsrc_lookup :
                  PartialMap.get? (Mod.fnsems ((off ★ sch) ★ ctx)) (fname.funid fn) =
                    some (some (msk', bd)) :=
                lookup_fnsems_l2 (off ★ sch) ctx (fname.funid fn) _ HleftS_none Hctx
              have HleftT_none :
                  PartialMap.get? (Mod.fnsems (on ★ sch)) (fname.funid fn) = none :=
                lookup_fnsems_None on sch (fname.funid fn) Hon_none Hsch_none
              have Htgt_lookup :
                  PartialMap.get? (Mod.fnsems ((on ★ sch) ★ ctx)) (fname.funid fn) =
                    some (some (msk', bd)) :=
                lookup_fnsems_l2 (on ★ sch) ctx (fname.funid fn) _ HleftT_none Hctx
              have Hps := prog_s_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ)
                mn msk jobs ctx rs_s fn (some (some (msk', bd))) Hsrc_lookup
              have Hpt := prog_t_of_lookup (Γ := Γ) (α := α) (β := β) (τ := τ)
                mn msk jobs ctx rs_t fn (some (some (msk', bd))) Htgt_lookup
              right
              right
              right
              refine ⟨?_, ?_, ?_⟩
              · exact Iris.Std.elem_of_dom_2 Hctx
              · rw [Hpt, Hps]
              · refine ⟨msk', bd, by simpa using Hps, ?_⟩
                have Hctx_omap :
                    PartialMap.get? (omap_id (Mod.fnsems ctx)) (fname.funid fn) =
                      some (msk', bd) := by
                  rw [lookup_omap_id, Hctx]
                  rfl
                have Hscope := Mod.well_scoped_fns ctx (fname.funid fn) (msk', bd) Hctx_omap
                have Hdisj := (List.nodup_append.mp Hleft_ctx_nodup).2.2
                constructor
                · intro k Hmask Hmem
                  have HctxScope : k.scope ∈ Mod.scopes ctx := Hscope.2 k Hmask
                  have HleftScope : k.scope ∈ Mod.scopes (on ★ sch) := by
                    rcases List.mem_append.mp Hmem with HschMem | HonMem
                    · apply mem_scopes_add_right (m1 := on) (m2 := sch)
                      simpa [sch, sch0, CFilter.filter, SchI.t, SMod.to_mod,
                        Mod.scopes, SMod.scopes, SchI.smod] using HschMem
                    · apply mem_scopes_add_left (m1 := on) (m2 := sch)
                      simpa [on, HelpingOn.t, SMod.to_mod, Mod.scopes, SMod.scopes,
                        HelpingOn.Mod, HelpingOn.scopes] using HonMem
                  exact (Hdisj k.scope HleftScope k.scope HctxScope) rfl
                · intro k v Hmask Hmem
                  have HctxScope : k.scope ∈ Mod.scopes ctx := Hscope.1 k v Hmask
                  have HleftScope : k.scope ∈ Mod.scopes (on ★ sch) := by
                    rcases List.mem_append.mp Hmem with HschMem | HonMem
                    · apply mem_scopes_add_right (m1 := on) (m2 := sch)
                      simpa [sch, sch0, CFilter.filter, SchI.t, SMod.to_mod,
                        Mod.scopes, SMod.scopes, SchI.smod] using HschMem
                    · apply mem_scopes_add_left (m1 := on) (m2 := sch)
                      simpa [on, HelpingOn.t, SMod.to_mod, Mod.scopes, SMod.scopes,
                        HelpingOn.Mod, HelpingOn.scopes] using HonMem
                  exact (Hdisj k.scope HleftScope k.scope HctxScope) rfl

@[rocq_alias HelpingOnOff.inner_spawn_pend]
def inner_spawn_pend (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
    (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
      (arg' <- unwrapU (E := crisE.{g+1} «Σ») (X := SAny.t.{g})
          (Any.downcast (T := SAny.t.{g}) arg) ;;
        ths <- cgetU (E := crisE.{g+1} «Σ») (T := thpool.{g}) SchI.v_ths ;;
        tid <- cgetU (E := crisE.{g+1} «Σ») (T := SchNat.{g}) SchI.v_tid ;;
        r <- match ths[tid.down]? with
          | some (stid, _) =>
              cput (E := crisE.{g+1} «Σ») SchI.v_ths
                (ths.set tid.down (stid, some arg')) ;;;
              Sch.terminate (E := crisE.{g+1} «Σ»)
          | none => triggerUB (E := crisE.{g+1} «Σ») (A := Unit) ;;
        Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
          (Any.upcast (T := SchUnit.{g}) (ULift.up r))))) ;;
    ktr x)

theorem inner_spawn_pend_eq_tau_sched_rest (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
    ⇓cris (Tau
      (x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (sched_inner_spawn_pend_rest («Σ» := «Σ») arg)) ;;
      ktr x)) =
      inner_spawn_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg ktr := by
  simp [inner_spawn_pend, sched_inner_spawn_pend_rest,
    SBRed.tau, itreeS.bind_tau, itreeS.bind_bind]

@[rocq_alias HelpingOnOff.join_pend]
def join_pend (arg : Any.t.{g+1}) (jtid : Nat)
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
    (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
      (_arg' <- unwrapU (E := crisE.{g+1} «Σ») (X := SchUnit.{g})
          (Any.downcast (T := SchUnit.{g}) arg) ;;
        x3 <- iterC (E := crisE.{g+1} «Σ») (R := Option SAny.t.{g}) (I := Unit)
          (fun _ =>
            ths <- cgetU (E := crisE.{g+1} «Σ») (T := thpool.{g}) SchI.v_ths ;;
            match ths[jtid]? with
            | some (_, some rv) =>
                Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Option SAny.t.{g})
                  (Sum.inr (some rv))
            | some (_, none) =>
                ccallU (E := crisE.{g+1} «Σ») SchHdr.yield.{g} (ULift.up ()) ;;;
                Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Option SAny.t.{g})
                  (Sum.inl ())
            | none =>
                Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Option SAny.t.{g})
                  (Sum.inr none))
          () ;;
        Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
          (Any.upcast (T := Option SAny.t.{g}) x3)))) ;;
    ktr x)

@[rocq_alias HelpingOnOff.helpee_pend_t]
def helpee_pend_t (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  ⇓cris (Tau (x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
    (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
      x <- SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
            (β := β) N ;;;
          HelpingOn.try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            mn jobs reqid) ;;
      Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1}) x) ;;
    ktr x))

@[rocq_alias HelpingOnOff.helpee_inprogress_s]
def helpee_inprogress_s (N : Option Namespace) (arg : SAny.t.{g})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  ⇓cris (Tau (ret <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
    (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
      SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
            (β := β) N ;;;
          ret <- SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
          ret <- match ret with
            | Sum.inl arg1 =>
                Tau (ITree.iter (fun arg =>
                  Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) N ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg1)
            | Sum.inr ret =>
                Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g}) ret ;;
          Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
            (β := β) N ;;;
          Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g}) ret)) ;;
    ktr (Any.upcast (T := SAny.t.{g}) ret)))

@[rocq_alias HelpingOnOff.helpee_inprogress_t]
def helpee_inprogress_t (N : Option Namespace) (arg : SAny.t.{g}) (reqid : Nat)
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  ⇓cris (Tau (ret <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
    (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
      SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
            (β := β) N ;;;
          ret <- SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
          ret <- match ret with
            | Sum.inl arg1 =>
                Tau (ITree.iter (fun arg =>
                  Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) N ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg1)
            | Sum.inr ret =>
                Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g}) ret ;;
          trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
            (agE.Assume (HelpDone reqid ret)) ;;;
          Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g}) ret)) ;;
    ktr (Any.upcast (T := SAny.t.{g}) ret)))

@[rocq_alias HelpingOnOff.helper_inprogress_t]
def helper_inprogress_t (N_helper N_helpee : Option Namespace) (arg : SAny.t.{g})
    (reqid : Nat) (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  ⇓cris (Tau (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
    (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N_helpee ;;;
      SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
            (β := β) N_helpee ;;;
          ret <- SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg) ;;
          ret <- match ret with
            | Sum.inl arg1 =>
                Tau (ITree.iter (fun arg =>
                  Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) N_helpee ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg1)
            | Sum.inr ret =>
                Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g}) ret ;;
          option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N_helpee ;;;
          option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N_helper ;;;
          trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
            (agE.Assume (HelpDone reqid ret)))) ;;;
    ktr (Any.upcast (T := SchUnit.{g}) (ULift.up ()))))

abbrev yieldSrcState (ths : thpool.{g}) (mtid_s : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1})) :
    GMap key (Option Any.t.{g+1}) :=
  ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
     SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid_s)]}
      : GMap key (Option Any.t.{g+1})) +# st_ctx

abbrev yieldTgtState (ths : thpool.{g}) (mtid_t : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1})) :
    GMap key (Option Any.t.{g+1}) :=
  ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
     SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid_t)]}
      : GMap key (Option Any.t.{g+1})) +# st_ctx

theorem yieldSchedulerState_lookup_none_of_not_scope
    (ths : thpool.{g}) (mtid : Nat) (k : key)
    (Hnot : k.scope ∉ SchI.scopes) :
    PartialMap.get?
        ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
           SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
          : GMap key (Option Any.t.{g+1})) k = none := by
  by_cases hths : SchI.v_ths = k
  · subst k
    have Hmem : (SchI.v_ths).1 ∈ SchI.scopes := by
      unfold SchI.v_ths SchI.scopes sf
      simp
    exact False.elim (Hnot Hmem)
  · by_cases htid : SchI.v_tid = k
    · subst k
      have Hmem : (SchI.v_tid).1 ∈ SchI.scopes := by
        unfold SchI.v_tid SchI.scopes sf
        simp
      exact False.elim (Hnot Hmem)
    · rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne hths]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne htid]
      exact Iris.Std.lookup_empty

theorem stateGetDefault_union_left_none
    (stl str : GMap key (Option Any.t.{g+1})) (k : key)
    (Hnone : PartialMap.get? stl k = none) :
    stateGetDefault (stl +# str) k = stateGetDefault str k := by
  unfold stateGetDefault
  rw [lookup_union_with_uwnd, Hnone]
  cases PartialMap.get? str k <;> rfl

theorem map_Forall_insert_some_state
    (st : GMap key (Option Any.t.{g+1})) (k : key) (v : Any.t.{g+1}) :
    FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true) st →
    FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
      (PartialMap.insert st k (some v)) := by
  intro Hst i x Hlookup
  by_cases hki : k = i
  · subst i
    rw [Iris.Std.lookup_insert] at Hlookup
    simp at Hlookup
    subst x
    rfl
  · rw [Iris.Std.lookup_insert_ne hki] at Hlookup
    exact Hst i x Hlookup

theorem yieldSrcState_insert_ctx (ths : thpool.{g}) (mtid : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1})) (k : key) (v : Any.t.{g+1})
    (Hnot : k.scope ∉ SchI.scopes) :
    PartialMap.insert (yieldSrcState ths mtid st_ctx) k (some v) =
      yieldSrcState ths mtid (PartialMap.insert st_ctx k (some v)) := by
  unfold yieldSrcState
  exact insert_union_with_r_of_left_none
    ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
       SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
      : GMap key (Option Any.t.{g+1}))
    st_ctx k (some v)
    (yieldSchedulerState_lookup_none_of_not_scope ths mtid k Hnot)

theorem yieldTgtState_insert_ctx (ths : thpool.{g}) (mtid : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1})) (k : key) (v : Any.t.{g+1})
    (Hnot : k.scope ∉ SchI.scopes) :
    PartialMap.insert (yieldTgtState ths mtid st_ctx) k (some v) =
      yieldTgtState ths mtid (PartialMap.insert st_ctx k (some v)) := by
  exact yieldSrcState_insert_ctx ths mtid st_ctx k v Hnot

theorem yieldSrcState_get_ctx (ths : thpool.{g}) (mtid : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1})) (k : key)
    (Hnot : k.scope ∉ SchI.scopes) :
    stateGetDefault (yieldSrcState ths mtid st_ctx) k =
      stateGetDefault st_ctx k := by
  unfold yieldSrcState
  exact stateGetDefault_union_left_none
    ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
       SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
      : GMap key (Option Any.t.{g+1}))
    st_ctx k (yieldSchedulerState_lookup_none_of_not_scope ths mtid k Hnot)

theorem yieldTgtState_get_ctx (ths : thpool.{g}) (mtid : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1})) (k : key)
    (Hnot : k.scope ∉ SchI.scopes) :
    stateGetDefault (yieldTgtState ths mtid st_ctx) k =
      stateGetDefault st_ctx k := by
  exact yieldSrcState_get_ctx ths mtid st_ctx k Hnot

theorem yieldSrcState_get_v_ths (ths : thpool.{g}) (mtid : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (Hst : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
      v.isSome = true) (yieldSrcState ths mtid st_ctx)) :
    stateGetDefault (yieldSrcState ths mtid st_ctx) SchI.v_ths =
      Any.upcast (T := thpool.{g}) ths := by
  unfold stateGetDefault yieldSrcState
  have Hsch_ths :
      PartialMap.get?
          ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
             SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
            : GMap key (Option Any.t.{g+1})) SchI.v_ths =
        some (some (Any.upcast (T := thpool.{g}) ths)) := by
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert]
  have Hctx_none : PartialMap.get? st_ctx SchI.v_ths = none := by
    cases hctx : PartialMap.get? st_ctx SchI.v_ths with
    | none => rfl
    | some _ =>
        have hbad : (none : Option Any.t.{g+1}).isSome = true :=
          Hst SchI.v_ths none (by
            rw [lookup_union_with_uwnd, Hsch_ths, hctx]
            rfl)
        cases hbad
  rw [lookup_union_with_uwnd, Hsch_ths, Hctx_none]

theorem yieldTgtState_get_v_ths (ths : thpool.{g}) (mtid : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (Hst : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
      v.isSome = true) (yieldTgtState ths mtid st_ctx)) :
    stateGetDefault (yieldTgtState ths mtid st_ctx) SchI.v_ths =
      Any.upcast (T := thpool.{g}) ths := by
  exact yieldSrcState_get_v_ths ths mtid st_ctx Hst

theorem yieldSrcState_get_v_tid (ths : thpool.{g}) (mtid : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (Hst : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
      v.isSome = true) (yieldSrcState ths mtid st_ctx)) :
    stateGetDefault (yieldSrcState ths mtid st_ctx) SchI.v_tid =
      Any.upcast (T := SchNat.{g}) (ULift.up mtid) := by
  unfold stateGetDefault yieldSrcState
  have Hsch_tid :
      PartialMap.get?
          ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
             SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
            : GMap key (Option Any.t.{g+1})) SchI.v_tid =
        some (some (Any.upcast (T := SchNat.{g}) (ULift.up mtid))) := by
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert_ne (by
      unfold SchI.v_ths SchI.v_tid sf
      intro h
      simp at h)]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert]
  have Hctx_none : PartialMap.get? st_ctx SchI.v_tid = none := by
    cases hctx : PartialMap.get? st_ctx SchI.v_tid with
    | none => rfl
    | some _ =>
        have hbad : (none : Option Any.t.{g+1}).isSome = true :=
          Hst SchI.v_tid none (by
            rw [lookup_union_with_uwnd, Hsch_tid, hctx]
            rfl)
        cases hbad
  rw [lookup_union_with_uwnd, Hsch_tid, Hctx_none]

theorem yieldTgtState_get_v_tid (ths : thpool.{g}) (mtid : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (Hst : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
      v.isSome = true) (yieldTgtState ths mtid st_ctx)) :
    stateGetDefault (yieldTgtState ths mtid st_ctx) SchI.v_tid =
      Any.upcast (T := SchNat.{g}) (ULift.up mtid) := by
  exact yieldSrcState_get_v_tid ths mtid st_ctx Hst

theorem sch_initial_st_lookup (k : key) :
    PartialMap.get? (SchI.initial_st : initMap.{g+1}) k =
      PartialMap.get?
        ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ([(0, none)] : thpool.{g}) ;
           SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up 0)]}
          : GMap key (Option Any.t.{g+1})) k := by
  unfold SchI.initial_st
  change PartialMap.get?
      (PartialMap.insert
        (PartialMap.singleton SchI.v_ths
          (some (Any.upcast (T := thpool.{g}) ([(0, none)] : thpool.{g}))))
        SchI.v_tid
        (some (Any.upcast (T := SchNat.{g}) (ULift.up 0)))) k =
    PartialMap.get?
      ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ([(0, none)] : thpool.{g}) ;
         SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up 0)]}
        : GMap key (Option Any.t.{g+1})) k
  by_cases htid : SchI.v_tid = k
  · subst k
    rw [Iris.Std.lookup_insert]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert_ne (by
      unfold SchI.v_ths SchI.v_tid sf
      intro h
      simp at h)]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert]
  · rw [Iris.Std.lookup_insert_ne htid]
    by_cases hths : SchI.v_ths = k
    · subst k
      rw [Iris.Std.lookup_singleton]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    · rw [Iris.Std.lookup_singleton_ne hths]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne hths]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne htid]
      exact (Iris.Std.lookup_empty (M := GMap key)
        (V := Option Any.t.{g+1}) (i := k))

theorem mod_src_initial_st_eq_yieldSrcState (ctx : Mod.t.{g+1} «Σ») :
    Mod.initial_st
        (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) =
      yieldSrcState ([(0, none)] : thpool.{g}) 0 (Mod.initial_st ctx) := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro k
  change
    PartialMap.get?
        (Mod.initial_st
          (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)) k =
      PartialMap.get? (yieldSrcState ([(0, none)] : thpool.{g}) 0
        (Mod.initial_st ctx)) k
  unfold mod_src yieldSrcState HelpingOff.t HelpingOff.Mod SchI.t SchI.smod
    CFilter.filter SMod.to_mod Mod.add Mod.initial_st SMod.initial_st
  dsimp
  rw [lookup_union_with_uwnd, lookup_union_with_uwnd, lookup_union_with_uwnd]
  rw [show PartialMap.get? (∅ : initMap.{g+1}) k = none by
    exact Iris.Std.lookup_empty]
  rw [sch_initial_st_lookup (k := k)]
  cases PartialMap.get?
      ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ([(0, none)] : thpool.{g}) ;
         SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up 0)]}
        : GMap key (Option Any.t.{g+1})) k <;>
    cases PartialMap.get? (Mod.initial_st ctx) k <;> simp [uwnd]

theorem mod_tgt_initial_st_eq_yieldTgtState (ctx : Mod.t.{g+1} «Σ») :
    Mod.initial_st
        (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) =
      yieldTgtState ([(0, none)] : thpool.{g}) 0 (Mod.initial_st ctx) := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro k
  change
    PartialMap.get?
        (Mod.initial_st
          (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx)) k =
      PartialMap.get?
        (yieldTgtState ([(0, none)] : thpool.{g}) 0 (Mod.initial_st ctx)) k
  unfold mod_tgt yieldTgtState HelpingOn.t HelpingOn.Mod SchI.t SchI.smod
    CFilter.filter SMod.to_mod Mod.add Mod.initial_st SMod.initial_st
  dsimp
  rw [lookup_union_with_uwnd, lookup_union_with_uwnd, lookup_union_with_uwnd]
  rw [show PartialMap.get? (∅ : initMap.{g+1}) k = none by
    exact Iris.Std.lookup_empty]
  rw [sch_initial_st_lookup (k := k)]
  cases PartialMap.get?
      ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ([(0, none)] : thpool.{g}) ;
         SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up 0)]}
        : GMap key (Option Any.t.{g+1})) k <;>
    cases PartialMap.get? (Mod.initial_st ctx) k <;> simp [uwnd]

theorem yieldSchedulerState_insert_v_tid (ths : thpool.{g})
    (mtid0 mtid1 : Nat) :
    PartialMap.insert
        ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
           SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid0)]}
          : GMap key (Option Any.t.{g+1}))
        SchI.v_tid
        (some (Any.upcast (T := SchNat.{g}) (ULift.up mtid1))) =
      ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
         SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid1)]}
        : GMap key (Option Any.t.{g+1})) := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro j
  change PartialMap.get?
      (PartialMap.insert
        ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
           SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid0)]}
          : GMap key (Option Any.t.{g+1}))
        SchI.v_tid
        (some (Any.upcast (T := SchNat.{g}) (ULift.up mtid1)))) j =
    PartialMap.get?
      ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
         SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid1)]}
        : GMap key (Option Any.t.{g+1})) j
  by_cases htid : SchI.v_tid = j
  · subst j
    rw [Iris.Std.lookup_insert]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert_ne (by
      unfold SchI.v_ths SchI.v_tid sf
      intro h
      simp at h)]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert]
  · rw [Iris.Std.lookup_insert_ne htid]
    by_cases hths : SchI.v_ths = j
    · subst j
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    · rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne hths]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne htid]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne hths]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne htid]

theorem yieldSchedulerState_v_tid_isSome (ths : thpool.{g})
    (mtid : Nat) :
    (PartialMap.get?
        ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
           SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
          : GMap key (Option Any.t.{g+1}))
        SchI.v_tid).isSome := by
  rw [Iris.Std.LawfulPartialMap.ofList_cons]
  rw [Iris.Std.lookup_insert_ne (by
    unfold SchI.v_ths SchI.v_tid sf
    intro h
    simp at h)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons]
  rw [Iris.Std.lookup_insert]
  simp

theorem yieldSchedulerState_insert_v_ths (ths0 ths1 : thpool.{g})
    (mtid : Nat) :
    PartialMap.insert
        ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths0 ;
           SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
          : GMap key (Option Any.t.{g+1}))
        SchI.v_ths
        (some (Any.upcast (T := thpool.{g}) ths1)) =
      ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths1 ;
         SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
        : GMap key (Option Any.t.{g+1})) := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro j
  change PartialMap.get?
      (PartialMap.insert
        ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths0 ;
           SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
          : GMap key (Option Any.t.{g+1}))
        SchI.v_ths
        (some (Any.upcast (T := thpool.{g}) ths1))) j =
    PartialMap.get?
      ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths1 ;
         SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
        : GMap key (Option Any.t.{g+1})) j
  by_cases hths : SchI.v_ths = j
  · subst j
    rw [Iris.Std.lookup_insert]
    rw [Iris.Std.LawfulPartialMap.ofList_cons]
    rw [Iris.Std.lookup_insert]
  · rw [Iris.Std.lookup_insert_ne hths]
    by_cases htid : SchI.v_tid = j
    · subst j
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne hths]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne hths]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    · rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne hths]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne htid]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne hths]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne htid]

theorem yieldSchedulerState_v_ths_isSome (ths : thpool.{g})
    (mtid : Nat) :
    (PartialMap.get?
        ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
           SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
          : GMap key (Option Any.t.{g+1}))
        SchI.v_ths).isSome := by
  rw [Iris.Std.LawfulPartialMap.ofList_cons]
  rw [Iris.Std.lookup_insert]
  simp

theorem yieldSrcState_insert_v_ths (ths0 ths1 : thpool.{g})
    (mtid : Nat) (st_ctx : GMap key (Option Any.t.{g+1}))
    (Hst : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
      v.isSome = true) (yieldSrcState ths0 mtid st_ctx)) :
    PartialMap.insert (yieldSrcState ths0 mtid st_ctx) SchI.v_ths
        (some (Any.upcast (T := thpool.{g}) ths1)) =
      yieldSrcState ths1 mtid st_ctx := by
  unfold yieldSrcState
  rw [insert_union_with_l'
    ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths0 ;
       SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid)]}
      : GMap key (Option Any.t.{g+1}))
    st_ctx SchI.v_ths
    (some (Any.upcast (T := thpool.{g}) ths1))
    Hst (yieldSchedulerState_v_ths_isSome ths0 mtid)]
  apply congrArg (fun m : GMap key (Option Any.t.{g+1}) => m +# st_ctx)
  exact yieldSchedulerState_insert_v_ths ths0 ths1 mtid

theorem yieldTgtState_insert_v_ths (ths0 ths1 : thpool.{g}) (mtid : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (Hst : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
      v.isSome = true) (yieldTgtState ths0 mtid st_ctx)) :
    PartialMap.insert (yieldTgtState ths0 mtid st_ctx) SchI.v_ths
        (some (Any.upcast (T := thpool.{g}) ths1)) =
      yieldTgtState ths1 mtid st_ctx := by
  exact yieldSrcState_insert_v_ths ths0 ths1 mtid st_ctx Hst

theorem yieldSrcState_insert_v_tid (ths : thpool.{g})
    (mtid0 mtid1 : Nat) (st_ctx : GMap key (Option Any.t.{g+1}))
    (Hst : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
      v.isSome = true) (yieldSrcState ths mtid0 st_ctx)) :
    PartialMap.insert (yieldSrcState ths mtid0 st_ctx) SchI.v_tid
        (some (Any.upcast (T := SchNat.{g}) (ULift.up mtid1))) =
      yieldSrcState ths mtid1 st_ctx := by
  unfold yieldSrcState
  rw [insert_union_with_l'
    ({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
       SchI.v_tid # Any.upcast (T := SchNat.{g}) (ULift.up mtid0)]}
      : GMap key (Option Any.t.{g+1}))
    st_ctx SchI.v_tid
    (some (Any.upcast (T := SchNat.{g}) (ULift.up mtid1)))
    Hst (yieldSchedulerState_v_tid_isSome ths mtid0)]
  apply congrArg (fun m : GMap key (Option Any.t.{g+1}) => m +# st_ctx)
  exact yieldSchedulerState_insert_v_tid ths mtid0 mtid1

theorem yieldTgtState_insert_v_tid (ths : thpool.{g}) (mtid0 mtid1 : Nat)
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (Hst : FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) =>
      v.isSome = true) (yieldTgtState ths mtid0 st_ctx)) :
    PartialMap.insert (yieldTgtState ths mtid0 st_ctx) SchI.v_tid
        (some (Any.upcast (T := SchNat.{g}) (ULift.up mtid1))) =
      yieldTgtState ths mtid1 st_ctx := by
  exact yieldSrcState_insert_v_tid ths mtid0 mtid1 st_ctx Hst

def yieldTgtRel (Priv : iProp «Σ») (N : Option Namespace)
    {r g : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (tid_s tid_t : Nat) (scp : List String)
    (k_s k_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (ctx : Mod.t.{g+1} «Σ») (st_ctx : GMap key (Option Any.t.{g+1}))
    (rs_t rs_s : GRAUR «Σ») (ths : thpool.{g})
    (mtid_s mtid_t : Nat) : GSimRel.{g+1,g+2,g+2} :=
  fun R_src R_tgt RR' ps pt itr_src itr_tgt =>
    ∃ hRsrc : R_src = threadRet.{g+1} «Σ»,
    ∃ hRtgt : R_tgt = threadRet.{g+1} «Σ»,
    HEq RR' RR ∧
    ∃ (res_t res_s : GRAUR «Σ») (p_s p_t : smj)
      (tp_s tp_t : List (lmodThread.{g+1} «Σ»)),
      ps = p_s ∧ pt = p_t ∧
      HEq itr_src
        (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_s) tid_s tp_s
          (yieldSrcState ths mtid_s st_ctx, res_s)) ∧
      HEq itr_tgt
        (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_t) tid_t tp_t
          (yieldTgtState ths mtid_t st_ctx, res_t)) ∧
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
        (yieldSrcState ths mtid_s st_ctx) ∧
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
        (yieldTgtState ths mtid_t st_ctx) ∧
      ✓ res_s ∧
      ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) ∧
      tp_s[tid_s]? = some (⇓cris (
        ⇓sb(msk_scp scp msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N)) ;;;
        k_s)) ∧
      tp_t[tid_t]? = some (⇓cris (
        ⇓sb(msk_scp scp msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N)) ;;;
        k_t)) ∧
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top smj_top
        (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_s) tid_s
          (tp_s.set tid_s (⇓cris (
            ⇓sb(msk_scp scp msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) N)) ;;;
            k_s)))
          (yieldSrcState ths mtid_s st_ctx, res_s))
        (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_t) tid_t
          (tp_t.set tid_t (⇓cris k_t))
          (yieldTgtState ths mtid_t st_ctx, res_t)) ∧
      ((ths.map Prod.fst)[mtid_s]? = some tid_s →
        (ths.map Prod.fst)[mtid_t]? = some tid_t ∧
        ∀ mtid_t1 stid_t1, (ths.map Prod.fst)[mtid_t1]? = some stid_t1 →
          ∃ mtid_s1 stid_s1, (ths.map Prod.fst)[mtid_s1]? = some stid_s1 ∧
          ∀ (res_t2 res_s2 : GRAUR «Σ»), ✓ res_s2 →
            ((Own res_s2 : iProp «Σ») ⊢ iprop(|==> (Own res_t2 ∗ Priv))) →
            gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
              (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top smj_top
              (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
                  mn msk jobs ctx rs_s) stid_s1
                (tp_s.set tid_s (⇓cris (Tau (
                  ⇓sb(msk_scp scp msk_true)
                    (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                      SModTr.trans (Γ := Γ) (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                          («Σ» := «Σ») (α := α) (β := β) N)) ;;;
                  k_s))))
                (yieldSrcState ths mtid_s1 st_ctx, res_s2))
              (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
                  mn msk jobs ctx rs_t) stid_t1
                (tp_t.set tid_t (⇓cris (Tau (
                  ⇓sb(msk_scp scp msk_true)
                    (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                      SModTr.trans (Γ := Γ) (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                          («Σ» := «Σ») (α := α) (β := β) N)) ;;;
                  k_t))))
                (yieldTgtState ths mtid_t1 st_ctx, res_t2)))

@[rocq_alias HelpingOnOff.gsim_Yield_tgt]
theorem gsim_Yield_tgt (Priv : iProp «Σ») (N : Option Namespace)
    {r g : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (tid_s tid_t : Nat)
    (tp_s tp_t : List (lmodThread.{g+1} «Σ»))
    (scp : List String)
    (k_s k_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (ctx : Mod.t.{g+1} «Σ») (st_ctx : GMap key (Option Any.t.{g+1}))
    (rs_t rs_s : GRAUR «Σ») (ths : thpool.{g})
    (mtid_s mtid_t : Nat) (res_t res_s : GRAUR «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
    FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
      (yieldSrcState ths mtid_s st_ctx) →
    FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
      (yieldTgtState ths mtid_t st_ctx) →
    ✓ res_s →
    ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) →
    tp_s[tid_s]? = some (⇓cris (
      ⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N)) ;;;
      k_s)) →
    tp_t[tid_t]? = some (⇓cris (
      ⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N)) ;;;
      k_t)) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top smj_top
      (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_s) tid_s
        (tp_s.set tid_s (⇓cris (
          ⇓sb(msk_scp scp msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
              (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N)) ;;;
          k_s)))
        (yieldSrcState ths mtid_s st_ctx, res_s))
      (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_t) tid_t
        (tp_t.set tid_t (⇓cris k_t))
        (yieldTgtState ths mtid_t st_ctx, res_t)) →
    ((ths.map Prod.fst)[mtid_s]? = some tid_s →
      (ths.map Prod.fst)[mtid_t]? = some tid_t ∧
      ∀ mtid_t1 stid_t1, (ths.map Prod.fst)[mtid_t1]? = some stid_t1 →
        ∃ mtid_s1 stid_s1, (ths.map Prod.fst)[mtid_s1]? = some stid_s1 ∧
        ∀ (res_t2 res_s2 : GRAUR «Σ»), ✓ res_s2 →
          ((Own res_s2 : iProp «Σ») ⊢ iprop(|==> (Own res_t2 ∗ Priv))) →
          gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
            (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top smj_top
            (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
                mn msk jobs ctx rs_s) stid_s1
              (tp_s.set tid_s (⇓cris (Tau (
                ⇓sb(msk_scp scp msk_true)
                  (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β) N)) ;;;
                k_s))))
              (yieldSrcState ths mtid_s1 st_ctx, res_s2))
            (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
                mn msk jobs ctx rs_t) stid_t1
              (tp_t.set tid_t (⇓cris (Tau (
                ⇓sb(msk_scp scp msk_true)
                  (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                        («Σ» := «Σ») (α := α) (β := β) N)) ;;;
                k_t))))
              (yieldTgtState ths mtid_t1 st_ctx, res_t2))) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_s) tid_s tp_s
        (yieldSrcState ths mtid_s st_ctx, res_s))
      (interpThread (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
          mn msk jobs ctx rs_t) tid_t tp_t
        (yieldTgtState ths mtid_t st_ctx, res_t)) := by
  intro Hwfsrc Hwftgt Hst_src Hst_tgt Hres Hr Htid_s Htid_t Hk Hk2
  _paco_gcofix_using (Paco.gpaco7_cofix (gf_mon := gsim_mon)
      (l := yieldTgtRel (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) (msk := msk) (jobs := jobs) (Priv := Priv) (N := N)
        (r := r) (g := g) RR tid_s tid_t scp k_s k_t ctx st_ctx
        rs_t rs_s ths mtid_s mtid_t))
    with rr as CIH
  case obg =>
    rename_i LEg
    intro R_src R_tgt RR' ps pt itr_src itr_tgt Hrel
    rcases Hrel with
      ⟨hRsrc, hRtgt, hRR, res_t, res_s, p_s, p_t, tp_s, tp_t, hps, hpt,
        hsrc, htgt, Hst_src, Hst_tgt, Hres, Hr, Htid_s, Htid_t, Hk, Hk2⟩
    cases hRsrc
    cases hRtgt
    cases hRR
    cases hps
    cases hpt
    cases hsrc
    cases htgt
    have Hlen_s : tid_s < tp_s.length := Iris.Std.List.lookup_lt_Some Htid_s
    have Hlen_t : tid_t < tp_t.length := Iris.Std.List.lookup_lt_Some Htid_t
    rw [yield_namespace_unfold] at Htid_s Htid_t
    let yieldBody : itree (crisE.{g+1} «Σ») Unit :=
      b <- Sch.choose_optbool (E := crisE.{g+1} «Σ») ;;
      match b.down with
      | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
      | some false =>
          Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N
      | some true =>
          option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
          Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
          option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
          Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N
    let afterTau_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      ⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          yieldBody) ;;;
      k_s
    let afterTau_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      ⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          yieldBody) ;;;
      k_t
    have Htid_t_tau : tp_t[tid_t]? = some (⇓cris (Tau afterTau_t)) := by
      simp only [SRed.tau, SBRed.tau, itreeS.bind_tau, yieldBody, afterTau_t] at Htid_t ⊢
      simpa only using! Htid_t
    have Htid_s_tau : tp_s[tid_s]? = some (⇓cris (Tau afterTau_s)) := by
      simp only [SRed.tau, SBRed.tau, itreeS.bind_tau, yieldBody, afterTau_s] at Htid_s ⊢
      simpa only using! Htid_s
    refine gsim_tau_tgt (Hi := Htid_t_tau) ?_
    refine gsim_tau_src (Hi := Htid_s_tau) ?_
    let k_choose_t (b : SchOptBool.{g+1}) :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      ⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (match b.down with
          | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
          | some false =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N
          | some true =>
              option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
              Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
              option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
              Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N)) ;;;
      k_t
    have Htid_t_choose :
        (tp_t.set tid_t (⇓cris afterTau_t))[tid_t]? =
          some (⇓cris (crisChoose SchOptBool.{g+1} k_choose_t)) := by
      simp only [List.getElem?_set_self Hlen_t, Option.some.injEq,
        afterTau_t, yieldBody, k_choose_t, Sch.choose_optbool, itreeS.trigger,
        ITree.trigger]
      rw [SRed.bind]
      rw [SRed.vis_coreE]
      rw [SBRed.bind]
      rw [SBRed.vis]
      simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
        Bool.true_or, Bool.cond_true, crisChoose, crisCore, SRed.ret, SBRed.ret,
        itreeS.bind_bind, itreeS.bind_ret_l]
      rfl
    let k_choose_s (b : SchOptBool.{g+1}) :
        Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
      ⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (match b.down with
          | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
          | some false =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N
          | some true =>
              option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
              Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
              option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
              Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N)) ;;;
      k_s
    have Htid_s_choose :
        (tp_s.set tid_s (⇓cris afterTau_s))[tid_s]? =
          some (⇓cris (crisChoose SchOptBool.{g+1} k_choose_s)) := by
      simp only [List.getElem?_set_self Hlen_s, Option.some.injEq,
        afterTau_s, yieldBody, k_choose_s, Sch.choose_optbool, itreeS.trigger,
        ITree.trigger]
      rw [SRed.bind]
      rw [SRed.vis_coreE]
      rw [SBRed.bind]
      rw [SBRed.vis]
      simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
        Bool.true_or, Bool.cond_true, crisChoose, crisCore, SRed.ret, SBRed.ret,
        itreeS.bind_bind, itreeS.bind_ret_l]
      rfl
    refine gsim_Choose_tgt (X := SchOptBool.{g+1}) (k := k_choose_t)
      (Hi := Htid_t_choose) ?_
    intro b
    rw [List.set_set]
    cases hb : b.down with
    | none =>
        refine gsim_Choose_src (X := SchOptBool.{g+1}) (k := k_choose_s)
          (Hi := Htid_s_choose) ?_
        refine ⟨ULift.up (some false), ?_⟩
        rw [List.set_set]
        have Htgt_done : k_choose_t b = k_t := by
          simp [k_choose_t, hb, SRed.ret, SBRed.ret, itreeS.bind_ret_l]
        have Hsrc_loop :
            k_choose_s (ULift.up (some false)) =
              ⇓sb(msk_scp scp msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) N)) ;;;
              k_s := by
          simp [k_choose_s]
        rw [Htgt_done, Hsrc_loop]
        exact Paco.gpaco7_mon Hk (by
          intro R0 R1 RR0 ps0 pt0 isrc itgt h
          exact h) LEg
    | some ob =>
        cases ob with
        | false =>
            refine gsim_Choose_src (X := SchOptBool.{g+1}) (k := k_choose_s)
              (Hi := Htid_s_choose) ?_
            refine ⟨ULift.up (some false), ?_⟩
            rw [List.set_set]
            have Htgt_loop :
                k_choose_t b =
                  ⇓sb(msk_scp scp msk_true)
                    (SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) N)) ;;;
                  k_t := by
              simp [k_choose_t, hb]
            have Hsrc_loop :
                k_choose_s (ULift.up (some false)) =
                  ⇓sb(msk_scp scp msk_true)
                    (SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) N)) ;;;
                  k_s := by
              simp [k_choose_s]
            rw [Htgt_loop, Hsrc_loop]
            let loop_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              ⇓sb(msk_scp scp msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) N)) ;;;
              k_s
            let loop_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              ⇓sb(msk_scp scp msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) N)) ;;;
              k_t
            let tp_s_loop := tp_s.set tid_s (⇓cris loop_s)
            let tp_t_loop := tp_t.set tid_t (⇓cris loop_t)
            apply Paco.gpaco7_step (gf_mon := gsim_mon)
            apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
            · gbase
              apply CIH
              refine ⟨rfl, rfl, HEq.rfl, res_t, res_s, smj_mid, smj_mid,
                tp_s_loop, tp_t_loop, rfl, rfl, HEq.rfl, HEq.rfl,
                Hst_src, Hst_tgt, Hres, Hr, ?_, ?_, ?_, ?_⟩
              · simp [tp_s_loop, loop_s, List.getElem?_set_self Hlen_s]
              · simp [tp_t_loop, loop_t, List.getElem?_set_self Hlen_t]
              · dsimp [tp_s_loop, tp_t_loop, loop_s, loop_t]
                repeat rw [List.set_set]
                exact Hk
              · intro Hmtid_s
                rcases Hk2 Hmtid_s with ⟨Hmtid_t, Hk2'⟩
                refine ⟨Hmtid_t, ?_⟩
                intro mtid_t1 stid_t1 Hmtid_t1
                rcases Hk2' mtid_t1 stid_t1 Hmtid_t1 with
                  ⟨mtid_s1, stid_s1, Hmtid_s1, Hcont⟩
                refine ⟨mtid_s1, stid_s1, Hmtid_s1, ?_⟩
                intro res_t2 res_s2 Hres_s2 Hr2
                dsimp [tp_s_loop, tp_t_loop, loop_s, loop_t]
                repeat rw [List.set_set]
                exact Hcont res_t2 res_s2 Hres_s2 Hr2
            · exact smj_lt_mid_top
            · exact smj_lt_mid_top
        | true =>
            cases b with
            | up ob =>
            simp at hb
            subst ob
            refine gsim_Choose_src (X := SchOptBool.{g+1}) (k := k_choose_s)
              (Hi := Htid_s_choose) ?_
            refine ⟨ULift.up (some true), ?_⟩
            rw [List.set_set]
            let afterGuarantee_s : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              fun _ =>
                ⇓sb(msk_scp scp msk_true)
                  (SModTr.trans (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g+1} «Σ»)
                    (Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
                      option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                      Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) N)) ;;;
                k_s
            let afterGuarantee_t : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              fun _ =>
                ⇓sb(msk_scp scp msk_true)
                  (SModTr.trans (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g+1} «Σ»)
                    (Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
                      option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                      Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) N)) ;;;
                k_t
            have Hsrc_guarantee :
                (tp_s.set tid_s (⇓cris (k_choose_s (ULift.up (some true)))))[tid_s]? =
                  some (⇓cris (x <- ⇓sb(msk_scp scp msk_true)
                    (option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) N);; afterGuarantee_s x)) := by
              simp only [List.getElem?_set_self Hlen_s,
                Option.some.injEq, k_choose_s, afterGuarantee_s]
              rw [SRed.bind, option_Guarantee_sred (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ») N]
              simp [SRed.bind, SBRed.bind, itreeS.bind_bind]
            have Htgt_guarantee :
                (tp_t.set tid_t (⇓cris (k_choose_t (ULift.up (some true)))))[tid_t]? =
                  some (⇓cris (x <- ⇓sb(msk_scp scp msk_true)
                    (option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) N);; afterGuarantee_t x)) := by
              simp only [List.getElem?_set_self Hlen_t,
                Option.some.injEq, k_choose_t, afterGuarantee_t]
              rw [SRed.bind, option_Guarantee_sred (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (∅ : specmap.{g+1} «Σ») N]
              simp [SRed.bind, SBRed.bind, itreeS.bind_bind]
            refine gsim_option_Guarantee_both_view (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) (r := r) (g := rr)
              Priv N RR smj_top smj_top
              (yieldSrcState ths mtid_s st_ctx)
              (yieldTgtState ths mtid_t st_ctx)
              (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
              (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
              tid_s tid_t
              (tp_s.set tid_s (⇓cris (k_choose_s (ULift.up (some true)))))
              (tp_t.set tid_t (⇓cris (k_choose_t (ULift.up (some true)))))
              scp afterGuarantee_s afterGuarantee_t res_t res_s
              Hsrc_guarantee Htgt_guarantee Hres Hr ?_
            intro res_t1 res_s1 Hres_s1 Hr1
            repeat rw [List.set_set]
            let afterCall_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
                ⇓sb(msk_scp scp msk_true)
                  (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) N)) ;;;
                k_s
            let afterCall_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
                ⇓sb(msk_scp scp msk_true)
                  (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) N)) ;;;
                k_t
            have Htid_s_tau2 :
                (tp_s.set tid_s (⇓cris (afterGuarantee_s ())))[tid_s]? =
                  some (⇓cris (Tau afterCall_s)) := by
              simp only [List.getElem?_set_self Hlen_s, Option.some.injEq,
                afterGuarantee_s, afterCall_s]
              rw [SRed.bind]
              rw [Sch.yieldCall]
              rw [SRed.call]
              rw [SBRed.bind]
              rw [SBRed.tau]
              rw [itreeS.bind_tau]
              rw [show PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
                  (fname.funid (fn_name SchHdr.yield)) = none by
                exact Iris.Std.lookup_empty]
              simp only [SModTr.HoareCall]
              unfold SModTr.triggerCall itreeS.trigger ITree.trigger
              rw [SBRed.vis]
              rw [itreeS.bind_tau]
              simp only [subevent_call_cris_eq, msk_scp, msk_true, SB.msk_default,
                Bool.true_or, Bool.cond_true, SRed.bind, option_Assume_sred, SBRed.ret,
                itreeS.bind_bind]
            have Htid_t_tau2 :
                (tp_t.set tid_t (⇓cris (afterGuarantee_t ())))[tid_t]? =
                  some (⇓cris (Tau afterCall_t)) := by
              simp only [List.getElem?_set_self Hlen_t, Option.some.injEq,
                afterGuarantee_t, afterCall_t]
              rw [SRed.bind]
              rw [Sch.yieldCall]
              rw [SRed.call]
              rw [SBRed.bind]
              rw [SBRed.tau]
              rw [itreeS.bind_tau]
              rw [show PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
                  (fname.funid (fn_name SchHdr.yield)) = none by
                exact Iris.Std.lookup_empty]
              simp only [SModTr.HoareCall]
              unfold SModTr.triggerCall itreeS.trigger ITree.trigger
              rw [SBRed.vis]
              rw [itreeS.bind_tau]
              simp only [subevent_call_cris_eq, msk_scp, msk_true, SB.msk_default,
                Bool.true_or, Bool.cond_true, SRed.bind, option_Assume_sred, SBRed.ret,
                itreeS.bind_bind]
            refine gsim_tau_src (Hi := Htid_s_tau2) ?_
            refine gsim_tau_tgt (Hi := Htid_t_tau2) ?_
            repeat rw [List.set_set]
            let callCont_s : Any.t.{g+1} →
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              fun _ =>
                ⇓sb(msk_scp scp msk_true)
                  (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) N)) ;;;
                k_s
            have Htid_s_call :
                (tp_s.set tid_s (⇓cris afterCall_s))[tid_s]? =
                  some (⇓cris
                    (crisCall (fn_name SchHdr.yield.{g}) Sch.yieldArg callCont_s)) := by
              simp only [List.getElem?_set_self Hlen_s, Option.some.injEq,
                afterCall_s, callCont_s]
              rw [Sch.yieldCall]
            refine gsim_Call_src (Hi := Htid_s_call) ?_
            have Hsrc_callThread :
                callThreadCont
                  (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
                  tid_s (tp_s.set tid_s (⇓cris afterCall_s))
                  (yieldSrcState ths mtid_s st_ctx, res_s1)
                  (fn_name SchHdr.yield.{g}) Sch.yieldArg callCont_s =
                interpThread
                  (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
                  tid_s
                  ((tp_s.set tid_s (⇓cris afterCall_s)).set tid_s
                    (ITree.bind
                      ((yield (Γ := Γ) (α := α) (β := β) (τ := τ) msk)
                        Sch.yieldArg)
                      (fun x : lmodThreadRet.{g+1} =>
                        Tau (⇓cris (callCont_s x)))))
                  (yieldSrcState ths mtid_s st_ctx, res_s1) := by
              unfold callThreadCont interpThread
              rw [prog_s_yield (Γ := Γ) (α := α) (β := β) (τ := τ)
                (mn := mn) (msk := msk) (jobs := jobs) ctx rs_s Hwfsrc]
              simp [unwrapU, itreeS.bind_ret_l]
            rw [Hsrc_callThread]
            let callCont_t : Any.t.{g+1} →
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              fun _ =>
                ⇓sb(msk_scp scp msk_true)
                  (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                    SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) N)) ;;;
                k_t
            have Htid_t_call :
                (tp_t.set tid_t (⇓cris afterCall_t))[tid_t]? =
                  some (⇓cris
                    (crisCall (fn_name SchHdr.yield.{g}) Sch.yieldArg callCont_t)) := by
              simp only [List.getElem?_set_self Hlen_t, Option.some.injEq,
                afterCall_t, callCont_t]
              rw [Sch.yieldCall]
            refine gsim_Call_tgt (Hi := Htid_t_call) ?_
            rw [List.set_set]
            have Htgt_callThread :
                callThreadCont
                  (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
                  tid_t (tp_t.set tid_t (⇓cris afterCall_t))
                  (yieldTgtState ths mtid_t st_ctx, res_t1)
                  (fn_name SchHdr.yield.{g}) Sch.yieldArg callCont_t =
                interpThread
                  (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
                  tid_t
                  ((tp_t.set tid_t (⇓cris afterCall_t)).set tid_t
                    (ITree.bind
                      ((yield (Γ := Γ) (α := α) (β := β) (τ := τ) msk)
                        Sch.yieldArg)
                      (fun x : lmodThreadRet.{g+1} =>
                        Tau (⇓cris (callCont_t x)))))
                  (yieldTgtState ths mtid_t st_ctx, res_t1) := by
              unfold callThreadCont interpThread
              rw [prog_t_yield (Γ := Γ) (α := α) (β := β) (τ := τ)
                (mn := mn) (msk := msk) (jobs := jobs) ctx rs_t Hwftgt]
              simp [unwrapU, itreeS.bind_ret_l]
            rw [Htgt_callThread]
            rw [List.set_set]
            let yieldAfter_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(CFilter.msk_filter_out msk
                  (msk_real (msk_scp SchI.scopes msk_true)))
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
                    (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
                    Sch.yieldArg)) ;;
              Tau (callCont_s x)
            have Htid_s_yield_tau :
                (tp_s.set tid_s
                  (ITree.bind
                    ((yield (Γ := Γ) (α := α) (β := β) (τ := τ) msk)
                      Sch.yieldArg)
                    (fun x : lmodThreadRet.{g+1} =>
                      Tau (⇓cris (callCont_s x)))))[tid_s]? =
                  some (⇓cris (Tau yieldAfter_s)) := by
              simp [List.getElem?_set_self Hlen_s, yieldAfter_s, yield, SBRed.tau,
                crisTrans_tau, itreeS.bind_tau, itreeS.bind_bind]
              congr
              unfold crisTrans
              rw [Red.bind]
              simp [Red.tau]
            refine gsim_tau_src (Hi := Htid_s_yield_tau) ?_
            repeat rw [List.set_set]
            let yieldAfter_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(CFilter.msk_filter_out msk
                  (msk_real (msk_scp SchI.scopes msk_true)))
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
                    (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
                    Sch.yieldArg)) ;;
              Tau (callCont_t x)
            have Htid_t_yield_tau :
                (tp_t.set tid_t
                  (ITree.bind
                    ((yield (Γ := Γ) (α := α) (β := β) (τ := τ) msk)
                      Sch.yieldArg)
                    (fun x : lmodThreadRet.{g+1} =>
                      Tau (⇓cris (callCont_t x)))))[tid_t]? =
                  some (⇓cris (Tau yieldAfter_t)) := by
              simp [List.getElem?_set_self Hlen_t, yieldAfter_t, yield, SBRed.tau,
                crisTrans_tau, itreeS.bind_tau, itreeS.bind_bind]
              congr
              unfold crisTrans
              rw [Red.bind]
              simp [Red.tau]
            refine gsim_tau_tgt (Hi := Htid_t_yield_tau) ?_
            repeat rw [List.set_set]
            let schedYieldAfterThs : thpool.{g} →
                itree (crisE.{g+1} «Σ») SchUnit.{g} :=
              fun ths0 =>
                tid <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                  EventNat.{g+1} callE.GetTid ;;
                mtid <- cgetU (E := crisE.{g+1} «Σ») (T := SchNat.{g})
                  SchI.v_tid ;;
                (match ths0[mtid.down]? with
                | some (stid, _) =>
                    if stid = tid.down then
                      Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                    else
                      triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                | none => triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ths0 ;;
                cput (E := crisE.{g+1} «Σ») SchI.v_tid
                  (ULift.up p.1 : SchNat.{g}) ;;;
                trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                  EventUnit.{g+1} (callE.Yield p.2) ;;;
                Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g}) (ULift.up ())
            let schedYieldAfterThsAny_t : Any.t.{g+1} →
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              fun v =>
                x <- ⇓sb(CFilter.msk_filter_out msk
                    (msk_real (msk_scp SchI.scopes msk_true)))
                  (SModTr.trans (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g+1} «Σ»)
                    (vret <-
                      (ths0 <- unwrapU (E := crisE.{g+1} «Σ»)
                        (X := thpool.{g}) (Any.downcast (T := thpool.{g}) v) ;;
                        schedYieldAfterThs ths0) ;;
                     Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                      (Any.upcast (T := SchUnit.{g}) vret))) ;;
                Tau (callCont_t x)
            refine gsim_SGet_tgt (key := SchI.v_ths)
              (k := schedYieldAfterThsAny_t)
              (st_t := yieldTgtState ths mtid_t st_ctx)
              (rs_t := res_t1) (Hin := ?_) Hst_tgt ?_
            · simp [List.getElem?_set_self Hlen_t, yieldAfter_t, cfunU,
                Sch.yieldArg, SchI.yield, cgetU, Any.upcast_downcast, unwrapU,
                itreeS.bind_ret_l, itreeS.bind_bind]
              rw [SRed.bind]
              rw [SRed.pg]
              rw [SBRed.bind]
              unfold itreeS.trigger ITree.trigger
              rw [SBRed.vis]
              simp [CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
                subevent_pg_cris_eq, SchI.scopes, SchI.v_ths, sf, bool_decide_True,
                crisSGet, schedYieldAfterThsAny_t, schedYieldAfterThs, unwrapU,
                cgetU, itreeS.trigger, ITree.trigger, SBRed.ret, itreeS.bind_bind,
                itreeS.bind_ret_l]
              rw [itreeS.bind_vis]
              rw [itreeS.bind_vis]
              rfl
            ·
              have Hths_t :
                  stateGetDefault (yieldTgtState ths mtid_t st_ctx) SchI.v_ths =
                    Any.upcast (T := thpool.{g}) ths :=
                yieldTgtState_get_v_ths ths mtid_t st_ctx Hst_tgt
              let afterGetTid_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
                x <- ⇓sb(CFilter.msk_filter_out msk
                    (msk_real (msk_scp SchI.scopes msk_true)))
                  (ITree.bind (SModTr.HoareGetTid («Σ» := «Σ»)
                      (∅ : specmap.{g+1} «Σ»).2 none)
                    (fun tid : EventNat.{g+1} =>
                      SModTr.trans (Γ := Γ) (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (vret <-
                          (mtid <- cgetU (E := crisE.{g+1} «Σ»)
                            (T := SchNat.{g}) SchI.v_tid ;;
                          (match ths[mtid.down]? with
                          | some (stid, _) =>
                              if stid = tid.down then
                                Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                              else
                                triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                          | none =>
                              triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                          p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) ths ;;
                          cput (E := crisE.{g+1} «Σ») SchI.v_tid
                            (ULift.up p.1 : SchNat.{g}) ;;;
                          trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                            EventUnit.{g+1} (callE.Yield p.2) ;;;
                          Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                            (ULift.up ())) ;;
                         Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                          (Any.upcast (T := SchUnit.{g}) vret)))) ;;
                Tau (callCont_t x)
              have Htid_t_gettid_tau :
                  ((tp_t.set tid_t (⇓cris yieldAfter_t)).set tid_t
                    (⇓cris (schedYieldAfterThsAny_t
                      (stateGetDefault
                        (yieldTgtState ths mtid_t st_ctx)
                        SchI.v_ths))))[tid_t]? =
                    some (⇓cris (Tau afterGetTid_t)) := by
                simp [List.getElem?_set_self Hlen_t, Hths_t,
                  schedYieldAfterThsAny_t, schedYieldAfterThs,
                  Any.upcast_downcast, unwrapU, itreeS.bind_ret_l,
                  itreeS.bind_bind, afterGetTid_t]
                rw [SRed.bind]
                rw [SRed.gettid]
                simp [SBRed.bind, SBRed.tau, itreeS.bind_tau]
              refine gsim_tau_tgt (Hi := Htid_t_gettid_tau) ?_
              rw [List.set_set]
              let schedYieldAfterThsAny_s : Any.t.{g+1} →
                  Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
                fun v =>
                  x <- ⇓sb(CFilter.msk_filter_out msk
                      (msk_real (msk_scp SchI.scopes msk_true)))
                    (SModTr.trans (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (vret <-
                        (ths0 <- unwrapU (E := crisE.{g+1} «Σ»)
                          (X := thpool.{g}) (Any.downcast (T := thpool.{g}) v) ;;
                          schedYieldAfterThs ths0) ;;
                       Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                        (Any.upcast (T := SchUnit.{g}) vret))) ;;
                  Tau (callCont_s x)
              refine gsim_SGet_src (key := SchI.v_ths)
                (k := schedYieldAfterThsAny_s)
                (st_s := yieldSrcState ths mtid_s st_ctx)
                (rs_s := res_s1) (Hin := ?_) Hst_src ?_
              · simp [List.getElem?_set_self Hlen_s, yieldAfter_s, cfunU,
                  Sch.yieldArg, SchI.yield, cgetU, Any.upcast_downcast, unwrapU,
                  itreeS.bind_ret_l, itreeS.bind_bind]
                rw [SRed.bind]
                rw [SRed.pg]
                rw [SBRed.bind]
                unfold itreeS.trigger ITree.trigger
                rw [SBRed.vis]
                simp [CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
                  subevent_pg_cris_eq, SchI.scopes, SchI.v_ths, sf, bool_decide_True,
                  crisSGet, schedYieldAfterThsAny_s, schedYieldAfterThs, unwrapU,
                  cgetU, itreeS.trigger, ITree.trigger, SBRed.ret, itreeS.bind_bind,
                  itreeS.bind_ret_l]
                rw [itreeS.bind_vis]
                rw [itreeS.bind_vis]
                rfl
              ·
                have Hths_s :
                    stateGetDefault (yieldSrcState ths mtid_s st_ctx) SchI.v_ths =
                      Any.upcast (T := thpool.{g}) ths := by
                  unfold stateGetDefault yieldSrcState
                  have Hsch_ths :
                      PartialMap.get?
                        (({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
                            SchI.v_tid #
                              Any.upcast (T := SchNat.{g}) (ULift.up mtid_s)]}
                          : GMap key (Option Any.t.{g+1}))) SchI.v_ths =
                        some (some (Any.upcast (T := thpool.{g}) ths)) := by
                    rw [Iris.Std.LawfulPartialMap.ofList_cons]
                    rw [Iris.Std.lookup_insert]
                  have Hctx_none : PartialMap.get? st_ctx SchI.v_ths = none := by
                    cases hctx : PartialMap.get? st_ctx SchI.v_ths with
                    | none => rfl
                    | some _ =>
                        have hbad : (none : Option Any.t.{g+1}).isSome = true :=
                          Hst_src SchI.v_ths none (by
                            rw [lookup_union_with_uwnd, Hsch_ths, hctx]
                            rfl)
                        cases hbad
                  rw [lookup_union_with_uwnd, Hsch_ths, Hctx_none]
                let afterGetTid_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
                  x <- ⇓sb(CFilter.msk_filter_out msk
                      (msk_real (msk_scp SchI.scopes msk_true)))
                    (ITree.bind (SModTr.HoareGetTid («Σ» := «Σ»)
                        (∅ : specmap.{g+1} «Σ»).2 none)
                      (fun tid : EventNat.{g+1} =>
                        SModTr.trans (Γ := Γ) (α := α) (β := β)
                          (∅ : specmap.{g+1} «Σ»)
                          (vret <-
                            (mtid <- cgetU (E := crisE.{g+1} «Σ»)
                              (T := SchNat.{g}) SchI.v_tid ;;
                            (match ths[mtid.down]? with
                            | some (stid, _) =>
                                if stid = tid.down then
                                  Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                                else
                                  triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                            | none =>
                                triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                            p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α)
                              (β := β) ths ;;
                            cput (E := crisE.{g+1} «Σ») SchI.v_tid
                              (ULift.up p.1 : SchNat.{g}) ;;;
                            trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                              EventUnit.{g+1} (callE.Yield p.2) ;;;
                            Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                              (ULift.up ())) ;;
                           Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                            (Any.upcast (T := SchUnit.{g}) vret)))) ;;
                  Tau (callCont_s x)
                have Htid_s_gettid_tau :
                    ((tp_s.set tid_s (⇓cris yieldAfter_s)).set tid_s
                      (⇓cris (schedYieldAfterThsAny_s
                        (stateGetDefault (yieldSrcState ths mtid_s st_ctx)
                          SchI.v_ths))))[tid_s]? =
                      some (⇓cris (Tau afterGetTid_s)) := by
                  simp [List.getElem?_set_self Hlen_s, Hths_s,
                    schedYieldAfterThsAny_s, schedYieldAfterThs,
                    Any.upcast_downcast, unwrapU, itreeS.bind_ret_l,
                    itreeS.bind_bind, afterGetTid_s]
                  rw [SRed.bind]
                  rw [SRed.gettid]
                  simp [SBRed.bind, SBRed.tau, itreeS.bind_tau]
                refine gsim_tau_src (Hi := Htid_s_gettid_tau) ?_
                rw [List.set_set]
                let afterTid_s : Nat →
                    Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
                  fun tid =>
                    x <- ⇓sb(CFilter.msk_filter_out msk
                        (msk_real (msk_scp SchI.scopes msk_true)))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (vret <-
                          (mtid <- cgetU (E := crisE.{g+1} «Σ»)
                            (T := SchNat.{g}) SchI.v_tid ;;
                          (match ths[mtid.down]? with
                          | some (stid, _) =>
                              if stid = tid then
                                Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                              else
                                triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                          | none =>
                              triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                          p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) ths ;;
                          cput (E := crisE.{g+1} «Σ») SchI.v_tid
                            (ULift.up p.1 : SchNat.{g}) ;;;
                          trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                            EventUnit.{g+1} (callE.Yield p.2) ;;;
                          Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                            (ULift.up ())) ;;
                         Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                          (Any.upcast (T := SchUnit.{g}) vret))) ;;
                    Tau (callCont_s x)
                have Htid_s_gettid :
                    ((tp_s.set tid_s (⇓cris yieldAfter_s)).set tid_s
                      (⇓cris afterGetTid_s))[tid_s]? =
                      some (⇓cris (crisGetTid afterTid_s)) := by
                  simp [afterGetTid_s, afterTid_s, SModTr.HoareGetTid,
                    SModTr.triggerGetTid, crisGetTid, crisCallCore,
                    itreeS.trigger, ITree.trigger, SBRed.bind, SBRed.vis,
                    CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
                    subevent_call_cris_eq, itreeS.bind_bind, itreeS.bind_ret_l,
                    List.getElem?_set_self Hlen_s]
                  have hmask : msk_true EventNat.{g+1}
                      (sum1.inr1 (sum1.inl1 callE.GetTid) :
                        crisE.{g+1} «Σ» EventNat.{g+1}) = true := rfl
                  simp [hmask, SBRed.ret]
                let afterTid_t : Nat →
                    Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
                  fun tid =>
                    x <- ⇓sb(CFilter.msk_filter_out msk
                        (msk_real (msk_scp SchI.scopes msk_true)))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (vret <-
                          (mtid <- cgetU (E := crisE.{g+1} «Σ»)
                            (T := SchNat.{g}) SchI.v_tid ;;
                          (match ths[mtid.down]? with
                          | some (stid, _) =>
                              if stid = tid then
                                Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                              else
                                triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                          | none =>
                              triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                          p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) ths ;;
                          cput (E := crisE.{g+1} «Σ») SchI.v_tid
                            (ULift.up p.1 : SchNat.{g}) ;;;
                          trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                            EventUnit.{g+1} (callE.Yield p.2) ;;;
                          Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                            (ULift.up ())) ;;
                         Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                          (Any.upcast (T := SchUnit.{g}) vret))) ;;
                    Tau (callCont_t x)
                have Htid_t_gettid :
                    ((tp_t.set tid_t (⇓cris yieldAfter_t)).set tid_t
                      (⇓cris afterGetTid_t))[tid_t]? =
                      some (⇓cris (crisGetTid afterTid_t)) := by
                  simp [afterGetTid_t, afterTid_t, SModTr.HoareGetTid,
                    SModTr.triggerGetTid, crisGetTid, crisCallCore,
                    itreeS.trigger, ITree.trigger, SBRed.bind, SBRed.vis,
                    CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
                    subevent_call_cris_eq, itreeS.bind_bind, itreeS.bind_ret_l,
                    List.getElem?_set_self Hlen_t]
                  have hmask : msk_true EventNat.{g+1}
                      (sum1.inr1 (sum1.inl1 callE.GetTid) :
                        crisE.{g+1} «Σ» EventNat.{g+1}) = true := rfl
                  simp [hmask, SBRed.ret]
                refine gsim_GetTid_src (k := afterTid_s) (Hi := Htid_s_gettid) ?_
                refine gsim_GetTid_tgt (k := afterTid_t) (Hi := Htid_t_gettid) ?_
                let afterVtid_t (tid : Nat) :
                    Any.t.{g+1} →
                      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
                  fun v =>
                    x <- ⇓sb(CFilter.msk_filter_out msk
                        (msk_real (msk_scp SchI.scopes msk_true)))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (vret <-
                          (mtid <- unwrapU (E := crisE.{g+1} «Σ»)
                            (X := SchNat.{g}) (Any.downcast (T := SchNat.{g}) v) ;;
                          (match ths[mtid.down]? with
                          | some (stid, _) =>
                              if stid = tid then
                                Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                              else
                                triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                          | none =>
                              triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                          p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) ths ;;
                          cput (E := crisE.{g+1} «Σ») SchI.v_tid
                            (ULift.up p.1 : SchNat.{g}) ;;;
                          trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                            EventUnit.{g+1} (callE.Yield p.2) ;;;
                          Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                            (ULift.up ())) ;;
                         Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                          (Any.upcast (T := SchUnit.{g}) vret))) ;;
                    Tau (callCont_t x)
                let afterVtid_s (tid : Nat) :
                    Any.t.{g+1} →
                      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
                  fun v =>
                    x <- ⇓sb(CFilter.msk_filter_out msk
                        (msk_real (msk_scp SchI.scopes msk_true)))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β)
                        (∅ : specmap.{g+1} «Σ»)
                        (vret <-
                          (mtid <- unwrapU (E := crisE.{g+1} «Σ»)
                            (X := SchNat.{g}) (Any.downcast (T := SchNat.{g}) v) ;;
                          (match ths[mtid.down]? with
                          | some (stid, _) =>
                              if stid = tid then
                                Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                              else
                                triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
                          | none =>
                              triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
                          p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) ths ;;
                          cput (E := crisE.{g+1} «Σ») SchI.v_tid
                            (ULift.up p.1 : SchNat.{g}) ;;;
                          trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                            EventUnit.{g+1} (callE.Yield p.2) ;;;
                          Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                            (ULift.up ())) ;;
                         Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                          (Any.upcast (T := SchUnit.{g}) vret))) ;;
                    Tau (callCont_s x)
                have Htid_t_sget :
                    ((((tp_t.set tid_t (⇓cris yieldAfter_t)).set tid_t
                        (⇓cris afterGetTid_t)).set tid_t
                        (⇓cris (afterTid_t tid_t))))[tid_t]? =
                      some (⇓cris (crisSGet SchI.v_tid (afterVtid_t tid_t))) := by
                  simp [List.getElem?_set_self Hlen_t, afterTid_t, afterVtid_t,
                    cgetU, itreeS.bind_bind, itreeS.bind_ret_l]
                  rw [SRed.bind]
                  rw [SRed.pg]
                  rw [SBRed.bind]
                  unfold itreeS.trigger ITree.trigger
                  rw [SBRed.vis]
                  simp [CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
                    subevent_pg_cris_eq, SchI.scopes, SchI.v_tid, sf,
                    bool_decide_True, crisSGet, unwrapU, itreeS.trigger,
                    ITree.trigger, SBRed.ret, itreeS.bind_bind]
                have Htid_s_sget :
                    ((((tp_s.set tid_s (⇓cris yieldAfter_s)).set tid_s
                        (⇓cris afterGetTid_s)).set tid_s
                        (⇓cris (afterTid_s tid_s))))[tid_s]? =
                      some (⇓cris (crisSGet SchI.v_tid (afterVtid_s tid_s))) := by
                  simp [List.getElem?_set_self Hlen_s, afterTid_s, afterVtid_s,
                    cgetU, itreeS.bind_bind, itreeS.bind_ret_l]
                  rw [SRed.bind]
                  rw [SRed.pg]
                  rw [SBRed.bind]
                  unfold itreeS.trigger ITree.trigger
                  rw [SBRed.vis]
                  simp [CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
                    subevent_pg_cris_eq, SchI.scopes, SchI.v_tid, sf,
                    bool_decide_True, crisSGet, unwrapU, itreeS.trigger,
                    ITree.trigger, SBRed.ret, itreeS.bind_bind]
                have Hvtid_t :
                    stateGetDefault (yieldTgtState ths mtid_t st_ctx)
                        SchI.v_tid =
                      Any.upcast (T := SchNat.{g}) (ULift.up mtid_t) :=
                  yieldTgtState_get_v_tid ths mtid_t st_ctx Hst_tgt
                have Hvtid_s :
                    stateGetDefault (yieldSrcState ths mtid_s st_ctx) SchI.v_tid =
                    Any.upcast (T := SchNat.{g}) (ULift.up mtid_s) := by
                  unfold stateGetDefault yieldSrcState
                  have Hsch_tid :
                      PartialMap.get?
                        (({[SchI.v_ths # Any.upcast (T := thpool.{g}) ths ;
                            SchI.v_tid #
                              Any.upcast (T := SchNat.{g}) (ULift.up mtid_s)]}
                          : GMap key (Option Any.t.{g+1}))) SchI.v_tid =
                        some (some (Any.upcast (T := SchNat.{g})
                          (ULift.up mtid_s))) := by
                    rw [Iris.Std.LawfulPartialMap.ofList_cons]
                    rw [Iris.Std.lookup_insert_ne (by
                      unfold SchI.v_ths SchI.v_tid sf
                      intro h
                      simp at h)]
                    rw [Iris.Std.LawfulPartialMap.ofList_cons]
                    rw [Iris.Std.lookup_insert]
                  have Hctx_none : PartialMap.get? st_ctx SchI.v_tid = none := by
                    cases hctx : PartialMap.get? st_ctx SchI.v_tid with
                    | none => rfl
                    | some _ =>
                        have hbad : (none : Option Any.t.{g+1}).isSome = true :=
                          Hst_src SchI.v_tid none (by
                            rw [lookup_union_with_uwnd, Hsch_tid, hctx]
                            rfl)
                        cases hbad
                  rw [lookup_union_with_uwnd, Hsch_tid, Hctx_none]
                refine gsim_SGet_tgt (key := SchI.v_tid) (k := afterVtid_t tid_t)
                  (st_t := yieldTgtState ths mtid_t st_ctx)
                  (rs_t := res_t1) (Hin := Htid_t_sget) Hst_tgt ?_
                refine gsim_SGet_src (key := SchI.v_tid) (k := afterVtid_s tid_s)
                  (st_s := yieldSrcState ths mtid_s st_ctx)
                  (rs_s := res_s1) (Hin := Htid_s_sget) Hst_src ?_
                repeat rw [List.set_set]
                rw [Hvtid_t, Hvtid_s]
                simp [afterVtid_t, afterVtid_s, Any.upcast_downcast, unwrapU,
                  itreeS.bind_ret_l, itreeS.bind_bind]
                have Hdown_s :
                    Any.downcast (T := SchNat.{g})
                      (Any.upcast (T := SchNat.{g})
                        (ULift.up mtid_s : SchNat.{g})) =
                      some (ULift.up mtid_s : SchNat.{g}) := by
                  exact Any.upcast_downcast (ULift.up mtid_s : SchNat.{g})
                rw [Hdown_s]
                rw [itreeS.bind_ret_l (x := (ULift.up mtid_s : SchNat.{g}))]
                cases hmtid_s : ths[mtid_s]? with
                | none =>
                    refine gsim_Take_src (X := EventProp.{g+1} False)
                      (k := fun h => False.elim h.down.down) (Hi := ?_) ?_
                    · simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
                      simp [triggerUB, unwrapU, impossibleU_bind]
                      rw [smod_impossibleU_eq (Γ := Γ) (α := α) (β := β)
                        (sp := (∅ : specmap.{g+1} «Σ»))]
                      rw [sandbox_impossibleU_eq
                        (msk := CFilter.msk_filter_out msk
                          (msk_real (msk_scp SchI.scopes msk_true)))]
                      rw [impossibleU_bind]
                      unfold impossibleU crisTake crisCore
                      rfl
                    · intro h
                      exact False.elim h.down.down
                | some entry =>
                    cases entry with
                    | mk stid_s tret_s =>
                        by_cases Hstid_s : stid_s = tid_s
                        · subst stid_s
                          simp [hmtid_s]
                          have Hmtid_s :
                              (List.map Prod.fst ths)[mtid_s]? = some tid_s := by
                            rw [List.getElem?_map, hmtid_s]
                            rfl
                          rcases Hk2 Hmtid_s with ⟨Hmtid_t, Hk2⟩
                          cases hmtid_t : ths[mtid_t]? with
                          | none =>
                              rw [List.getElem?_map, hmtid_t] at Hmtid_t
                              contradiction
                          | some entry_t =>
                              cases entry_t with
                              | mk stid_t tret_t =>
                                  rw [List.getElem?_map, hmtid_t] at Hmtid_t
                                  cases Hmtid_t
                                  repeat rw [ite_eq_left rfl]
                                  simp only [itreeS.bind_ret_l]
                                  let k_chooseIndex_t :
                                      chooseIndexPayload.{g} ths →
                                        Citree.{g+1} (crisE.{g+1} «Σ»)
                                          Any.t.{g+1} :=
                                    fun p =>
                                      x <- ⇓sb(CFilter.msk_filter_out msk
                                          (msk_real
                                            (msk_scp SchI.scopes msk_true)))
                                        (SModTr.trans (Γ := Γ) (α := α)
                                          (β := β) (∅ : specmap.{g+1} «Σ»)
                                          (vret <-
                                            ((cput (E := crisE.{g+1} «Σ»)
                                                  SchI.v_tid
                                                  (ULift.up p.down.val.1 :
                                                    SchNat.{g})
                                                : itree (crisE.{g+1} «Σ») Unit) ;;;
                                              trigger (E := callE.{g+1})
                                                (F := crisE.{g+1} «Σ»)
                                                EventUnit.{g+1}
                                                (callE.Yield p.down.val.2) ;;;
                                              Ret (E := crisE.{g+1} «Σ»)
                                                (R := SchUnit.{g})
                                                (ULift.up ())) ;;
                                            Ret (E := crisE.{g+1} «Σ»)
                                              (R := Any.t.{g+1})
                                              (Any.upcast (T := SchUnit.{g})
                                                vret))) ;;
                                      Tau (callCont_t x)
                                  let k_chooseIndex_s :
                                      chooseIndexPayload.{g} ths →
                                        Citree.{g+1} (crisE.{g+1} «Σ»)
                                          Any.t.{g+1} :=
                                    fun p =>
                                      x <- ⇓sb(CFilter.msk_filter_out msk
                                          (msk_real
                                            (msk_scp SchI.scopes msk_true)))
                                        (SModTr.trans (Γ := Γ) (α := α)
                                          (β := β) (∅ : specmap.{g+1} «Σ»)
                                          (vret <-
                                            ((cput (E := crisE.{g+1} «Σ»)
                                                  SchI.v_tid
                                                  (ULift.up p.down.val.1 :
                                                    SchNat.{g})
                                                : itree (crisE.{g+1} «Σ») Unit) ;;;
                                              trigger (E := callE.{g+1})
                                                (F := crisE.{g+1} «Σ»)
                                                EventUnit.{g+1}
                                                (callE.Yield p.down.val.2) ;;;
                                              Ret (E := crisE.{g+1} «Σ»)
                                                (R := SchUnit.{g})
                                                (ULift.up ())) ;;
                                            Ret (E := crisE.{g+1} «Σ»)
                                              (R := Any.t.{g+1})
                                              (Any.upcast (T := SchUnit.{g})
                                                vret))) ;;
                                      Tau (callCont_s x)
                                  refine gsim_Choose_tgt
                                    (X := chooseIndexPayload.{g} ths)
                                    (k := k_chooseIndex_t) (Hi := ?_) ?_
                                  · simp only [List.getElem?_set_self Hlen_t,
                                      Option.some.injEq]
                                    simp only [k_chooseIndex_t, choose_index,
                                      crisChoose, crisCore, cput,
                                      itreeS.trigger, ITree.trigger,
                                      itreeS.bind_bind, itreeS.bind_ret_l]
                                    rw [SRed.bind]
                                    rw [SBRed.bind]
                                    simp only [ite_true]
                                    rw [SRed.ret]
                                    rw [SBRed.ret]
                                    simp only [itreeS.bind_ret_l]
                                    rw [SRed.bind]
                                    rw [SRed.vis_coreE]
                                    rw [SBRed.bind]
                                    rw [SBRed.vis]
                                    simp [CFilter.msk_filter_out, msk_real,
                                      msk_scp, SB.msk_default,
                                      subevent_core_cris_eq, SchI.scopes,
                                      bool_decide_True, SRed.ret, SBRed.ret,
                                      subevent_pg_cris_eq, SchI.v_tid, sf]
                                    rw [itreeS.bind_bind]
                                  · intro p_t1
                                    rw [List.set_set]
                                    cases p_t1 with
                                    | up p_t1 =>
                                    cases p_t1 with
                                    | mk pair_t Hmtid_t1 =>
                                    cases pair_t with
                                    | mk mtid_t1 stid_t1 =>
                                    have Hmtid_t1' :
                                        (List.map Prod.fst ths)[mtid_t1]? =
                                          some stid_t1 := by
                                      simpa using Hmtid_t1
                                    rcases Hk2 mtid_t1 stid_t1 Hmtid_t1' with
                                      ⟨mtid_s1, stid_s1, Hmtid_s1, Hcont⟩
                                    refine gsim_Choose_src
                                      (X := chooseIndexPayload.{g} ths)
                                      (k := k_chooseIndex_s) (Hi := ?_) ?_
                                    · simp only [List.getElem?_set_self Hlen_s,
                                        Option.some.injEq]
                                      simp only [k_chooseIndex_s, choose_index,
                                        crisChoose, crisCore, cput,
                                        itreeS.trigger, ITree.trigger,
                                        itreeS.bind_bind, itreeS.bind_ret_l]
                                      rw [SRed.bind]
                                      rw [SRed.vis_coreE]
                                      rw [SBRed.bind]
                                      rw [SBRed.vis]
                                      simp [CFilter.msk_filter_out, msk_real,
                                        msk_scp, SB.msk_default,
                                        subevent_core_cris_eq, SchI.scopes,
                                        bool_decide_True, SRed.ret, SBRed.ret,
                                        subevent_pg_cris_eq, SchI.v_tid, sf]
                                      rw [itreeS.bind_bind]
                                    · refine ⟨ULift.up
                                        ⟨(mtid_s1, stid_s1), Hmtid_s1⟩, ?_⟩
                                      rw [List.set_set]
                                      let k_afterSPut_t : Unit →
                                          Citree.{g+1} (crisE.{g+1} «Σ»)
                                            Any.t.{g+1} :=
                                        fun _ =>
                                          x <- ⇓sb(CFilter.msk_filter_out msk
                                              (msk_real
                                                (msk_scp SchI.scopes
                                                  msk_true)))
                                            (SModTr.trans (Γ := Γ) (α := α)
                                              (β := β)
                                              (∅ : specmap.{g+1} «Σ»)
                                              (vret <-
                                                ((Ret (E := crisE.{g+1} «Σ»)
                                                      (R := Unit) ()) ;;;
                                                  trigger (E := callE.{g+1})
                                                    (F := crisE.{g+1} «Σ»)
                                                    EventUnit.{g+1}
                                                    (callE.Yield stid_t1) ;;;
                                                  Ret (E := crisE.{g+1} «Σ»)
                                                    (R := SchUnit.{g})
                                                    (ULift.up ())) ;;
                                                Ret (E := crisE.{g+1} «Σ»)
                                                  (R := Any.t.{g+1})
                                                  (Any.upcast
                                                    (T := SchUnit.{g}) vret))) ;;
                                          Tau (callCont_t x)
                                      let k_afterSPut_s : Unit →
                                          Citree.{g+1} (crisE.{g+1} «Σ»)
                                            Any.t.{g+1} :=
                                        fun _ =>
                                          x <- ⇓sb(CFilter.msk_filter_out msk
                                              (msk_real
                                                (msk_scp SchI.scopes
                                                  msk_true)))
                                            (SModTr.trans (Γ := Γ) (α := α)
                                              (β := β)
                                              (∅ : specmap.{g+1} «Σ»)
                                              (vret <-
                                                ((Ret (E := crisE.{g+1} «Σ»)
                                                      (R := Unit) ()) ;;;
                                                  trigger (E := callE.{g+1})
                                                    (F := crisE.{g+1} «Σ»)
                                                    EventUnit.{g+1}
                                                    (callE.Yield stid_s1) ;;;
                                                  Ret (E := crisE.{g+1} «Σ»)
                                                    (R := SchUnit.{g})
                                                    (ULift.up ())) ;;
                                                Ret (E := crisE.{g+1} «Σ»)
                                                  (R := Any.t.{g+1})
                                                  (Any.upcast
                                                    (T := SchUnit.{g}) vret))) ;;
                                          Tau (callCont_s x)
                                      refine gsim_SPut_tgt (key := SchI.v_tid)
                                        (val := Any.upcast (T := SchNat.{g})
                                          (ULift.up mtid_t1))
                                        (k := k_afterSPut_t)
                                        (st_t := yieldTgtState ths mtid_t st_ctx)
                                        (rs_t := res_t1) (Hin := ?_) Hst_tgt ?_
                                      · simp only [List.getElem?_set_self
                                          Hlen_t, Option.some.injEq]
                                        simp only [k_chooseIndex_t,
                                          k_afterSPut_t, cput, crisSPut,
                                          itreeS.trigger, ITree.trigger,
                                          itreeS.bind_bind,
                                          itreeS.bind_ret_l]
                                        rw [SRed.bind]
                                        rw [SRed.vis_pgE]
                                        simp [SRed.ret, SBRed.bind, SBRed.vis,
                                          CFilter.msk_filter_out, msk_real,
                                          msk_scp, SB.msk_default,
                                          subevent_pg_cris_eq, SchI.scopes,
                                          SchI.v_tid, sf, bool_decide_True,
                                          SBRed.ret, itreeS.bind_bind]
                                      · refine gsim_SPut_src (key := SchI.v_tid)
                                          (val := Any.upcast (T := SchNat.{g})
                                            (ULift.up mtid_s1))
                                          (k := k_afterSPut_s)
                                          (st_s := yieldSrcState ths mtid_s
                                            st_ctx)
                                          (rs_s := res_s1) (Hin := ?_) Hst_src ?_
                                        · simp only [List.getElem?_set_self
                                            Hlen_s, Option.some.injEq]
                                          simp only [k_chooseIndex_s,
                                            k_afterSPut_s, cput, crisSPut,
                                            itreeS.trigger, ITree.trigger,
                                            itreeS.bind_bind,
                                            itreeS.bind_ret_l]
                                          rw [SRed.bind]
                                          rw [SRed.vis_pgE]
                                          simp [SRed.ret, SBRed.bind, SBRed.vis,
                                            CFilter.msk_filter_out, msk_real,
                                            msk_scp, SB.msk_default,
                                            subevent_pg_cris_eq, SchI.scopes,
                                            SchI.v_tid, sf, bool_decide_True,
                                            SBRed.ret, itreeS.bind_bind]
                                        · repeat rw [List.set_set]
                                          let afterYield_t :
                                            Citree.{g+1} (crisE.{g+1} «Σ»)
                                              Any.t.{g+1} :=
                                            x <- ⇓sb(CFilter.msk_filter_out msk
                                                (msk_real
                                                  (msk_scp SchI.scopes
                                                    msk_true)))
                                              (vret <- (ITree.bind
                                                (SModTr.triggerYield
                                                  («Σ» := «Σ») stid_t1)
                                                (fun _ : EventUnit.{g+1} =>
                                                  Ret (E := crisE.{g+1} «Σ»)
                                                    (R := SchUnit.{g})
                                                    (ULift.up ()))) ;;
                                                Ret (E := crisE.{g+1} «Σ»)
                                                  (R := Any.t.{g+1})
                                                  (Any.upcast
                                                    (T := SchUnit.{g}) vret)) ;;
                                            Tau (callCont_t x)
                                          let afterYield_s :
                                            Citree.{g+1} (crisE.{g+1} «Σ»)
                                              Any.t.{g+1} :=
                                            x <- ⇓sb(CFilter.msk_filter_out msk
                                                (msk_real
                                                  (msk_scp SchI.scopes
                                                    msk_true)))
                                              (vret <- (ITree.bind
                                                (SModTr.triggerYield
                                                  («Σ» := «Σ») stid_s1)
                                                (fun _ : EventUnit.{g+1} =>
                                                  Ret (E := crisE.{g+1} «Σ»)
                                                    (R := SchUnit.{g})
                                                    (ULift.up ()))) ;;
                                                Ret (E := crisE.{g+1} «Σ»)
                                                  (R := Any.t.{g+1})
                                                  (Any.upcast
                                                    (T := SchUnit.{g}) vret)) ;;
                                            Tau (callCont_s x)
                                          have Htid_s_afterSPut_tau :
                                              (tp_s.set tid_s
                                                (⇓cris (k_afterSPut_s ())))[tid_s]? =
                                                some (⇓cris (Tau afterYield_s)) := by
                                            simp [List.getElem?_set_self Hlen_s,
                                              k_afterSPut_s, afterYield_s,
                                              SRed.bind, SRed.ret,
                                              SRed.yield, SModTr.HoareYield,
                                              SBRed.bind, SBRed.tau,
                                              itreeS.bind_tau, itreeS.bind_bind,
                                              itreeS.bind_ret_l]
                                          have Htid_t_afterSPut_tau :
                                              (tp_t.set stid_t
                                                (⇓cris (k_afterSPut_t ())))[stid_t]? =
                                                some (⇓cris (Tau afterYield_t)) := by
                                            simp [List.getElem?_set_self Hlen_t,
                                              k_afterSPut_t, afterYield_t,
                                              SRed.bind, SRed.ret,
                                              SRed.yield, SModTr.HoareYield,
                                              SBRed.bind, SBRed.tau,
                                              itreeS.bind_tau, itreeS.bind_bind,
                                              itreeS.bind_ret_l]
                                          refine gsim_tau_src
                                            (Hi := Htid_s_afterSPut_tau) ?_
                                          repeat rw [List.set_set]
                                          refine gsim_tau_tgt
                                            (Hi := Htid_t_afterSPut_tau) ?_
                                          repeat rw [List.set_set]
                                          let k_afterYield_t : Unit →
                                              Citree.{g+1} (crisE.{g+1} «Σ»)
                                                Any.t.{g+1} :=
                                            fun _ => Tau (callCont_t
                                              (Any.upcast (T := SchUnit.{g})
                                                (ULift.up ())))
                                          let k_afterYield_s : Unit →
                                              Citree.{g+1} (crisE.{g+1} «Σ»)
                                                Any.t.{g+1} :=
                                            fun _ => Tau (callCont_s
                                              (Any.upcast (T := SchUnit.{g})
                                                (ULift.up ())))
                                          have Htid_s_yield :
                                              (tp_s.set tid_s
                                                (⇓cris afterYield_s))[tid_s]? =
                                                some (⇓cris
                                                  (crisYield stid_s1
                                                    k_afterYield_s)) := by
                                            simp [List.getElem?_set_self Hlen_s,
                                              afterYield_s, k_afterYield_s,
                                              SModTr.triggerYield, crisYield,
                                              crisCallCore, itreeS.trigger,
                                              ITree.trigger, SBRed.bind,
                                              SBRed.vis, SBRed.ret,
                                              CFilter.msk_filter_out, msk_real,
                                              msk_scp, subevent_call_cris_eq,
                                              SchI.scopes, msk_true,
                                              SB.msk_default, Bool.true_or,
                                              itreeS.bind_bind,
                                              itreeS.bind_ret_l]
                                          have Htid_t_yield :
                                              (tp_t.set stid_t
                                                (⇓cris afterYield_t))[stid_t]? =
                                                some (⇓cris
                                                  (crisYield stid_t1
                                                    k_afterYield_t)) := by
                                            simp [List.getElem?_set_self Hlen_t,
                                              afterYield_t, k_afterYield_t,
                                              SModTr.triggerYield, crisYield,
                                              crisCallCore, itreeS.trigger,
                                              ITree.trigger, SBRed.bind,
                                              SBRed.vis, SBRed.ret,
                                              CFilter.msk_filter_out, msk_real,
                                              msk_scp, subevent_call_cris_eq,
                                              SchI.scopes, msk_true,
                                              SB.msk_default, Bool.true_or,
                                              itreeS.bind_bind,
                                              itreeS.bind_ret_l]
                                          refine gsim_Yield_src
                                            (tid_s2 := stid_s1)
                                            (Hi := Htid_s_yield) ?_
                                          rw [List.set_set]
                                          refine CRIS.gsim_Yield_tgt
                                            (tid_t2 := stid_t1)
                                            (Hi := Htid_t_yield) ?_
                                          rw [List.set_set]
                                          rw [yieldSrcState_insert_v_tid
                                            (ths := ths) (mtid0 := mtid_s)
                                            (mtid1 := mtid_s1)
                                            (st_ctx := st_ctx) Hst_src]
                                          rw [yieldTgtState_insert_v_tid
                                            (ths := ths) (mtid0 := mtid_t)
                                            (mtid1 := mtid_t1)
                                            (st_ctx := st_ctx) Hst_tgt]
                                          simp [k_afterYield_s, k_afterYield_t,
                                            callCont_s, callCont_t]
                                          exact Paco.gpaco7_mon
                                            (Hcont res_t1 res_s1 Hres_s1 Hr1)
                                            (by
                                              intro R0 R1 RR0 ps0 pt0 isrc itgt h
                                              exact h)
                                            LEg
                        · refine gsim_Take_src (X := EventProp.{g+1} False)
                            (k := fun h => False.elim h.down.down) (Hi := ?_) ?_
                          · simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
                            rw [ite_eq_right Hstid_s]
                            simp [triggerUB, unwrapU, impossibleU_bind]
                            rw [smod_impossibleU_eq (Γ := Γ) (α := α) (β := β)
                              (sp := (∅ : specmap.{g+1} «Σ»))]
                            rw [sandbox_impossibleU_eq
                              (msk := CFilter.msk_filter_out msk
                                (msk_real (msk_scp SchI.scopes msk_true)))]
                            rw [impossibleU_bind]
                            unfold impossibleU crisTake crisCore
                            rfl
                          · intro h
                            exact False.elim h.down.down
  case a =>
    refine ⟨rfl, rfl, HEq.rfl, res_t, res_s, p_s, p_t, tp_s, tp_t, rfl, rfl,
      HEq.rfl, HEq.rfl, Hst_src, Hst_tgt, Hres, Hr, Htid_s, Htid_t, Hk, Hk2⟩

theorem gsim_yield_namespace_src_none (N : Option Namespace)
    {r gp : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (st_s : GMap key (Option Any.t.{g+1}))
    (prog_s : lmodProg.{g+1} «Σ»)
    (tid_s : Nat) (tp_s : List (lmodThread.{g+1} «Σ»))
    (scp : List String)
    (cont_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res : GRAUR «Σ») (itr_t : Citree.{g+1} coreE.{g+1} (threadRet.{g+1} «Σ»)) :
    tp_s[tid_s]? =
      some (⇓cris (⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N)) ;;;
        cont_s)) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top p_t
      (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris cont_s)) (st_s, res))
      itr_t →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, res)) itr_t := by
  intro Htid Hk
  rw [yield_namespace_unfold] at Htid
  let k_choose (b : SchOptBool.{g+1}) :
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    ⇓sb(msk_scp scp msk_true)
      (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (match b.down with
        | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
        | some false =>
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N
        | some true =>
            option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N)) ;;;
    cont_s
  let k_tau : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    crisChoose SchOptBool.{g+1} k_choose
  have Htid_tau : tp_s[tid_s]? = some (⇓cris (Tau k_tau)) := by
    simp only [SRed.bind, SRed.tau, Sch.choose_optbool, itreeS.trigger,
      ITree.trigger, itreeS.bind_ret_l, k_tau, k_choose] at Htid ⊢
    rw [SBRed.tau] at Htid
    rw [itreeS.bind_tau] at Htid
    rw [SBRed.bind] at Htid
    rw [SRed.vis_coreE] at Htid
    rw [SBRed.vis] at Htid
    simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
      Bool.true_or, Bool.cond_true, SRed.ret, SBRed.ret, itreeS.bind_bind] at Htid
    simpa only using! Htid
  refine gsim_tau_src (Hi := Htid_tau) ?_
  have Hlen_s : tid_s < tp_s.length := Iris.Std.List.lookup_lt_Some Htid
  refine gsim_Choose_src (X := SchOptBool.{g+1}) (k := k_choose) (Hi := by
    simp [List.getElem?_set_self Hlen_s, k_tau]) ?_
  refine ⟨ULift.up (none : Option Bool), ?_⟩
  rw [List.set_set]
  have Hchoose_none :
      k_choose (ULift.up (none : Option Bool)) = cont_s := by
    simp [k_choose, SRed.ret, SBRed.ret, itreeS.bind_ret_l]
  rw [Hchoose_none]
  exact Hk

theorem gsim_yield_namespace_src_true_guarantee_tgt
    (Priv : iProp «Σ») (N : Option Namespace)
    {r gp : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (st_s st_t : GMap key (Option Any.t.{g+1}))
    (prog_s prog_t : lmodProg.{g+1} «Σ»)
    (tid_s tid_t : Nat)
    (tp_s tp_t : List (lmodThread.{g+1} «Σ»))
    (scp : List String)
    (cont_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (cont_t : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res_t res_s : GRAUR «Σ») :
    tp_s[tid_s]? =
      some (⇓cris (⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N)) ;;;
        cont_s)) →
    tp_t[tid_t]? =
      some (⇓cris (x <- ⇓sb(msk_scp scp msk_true)
        (option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N) ;;
        cont_t x)) →
    ✓ res_s →
    ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) →
    (∀ (res_t1 res_s1 : GRAUR «Σ»), ✓ res_s1 →
      ((Own res_s1 : iProp «Σ») ⊢ iprop(|==> (Own res_t1 ∗ Priv))) →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top p_t
        (interpThread prog_s tid_s
          (tp_s.set tid_s (⇓cris (
            ⇓sb(msk_scp scp msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
                option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
                Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) N)) ;;;
            cont_s)))
          (st_s, res_s1))
        (interpThread prog_t tid_t
          (tp_t.set tid_t (⇓cris (cont_t ())))
          (st_t, res_t1))) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, res_s))
      (interpThread prog_t tid_t tp_t (st_t, res_t)) := by
  intro Htid_s Htid_t Hres Hr Hk
  rw [yield_namespace_unfold] at Htid_s
  let k_choose (b : SchOptBool.{g+1}) :
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    ⇓sb(msk_scp scp msk_true)
      (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
        (match b.down with
        | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
        | some false =>
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N
        | some true =>
            option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
            option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N)) ;;;
    cont_s
  let k_tau : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    crisChoose SchOptBool.{g+1} k_choose
  have Htid_tau : tp_s[tid_s]? = some (⇓cris (Tau k_tau)) := by
    simp only [SRed.bind, SRed.tau, Sch.choose_optbool, itreeS.trigger,
      ITree.trigger, itreeS.bind_ret_l, k_tau, k_choose] at Htid_s ⊢
    rw [SBRed.tau] at Htid_s
    rw [itreeS.bind_tau] at Htid_s
    rw [SBRed.bind] at Htid_s
    rw [SRed.vis_coreE] at Htid_s
    rw [SBRed.vis] at Htid_s
    simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
      Bool.true_or, Bool.cond_true, SRed.ret, SBRed.ret, itreeS.bind_bind] at Htid_s
    simpa only using! Htid_s
  refine gsim_tau_src (Hi := Htid_tau) ?_
  have Hlen_s : tid_s < tp_s.length := Iris.Std.List.lookup_lt_Some Htid_s
  refine gsim_Choose_src (X := SchOptBool.{g+1}) (k := k_choose) (Hi := by
    simp [List.getElem?_set_self Hlen_s, k_tau]) ?_
  refine ⟨ULift.up (some true : Option Bool), ?_⟩
  rw [List.set_set]
  let afterGuarantee_s :
      Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    fun _ =>
      ⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
          option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
          Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N)) ;;;
      cont_s
  have Hsrc_guarantee :
      (tp_s.set tid_s (⇓cris (k_choose (ULift.up (some true : Option Bool)))))[tid_s]? =
        some (⇓cris (x <- ⇓sb(msk_scp scp msk_true)
          (option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N) ;;
          afterGuarantee_s x)) := by
    simp only [List.getElem?_set_self Hlen_s, Option.some.injEq, k_choose,
      afterGuarantee_s]
    rw [SRed.bind, option_Guarantee_sred (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (∅ : specmap.{g+1} «Σ») N]
    simp [SRed.bind, SBRed.bind, itreeS.bind_bind]
  refine gsim_option_Guarantee_both_view (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) (r := r) (g := gp) Priv N RR smj_top p_t st_s st_t
    prog_s prog_t tid_s tid_t
    (tp_s.set tid_s (⇓cris (k_choose (ULift.up (some true : Option Bool)))))
    tp_t scp afterGuarantee_s cont_t res_t res_s Hsrc_guarantee Htid_t Hres Hr ?_
  intro res_t1 res_s1 Hres_s1 Hr1
  rw [List.set_set]
  simpa [afterGuarantee_s] using Hk res_t1 res_s1 Hres_s1 Hr1

/-- The next thread only has to be available when the scheduler validates
the current thread. This also permits returning to the current thread. -/
theorem gsim_sch_yield_call_src_to_of_current
    {r gp : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ»)
    (st_ctx : GMap key (Option Any.t.{g+1})) (ths : thpool.{g})
    (mtid tid_s mtid_next tid_next : Nat)
    (tp_s : List (lmodThread.{g+1} «Σ»))
    (st_t : lstateT.{g+1} (GRAUR «Σ»)) (prog_t : lmodProg.{g+1} «Σ»)
    (tid_t : Nat) (tp_t : List (lmodThread.{g+1} «Σ»))
    (callCont_s : Any.t.{g+1} →
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res : GRAUR «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
    FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
      (yieldSrcState ths mtid st_ctx) →
    ✓ res →
    (∀ ro_cur : Option SAny.t.{g}, ths[mtid]? = some (tid_s, ro_cur) →
      (ths.map Prod.fst)[mtid_next]? = some tid_next) →
    tp_s[tid_s]? = some (⇓cris
      (crisCall (fn_name SchHdr.yield.{g}) Sch.yieldArg callCont_s)) →
    (∀ ro_cur : Option SAny.t.{g},
      ths[mtid]? = some (tid_s, ro_cur) →
        gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
          (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top p_t
          (interpThread
            (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs)
            tid_next (tp_s.set tid_s (⇓cris (Tau (callCont_s
              (Any.upcast (T := SchUnit.{g}) (ULift.up ()))))))
            (yieldSrcState ths mtid_next st_ctx, res))
          (interpThread prog_t tid_t tp_t st_t)) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs)
        tid_s tp_s (yieldSrcState ths mtid st_ctx, res))
      (interpThread prog_t tid_t tp_t st_t) := by
  intro WFS Hst_src Hres Hnext Htid_call Hk
  refine gsim_Call_src (Hi := Htid_call) ?_
  have Hsrc_callThread :
      callThreadCont
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs)
        tid_s tp_s (yieldSrcState ths mtid st_ctx, res)
        (fn_name SchHdr.yield.{g}) Sch.yieldArg callCont_s =
      interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs)
        tid_s
        (tp_s.set tid_s
          (ITree.bind
            ((yield (Γ := Γ) (α := α) (β := β) (τ := τ) msk)
              Sch.yieldArg)
            (fun x : lmodThreadRet.{g+1} =>
              Tau (⇓cris (callCont_s x)))))
        (yieldSrcState ths mtid st_ctx, res) := by
    unfold callThreadCont interpThread
    rw [prog_s_yield (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn)
      (msk := msk) (jobs := jobs) ctx rs WFS]
    simp [unwrapU, itreeS.bind_ret_l]
  rw [Hsrc_callThread]
  let yieldAfter_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
      (SModTr.trans (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (cfunU (E := crisE.{g+1} «Σ») (fn_type SchHdr.yield.{g})
          (SchI.yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
          Sch.yieldArg)) ;;
    Tau (callCont_s x)
  let tpYieldCall_s : List (lmodThread.{g+1} «Σ») :=
    tp_s.set tid_s
      (ITree.bind
        ((yield (Γ := Γ) (α := α) (β := β) (τ := τ) msk)
          Sch.yieldArg)
        (fun x : lmodThreadRet.{g+1} => Tau (⇓cris (callCont_s x))))
  have Hlen_s : tid_s < tp_s.length :=
    Iris.Std.List.lookup_lt_Some Htid_call
  have Htid_s_yield_tau :
      tpYieldCall_s[tid_s]? = some (⇓cris (Tau yieldAfter_s)) := by
    simp [List.getElem?_set_self Hlen_s, tpYieldCall_s, yieldAfter_s, yield,
      SBRed.tau, crisTrans_tau, itreeS.bind_tau, itreeS.bind_bind]
    congr
    unfold crisTrans
    rw [Red.bind]
    simp [Red.tau]
  refine gsim_tau_src (Hi := Htid_s_yield_tau) ?_
  rw [List.set_set]
  let schedYieldAfterThs : thpool.{g} →
      itree (crisE.{g+1} «Σ») SchUnit.{g} :=
    fun ths0 =>
      tid <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventNat.{g+1} callE.GetTid ;;
      mtid0 <- cgetU (E := crisE.{g+1} «Σ») (T := SchNat.{g})
        SchI.v_tid ;;
      (match ths0[mtid0.down]? with
      | some (stid0, _) =>
          if stid0 = tid.down then
            Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
          else
            triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
      | none =>
          triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
      p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ths0 ;;
      cput (E := crisE.{g+1} «Σ») SchI.v_tid
        (ULift.up p.1 : SchNat.{g}) ;;;
      trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (callE.Yield p.2) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g}) (ULift.up ())
  let schedYieldAfterThsAny_s : Any.t.{g+1} →
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    fun v =>
      x <- ⇓sb(CFilter.msk_filter_out msk
          (msk_real (msk_scp SchI.scopes msk_true)))
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (vret <-
            (ths0 <- unwrapU (E := crisE.{g+1} «Σ») (X := thpool.{g})
              (Any.downcast (T := thpool.{g}) v) ;;
            schedYieldAfterThs ths0) ;;
          Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
            (Any.upcast (T := SchUnit.{g}) vret))) ;;
      Tau (callCont_s x)
  refine gsim_SGet_src (key := SchI.v_ths) (k := schedYieldAfterThsAny_s)
    (st_s := yieldSrcState ths mtid st_ctx) (rs_s := res) (Hin := by
      simp [List.getElem?_set_self Hlen_s, yieldAfter_s, cfunU, Sch.yieldArg,
        SchI.yield, cgetU, Any.upcast_downcast, unwrapU, itreeS.bind_ret_l,
        itreeS.bind_bind]
      rw [SRed.bind]
      rw [SRed.pg]
      rw [SBRed.bind]
      unfold itreeS.trigger ITree.trigger
      rw [SBRed.vis]
      simp [CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
        subevent_pg_cris_eq, SchI.scopes, SchI.v_ths, sf, bool_decide_True,
        crisSGet, schedYieldAfterThsAny_s, schedYieldAfterThs, unwrapU, cgetU,
        itreeS.trigger, ITree.trigger, SBRed.ret, itreeS.bind_bind,
        itreeS.bind_ret_l]
      rw [itreeS.bind_vis]
      rw [itreeS.bind_vis]
      rfl) Hst_src ?_
  rw [List.set_set]
  have Hths_s :
      stateGetDefault (yieldSrcState ths mtid st_ctx) SchI.v_ths =
        Any.upcast (T := thpool.{g}) ths :=
    yieldSrcState_get_v_ths ths mtid st_ctx Hst_src
  rw [Hths_s]
  let afterGetTid_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
      (ITree.bind (SModTr.HoareGetTid («Σ» := «Σ»)
        (∅ : specmap.{g+1} «Σ»).2 none)
        (fun tid : EventNat.{g+1} =>
          SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (vret <-
              (mtid0 <- cgetU (E := crisE.{g+1} «Σ») (T := SchNat.{g})
                SchI.v_tid ;;
              (match ths[mtid0.down]? with
              | some (stid0, _) =>
                  if stid0 = tid.down then
                    Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                  else
                    triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
              | none =>
                  triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
              p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                ths ;;
              cput (E := crisE.{g+1} «Σ») SchI.v_tid
                (ULift.up p.1 : SchNat.{g}) ;;;
              trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                EventUnit.{g+1} (callE.Yield p.2) ;;;
              Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g}) (ULift.up ())) ;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) vret)))) ;;
    Tau (callCont_s x)
  let tpAfterSGet_s : List (lmodThread.{g+1} «Σ») :=
    tp_s.set tid_s
      (⇓cris (schedYieldAfterThsAny_s (Any.upcast (T := thpool.{g}) ths)))
  have Htid_s_gettid_tau :
      tpAfterSGet_s[tid_s]? = some (⇓cris (Tau afterGetTid_s)) := by
    simp [List.getElem?_set_self Hlen_s, tpAfterSGet_s, Hths_s,
      schedYieldAfterThsAny_s, schedYieldAfterThs, Any.upcast_downcast,
      unwrapU, itreeS.bind_ret_l, itreeS.bind_bind, afterGetTid_s]
    rw [SRed.bind]
    rw [SRed.gettid]
    simp [SBRed.bind, SBRed.tau, itreeS.bind_tau]
  refine gsim_tau_src (Hi := Htid_s_gettid_tau) ?_
  rw [List.set_set]
  let afterTid_s (tid : Nat) :
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
      (SModTr.trans (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (vret <-
          (mtid0 <- cgetU (E := crisE.{g+1} «Σ») (T := SchNat.{g})
            SchI.v_tid ;;
          (match ths[mtid0.down]? with
          | some (stid0, _) =>
              if stid0 = tid then
                Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
              else
                triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
          | none =>
              triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
          p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ths ;;
          cput (E := crisE.{g+1} «Σ») SchI.v_tid
            (ULift.up p.1 : SchNat.{g}) ;;;
          trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (callE.Yield p.2) ;;;
          Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g}) (ULift.up ())) ;;
        Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
          (Any.upcast (T := SchUnit.{g}) vret))) ;;
    Tau (callCont_s x)
  let tpAfterGetTidTau_s : List (lmodThread.{g+1} «Σ») :=
    tp_s.set tid_s (⇓cris afterGetTid_s)
  have Htid_s_gettid :
      tpAfterGetTidTau_s[tid_s]? =
        some (⇓cris (crisGetTid afterTid_s)) := by
    simp [List.getElem?_set_self Hlen_s, tpAfterGetTidTau_s, afterGetTid_s,
      afterTid_s, SRed.gettid, SModTr.HoareGetTid, SModTr.triggerGetTid,
      SBRed.bind, SBRed.vis, itreeS.bind_tau, CFilter.msk_filter_out,
      msk_real, msk_scp, SB.msk_default, subevent_call_cris_eq, SchI.scopes,
      itreeS.bind_bind, itreeS.bind_ret_l, crisGetTid, crisCallCore,
      itreeS.trigger, ITree.trigger]
    have hmask : msk_true EventNat.{g+1}
        (sum1.inr1 (sum1.inl1 callE.GetTid) :
          crisE.{g+1} «Σ» EventNat.{g+1}) = true := rfl
    simp [hmask, SBRed.ret]
  refine gsim_GetTid_src (k := afterTid_s) (Hi := Htid_s_gettid) ?_
  rw [List.set_set]
  let afterVtid_s (tid : Nat) :
      Any.t.{g+1} → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
    fun v =>
      x <- ⇓sb(CFilter.msk_filter_out msk
          (msk_real (msk_scp SchI.scopes msk_true)))
        (SModTr.trans (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (vret <-
            (mtid0 <- unwrapU (E := crisE.{g+1} «Σ») (X := SchNat.{g})
              (Any.downcast (T := SchNat.{g}) v) ;;
            (match ths[mtid0.down]? with
            | some (stid0, _) =>
                if stid0 = tid then
                  Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
                else
                  triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
            | none =>
                triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
            p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ths ;;
            cput (E := crisE.{g+1} «Σ») SchI.v_tid
              (ULift.up p.1 : SchNat.{g}) ;;;
            trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              EventUnit.{g+1} (callE.Yield p.2) ;;;
            Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g}) (ULift.up ())) ;;
          Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
            (Any.upcast (T := SchUnit.{g}) vret))) ;;
      Tau (callCont_s x)
  have Htid_s_sget :
      (tp_s.set tid_s (⇓cris (afterTid_s tid_s)))[tid_s]? =
        some (⇓cris (crisSGet SchI.v_tid (afterVtid_s tid_s))) := by
    simp [List.getElem?_set_self Hlen_s, afterTid_s, afterVtid_s, cgetU,
      itreeS.bind_bind, itreeS.bind_ret_l]
    rw [SRed.bind]
    rw [SRed.pg]
    rw [SBRed.bind]
    unfold itreeS.trigger ITree.trigger
    rw [SBRed.vis]
    simp [CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
      subevent_pg_cris_eq, SchI.scopes, SchI.v_tid, sf, bool_decide_True,
      crisSGet, unwrapU, itreeS.trigger, ITree.trigger, SBRed.ret,
      itreeS.bind_bind]
  refine gsim_SGet_src (key := SchI.v_tid) (k := afterVtid_s tid_s)
    (st_s := yieldSrcState ths mtid st_ctx) (rs_s := res)
    (Hin := Htid_s_sget) Hst_src ?_
  rw [List.set_set]
  have Hvtid_s :
      stateGetDefault (yieldSrcState ths mtid st_ctx) SchI.v_tid =
        Any.upcast (T := SchNat.{g}) (ULift.up mtid) :=
    yieldSrcState_get_v_tid ths mtid st_ctx Hst_src
  rw [Hvtid_s]
  simp [afterVtid_s, Any.upcast_downcast, unwrapU, itreeS.bind_ret_l,
    itreeS.bind_bind]
  have Hdown_s :
      Any.downcast (T := SchNat.{g})
        (Any.upcast (T := SchNat.{g}) (ULift.up mtid : SchNat.{g})) =
        some (ULift.up mtid : SchNat.{g}) := by
    exact Any.upcast_downcast (ULift.up mtid : SchNat.{g})
  rw [Hdown_s]
  rw [itreeS.bind_ret_l (x := (ULift.up mtid : SchNat.{g}))]
  cases hmtid_s : ths[mtid]? with
  | none =>
      refine gsim_Take_src (X := EventProp.{g+1} False)
        (k := fun h : EventProp.{g+1} False =>
          False.elim (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
            h.down.down) (Hi := ?_) ?_
      · simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
        simp [triggerUB, unwrapU, impossibleU_bind]
        rw [smod_impossibleU_eq (Γ := Γ) (α := α) (β := β)
          (sp := (∅ : specmap.{g+1} «Σ»))]
        rw [sandbox_impossibleU_eq
          (msk := CFilter.msk_filter_out msk
            (msk_real (msk_scp SchI.scopes msk_true)))]
        rw [impossibleU_bind]
        unfold impossibleU crisTake crisCore
        rfl
      · intro h
        exact False.elim h.down.down
  | some entry =>
      rcases entry with ⟨tid_cur, ro_cur⟩
      by_cases Htid_cur : tid_cur = tid_s
      · subst tid_cur
        simp [hmtid_s]
        have Hmtid_next' :
            (List.map Prod.fst ths)[mtid_next]? = some tid_next :=
          Hnext ro_cur hmtid_s
        let k_chooseIndex_s :
            chooseIndexPayload.{g} ths →
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
          fun p =>
            x <- ⇓sb(CFilter.msk_filter_out msk
                (msk_real (msk_scp SchI.scopes msk_true)))
              (SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (vret <-
                  ((cput (E := crisE.{g+1} «Σ») SchI.v_tid
                        (ULift.up p.down.val.1 : SchNat.{g})
                      : itree (crisE.{g+1} «Σ») Unit) ;;;
                    trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                      EventUnit.{g+1} (callE.Yield p.down.val.2) ;;;
                    Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                      (ULift.up ())) ;;
                  Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                    (Any.upcast (T := SchUnit.{g}) vret))) ;;
            Tau (callCont_s x)
        repeat rw [ite_eq_left rfl]
        refine gsim_Choose_src (X := chooseIndexPayload.{g} ths)
          (k := k_chooseIndex_s) (Hi := ?_) ?_
        · simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
          simp only [k_chooseIndex_s, choose_index, crisChoose, crisCore, cput,
            itreeS.trigger, ITree.trigger, itreeS.bind_bind, itreeS.bind_ret_l]
          rw [SRed.bind]
          rw [SRed.vis_coreE]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp [CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
            subevent_core_cris_eq, SchI.scopes, bool_decide_True, SRed.ret,
            SBRed.ret, subevent_pg_cris_eq, SchI.v_tid, sf]
          rw [itreeS.bind_bind]
        · refine ⟨ULift.up ⟨(mtid_next, tid_next), Hmtid_next'⟩, ?_⟩
          rw [List.set_set]
          let k_afterSPut_s : Unit →
              Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
            fun _ =>
              x <- ⇓sb(CFilter.msk_filter_out msk
                  (msk_real (msk_scp SchI.scopes msk_true)))
                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (vret <-
                    ((Ret (E := crisE.{g+1} «Σ») (R := Unit) ()) ;;;
                      trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                        EventUnit.{g+1} (callE.Yield tid_next) ;;;
                      Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                        (ULift.up ())) ;;
                    Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                      (Any.upcast (T := SchUnit.{g}) vret))) ;;
              Tau (callCont_s x)
          refine gsim_SPut_src (key := SchI.v_tid)
            (val := Any.upcast (T := SchNat.{g}) (ULift.up mtid_next))
            (k := k_afterSPut_s) (st_s := yieldSrcState ths mtid st_ctx)
            (rs_s := res) (Hin := ?_) Hst_src ?_
          · simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
            simp only [k_chooseIndex_s, k_afterSPut_s, cput, crisSPut,
              itreeS.trigger, ITree.trigger, itreeS.bind_bind,
              itreeS.bind_ret_l]
            rw [SRed.bind]
            rw [SRed.vis_pgE]
            simp [SRed.ret, SBRed.bind, SBRed.vis, CFilter.msk_filter_out,
              msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq,
              SchI.scopes, SchI.v_tid, sf, bool_decide_True, SBRed.ret,
              itreeS.bind_bind]
          · rw [List.set_set]
            let afterYield_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              x <- ⇓sb(CFilter.msk_filter_out msk
                  (msk_real (msk_scp SchI.scopes msk_true)))
                (vret <- (ITree.bind
                  (SModTr.triggerYield («Σ» := «Σ») tid_next)
                  (fun _ : EventUnit.{g+1} =>
                    Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g})
                      (ULift.up ()))) ;;
                  Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                    (Any.upcast (T := SchUnit.{g}) vret)) ;;
              Tau (callCont_s x)
            have Htid_s_afterSPut_tau :
                (tp_s.set tid_s (⇓cris (k_afterSPut_s ())))[tid_s]? =
                  some (⇓cris (Tau afterYield_s)) := by
              simp [List.getElem?_set_self Hlen_s, k_afterSPut_s,
                afterYield_s, SRed.bind, SRed.ret, SRed.yield,
                SModTr.HoareYield, SBRed.bind, SBRed.tau, itreeS.bind_tau,
                itreeS.bind_bind, itreeS.bind_ret_l]
            refine gsim_tau_src (Hi := Htid_s_afterSPut_tau) ?_
            rw [List.set_set]
            let k_afterYield_s : Unit →
                Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              fun _ => Tau (callCont_s
                (Any.upcast (T := SchUnit.{g}) (ULift.up ())))
            have Htid_s_yield :
                (tp_s.set tid_s (⇓cris afterYield_s))[tid_s]? =
                  some (⇓cris (crisYield tid_next k_afterYield_s)) := by
              simp [List.getElem?_set_self Hlen_s, afterYield_s,
                k_afterYield_s, SModTr.triggerYield, crisYield, crisCallCore,
                itreeS.trigger, ITree.trigger, SBRed.bind, SBRed.vis,
                SBRed.ret, CFilter.msk_filter_out, msk_real, msk_scp,
                subevent_call_cris_eq, SchI.scopes, msk_true, SB.msk_default,
                Bool.true_or, itreeS.bind_bind, itreeS.bind_ret_l]
            refine gsim_Yield_src (tid_s2 := tid_next) (Hi := Htid_s_yield) ?_
            rw [List.set_set]
            rw [yieldSrcState_insert_v_tid (ths := ths) (mtid0 := mtid)
              (mtid1 := mtid_next) (st_ctx := st_ctx) Hst_src]
            simp [k_afterYield_s]
            exact Hk ro_cur hmtid_s
      · refine gsim_Take_src (X := EventProp.{g+1} False)
          (k := fun h : EventProp.{g+1} False =>
            False.elim (C := Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
              h.down.down) (Hi := ?_) ?_
        · simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
          rw [ite_eq_right Htid_cur]
          simp [triggerUB, unwrapU, impossibleU_bind]
          rw [smod_impossibleU_eq (Γ := Γ) (α := α) (β := β)
            (sp := (∅ : specmap.{g+1} «Σ»))]
          rw [sandbox_impossibleU_eq
            (msk := CFilter.msk_filter_out msk
              (msk_real (msk_scp SchI.scopes msk_true)))]
          rw [impossibleU_bind]
          unfold impossibleU crisTake crisCore
          rfl
        · intro h
          exact False.elim h.down.down

theorem gsim_sch_yield_call_src_to
    {r gp : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (ctx : Mod.t.{g+1} «Σ») (rs : GRAUR «Σ»)
    (st_ctx : GMap key (Option Any.t.{g+1})) (ths : thpool.{g})
    (mtid tid_s mtid_next tid_next : Nat) (ro_next : Option SAny.t.{g})
    (tp_s : List (lmodThread.{g+1} «Σ»))
    (st_t : lstateT.{g+1} (GRAUR «Σ»)) (prog_t : lmodProg.{g+1} «Σ»)
    (tid_t : Nat) (tp_t : List (lmodThread.{g+1} «Σ»))
    (callCont_s : Any.t.{g+1} →
      Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res : GRAUR «Σ») :
    Mod.wf (mod_src (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
    FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
      (yieldSrcState ths mtid st_ctx) →
    ✓ res →
    ths[mtid_next]? = some (tid_next, ro_next) →
    tp_s[tid_s]? = some (⇓cris
      (crisCall (fn_name SchHdr.yield.{g}) Sch.yieldArg callCont_s)) →
    (∀ ro_cur : Option SAny.t.{g},
      ths[mtid]? = some (tid_s, ro_cur) →
        gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
          (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top p_t
          (interpThread
            (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs)
            tid_next (tp_s.set tid_s (⇓cris (Tau (callCont_s
              (Any.upcast (T := SchUnit.{g}) (ULift.up ()))))))
            (yieldSrcState ths mtid_next st_ctx, res))
          (interpThread prog_t tid_t tp_t st_t)) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs)
        tid_s tp_s (yieldSrcState ths mtid st_ctx, res))
      (interpThread prog_t tid_t tp_t st_t) := by
  intro WFS Hst_src Hres Hnext Htid_call Hk
  refine gsim_sch_yield_call_src_to_of_current (Γ := Γ) (α := α) (β := β) (τ := τ)
    (mn := mn) (msk := msk) (jobs := jobs)
    RR p_s p_t ctx rs st_ctx ths mtid tid_s mtid_next tid_next tp_s
    st_t prog_t tid_t tp_t callCont_s res WFS Hst_src Hres ?_ Htid_call Hk
  intro _ _
  rw [List.getElem?_map, Hnext]
  rfl

@[rocq_alias HelpingOnOff.gsim_option_Assume_Guarantee_src]
theorem gsim_option_Assume_Guarantee_src (N : Option Namespace)
    {r gp : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (st_s : GMap key (Option Any.t.{g+1}))
    (prog_s : lmodProg.{g+1} «Σ»)
    (tid_s : Nat) (tp_s : List (lmodThread.{g+1} «Σ»))
    (scp : List String)
    (k_s : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res : GRAUR «Σ») (itr_t : Citree.{g+1} coreE.{g+1} (threadRet.{g+1} «Σ»)) :
    tp_s[tid_s]? =
      some (⇓cris (x <- ⇓sb(msk_scp scp msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) N)) ;;
          k_s x)) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top p_t
      (interpThread prog_s tid_s
        (tp_s.set tid_s (⇓cris (
          Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
          x <- ⇓sb(msk_scp scp msk_true)
            (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
              SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) N)) ;;
          k_s x)))
        (st_s, res))
      itr_t →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r gp
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, res)) itr_t := by
  intro Htid Hk
  cases N with
  | none =>
      rw [yield_namespace_unfold] at Htid
      let k_choose (b : SchOptBool.{g+1}) :
          Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- ⇓sb(msk_scp scp msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
            (match b.down with
            | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
            | some false =>
                Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) none
            | some true =>
                Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
                  Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) none)) ;;
        k_s x
      let k_tau : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        crisChoose SchOptBool.{g+1} k_choose
      have Htid_tau : tp_s[tid_s]? = some (⇓cris (Tau k_tau)) := by
        simp only [option_Assume, option_Guarantee, SRed.bind, SRed.tau,
          Sch.choose_optbool, itreeS.trigger, ITree.trigger, itreeS.bind_ret_l,
          k_tau, k_choose] at Htid ⊢
        rw [SBRed.tau] at Htid
        rw [itreeS.bind_tau] at Htid
        rw [SBRed.bind] at Htid
        rw [SRed.vis_coreE] at Htid
        rw [SBRed.vis] at Htid
        simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
          Bool.true_or, Bool.cond_true, SRed.ret, SBRed.ret, itreeS.bind_bind] at Htid
        simpa only using! Htid
      refine gsim_tau_src (Hi := Htid_tau) ?_
      have Hlen_s : tid_s < tp_s.length := Iris.Std.List.lookup_lt_Some Htid
      refine gsim_Choose_src (X := SchOptBool.{g+1}) (k := k_choose) (Hi := by
        simp [List.getElem?_set_self Hlen_s, k_tau]) ?_
      refine ⟨ULift.up (some true), ?_⟩
      rw [List.set_set]
      let k_after_call : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
          x <- ⇓sb(msk_scp scp msk_true)
            (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) none ;;;
              SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) none)) ;;
          k_s x
      have Htid_tau2 :
          (tp_s.set tid_s (⇓cris (k_choose (ULift.up (some true)))))[tid_s]? =
            some (⇓cris (Tau k_after_call)) := by
        simp only [List.getElem?_set_self Hlen_s, Option.some.injEq,
          k_choose, k_after_call]
        rw [SRed.bind]
        rw [Sch.yieldCall]
        rw [SRed.call]
        rw [SBRed.bind]
        rw [SBRed.tau]
        rw [itreeS.bind_tau]
        rw [show PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
            (fname.funid (fn_name SchHdr.yield)) = none by
          exact Iris.Std.lookup_empty]
        simp only [SModTr.HoareCall]
        unfold SModTr.triggerCall itreeS.trigger ITree.trigger
        rw [SBRed.vis]
        rw [itreeS.bind_tau]
        simp only [subevent_call_cris_eq, msk_scp, msk_true, SB.msk_default,
          Bool.true_or, Bool.cond_true, option_Assume, SRed.ret, SBRed.ret,
          itreeS.bind_ret_l, itreeS.bind_bind]
      refine gsim_tau_src (Hi := Htid_tau2) ?_
      rw [List.set_set]
      simpa [k_after_call] using Hk
  | some N =>
      let P : iProp «Σ» := winv (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset))
      rw [yield_namespace_unfold] at Htid
      let k_choose (b : SchOptBool.{g+1}) :
          Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- ⇓sb(msk_scp scp msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
            (match b.down with
            | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
            | some false =>
                Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) (some N)
            | some true =>
                option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N) ;;;
                  Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
                    option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N) ;;;
                      Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) (some N))) ;;
        k_s x
      let k_tau : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        crisChoose SchOptBool.{g+1} k_choose
      let k_after_assume : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        fun _ => Tau k_tau
      have Htid_assume : tp_s[tid_s]? = some (⇓cris (crisAssume P k_after_assume)) := by
        simp only [option_Assume, option_Guarantee, SRed.bind, SRed.ret,
          SRed.tau, Sch.choose_optbool, itreeS.trigger, ITree.trigger,
          itreeS.bind_ret_l, k_after_assume, k_tau, k_choose, crisAssume,
          crisChoose, crisCore] at Htid ⊢
        rw [SBRed.bind] at Htid
        rw [SRed.vis_agE] at Htid
        rw [SBRed.bind] at Htid
        rw [SBRed.vis] at Htid
        simp only [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
          Bool.true_or, Bool.cond_true, SRed.ret, SBRed.ret, itreeS.bind_ret_l] at Htid
        rw [SBRed.tau] at Htid
        simp only [itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l] at Htid ⊢
        rw [SBRed.bind] at Htid
        rw [SRed.vis_coreE] at Htid
        rw [SBRed.vis] at Htid
        simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
          Bool.true_or, Bool.cond_true, SRed.ret, SBRed.ret, itreeS.bind_bind] at Htid
        simpa only [P] using! Htid
      refine gsim_Assume_src (Hi := Htid_assume) ?_
      intro res2 Hres2
      have Hlen_s : tid_s < tp_s.length := Iris.Std.List.lookup_lt_Some Htid
      refine gsim_tau_src (k := k_tau) (Hi := by
        simp [List.getElem?_set_self Hlen_s, k_after_assume]) ?_
      rw [List.set_set]
      refine gsim_Choose_src (X := SchOptBool.{g+1}) (k := k_choose) (Hi := by
        simp [List.getElem?_set_self Hlen_s, k_tau]) ?_
      refine ⟨ULift.up (some true), ?_⟩
      rw [List.set_set]
      let k_after_guarantee : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        fun _ =>
          x <- ⇓sb(msk_scp scp msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g+1} «Σ»)
              (Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
                option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N) ;;;
                  Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) (some N))) ;;
          k_s x
      have Htid_guarantee :
          (tp_s.set tid_s (⇓cris (k_choose (ULift.up (some true)))))[tid_s]? =
            some (⇓cris (crisGuarantee P k_after_guarantee)) := by
        simp only [List.getElem?_set_self Hlen_s, Option.some.injEq,
          k_choose, k_after_guarantee]
        simp only [option_Guarantee, itreeS.trigger, ITree.trigger]
        rw [SRed.bind]
        rw [SRed.bind]
        rw [SRed.vis_agE]
        rw [SBRed.bind]
        rw [SBRed.bind]
        rw [SBRed.vis]
        simp only [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
          Bool.true_or, Bool.cond_true, crisGuarantee, itreeS.trigger, ITree.trigger,
          SRed.ret, SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l]
        simp [P]
      refine gsim_Guarantee_src (Hi := Htid_guarantee) ?_
      have Hres_valid : ✓ res := by
        apply Own_wand_valid (a1 := res2)
        · iintro Hres2Own
          imod Hres2.2 $$ Hres2Own with ⟨HP, HresOwn⟩
          imodintro
          iexact HresOwn
        · exact Hres2.1
      refine ⟨res, Hres_valid, Hres2.2, ?_⟩
      rw [List.set_set]
      let k_after_call : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
          x <- ⇓sb(msk_scp scp msk_true)
            (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N) ;;;
              SModTr.trans (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g+1} «Σ»)
                (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) (some N))) ;;
          k_s x
      have Htid_tau2 :
          (tp_s.set tid_s (⇓cris (k_after_guarantee ())))[tid_s]? =
            some (⇓cris (Tau k_after_call)) := by
        simp only [List.getElem?_set_self Hlen_s, Option.some.injEq,
          k_after_guarantee, k_after_call]
        rw [SRed.bind]
        rw [Sch.yieldCall]
        rw [SRed.call]
        rw [SBRed.bind]
        rw [SBRed.tau]
        rw [itreeS.bind_tau]
        rw [show PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
            (fname.funid (fn_name SchHdr.yield)) = none by
          exact Iris.Std.lookup_empty]
        simp only [SModTr.HoareCall]
        unfold SModTr.triggerCall itreeS.trigger ITree.trigger
        rw [SBRed.vis]
        rw [itreeS.bind_tau]
        simp only [subevent_call_cris_eq, msk_scp, msk_true, SB.msk_default,
          Bool.true_or, Bool.cond_true, SRed.bind, option_Assume_sred, SBRed.ret,
          itreeS.bind_bind]
      refine gsim_tau_src (Hi := Htid_tau2) ?_
      rw [List.set_set]
      simpa [k_after_call] using Hk

theorem ctx_entry_msk_ctx (ctx : Mod.t.{g+1} «Σ»)
    (mskctx : emask.{g+1} «Σ») (bd : fbody.{g+1} «Σ») :
    Mod.wf (mod_tgt (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ★ ctx) →
    PartialMap.get? (Mod.fnsems ctx) fname.entry = some (some (mskctx, bd)) →
    msk_ctx mn mskctx := by
  intro WF Hctx
  letI : concGS «Σ» := concInst (Γ := Γ) (α := α) (β := β) (τ := τ)
  let on : Mod.t.{g+1} «Σ» :=
    HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs
  let sch0 : Mod.t.{g+1} «Σ» :=
    SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
  let sch : Mod.t.{g+1} «Σ» :=
    CFilter.filter msk sch0
  change Mod.wf ((on ★ sch) ★ ctx) at WF
  have HouterT := Mod.add_wf_inv (on ★ sch) ctx WF
  have Hleft_ctx_nodup : (Mod.scopes (on ★ sch) ++ Mod.scopes ctx).Nodup :=
    HouterT.2.2.2
  have Hctx_omap :
      PartialMap.get? (omap_id (Mod.fnsems ctx)) fname.entry =
        some (mskctx, bd) := by
    rw [lookup_omap_id, Hctx]
    rfl
  have Hscope := Mod.well_scoped_fns ctx fname.entry (mskctx, bd) Hctx_omap
  have Hdisj := (List.nodup_append.mp Hleft_ctx_nodup).2.2
  constructor
  · intro k Hmask Hmem
    have HctxScope : k.scope ∈ Mod.scopes ctx := Hscope.2 k Hmask
    have HleftScope : k.scope ∈ Mod.scopes (on ★ sch) := by
      rcases List.mem_append.mp Hmem with HschMem | HonMem
      · apply mem_scopes_add_right (m1 := on) (m2 := sch)
        simpa [sch, sch0, CFilter.filter, SchI.t, SMod.to_mod,
          Mod.scopes, SMod.scopes, SchI.smod] using HschMem
      · apply mem_scopes_add_left (m1 := on) (m2 := sch)
        simpa [on, HelpingOn.t, SMod.to_mod, Mod.scopes, SMod.scopes,
          HelpingOn.Mod, HelpingOn.scopes] using HonMem
    exact (Hdisj k.scope HleftScope k.scope HctxScope) rfl
  · intro k v Hmask Hmem
    have HctxScope : k.scope ∈ Mod.scopes ctx := Hscope.1 k v Hmask
    have HleftScope : k.scope ∈ Mod.scopes (on ★ sch) := by
      rcases List.mem_append.mp Hmem with HschMem | HonMem
      · apply mem_scopes_add_right (m1 := on) (m2 := sch)
        simpa [sch, sch0, CFilter.filter, SchI.t, SMod.to_mod,
          Mod.scopes, SMod.scopes, SchI.smod] using HschMem
      · apply mem_scopes_add_left (m1 := on) (m2 := sch)
        simpa [on, HelpingOn.t, SMod.to_mod, Mod.scopes, SMod.scopes,
          HelpingOn.Mod, HelpingOn.scopes] using HonMem
    exact (Hdisj k.scope HleftScope k.scope HctxScope) rfl

end HelpingOnOff

end
end CRIS
