/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffAux
public import CRIS.Library.Helping.HelpingOnOffResource
public import CRIS.Library.Helping.HelpingTactics
public import CRIS.Filter.CallFilter
public import CRIS.Simulations.CtxRefine.CtxRefine
public import Std.Data.ExtTreeMap.Lemmas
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

abbrev HelpThreadTag : Type (g+1) :=
  Option ((Nat × help_state.{g} × Option (SAny.t.{g} × Option Namespace)) ⊕
    (Nat × (SAny.t.{g} × Option Namespace)))

abbrev HelpThreadPair : Type (g+3) :=
  (Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}) × HelpThreadTag.{g}

@[rocq_alias HelpingOnOff.requests]
def requests (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) : List Nat :=
  tl.foldr
    (fun item acc =>
      match item.2 with
      | some (Sum.inl (req, _, _)) => req :: acc
      | _ => acc)
    []

@[rocq_alias HelpingOnOff.requests_app]
theorem requests_app (l1 l2 : List (HelpThreadPair.{g} («Σ» := «Σ»))) :
    requests (l1 ++ l2) = requests l1 ++ requests l2 := by
  induction l1 with
  | nil =>
      rfl
  | cons item l1 ih =>
      cases item with
      | mk itrs tag =>
          cases tag with
          | none =>
              change requests (l1 ++ l2) = requests l1 ++ requests l2
              exact ih
          | some tag' =>
              cases tag' with
              | inl req =>
                  rcases req with ⟨rid, st, no⟩
                  change rid :: requests (l1 ++ l2) = rid :: (requests l1 ++ requests l2)
                  rw [ih]
              | inr arg =>
                  change requests (l1 ++ l2) = requests l1 ++ requests l2
                  exact ih

@[rocq_alias HelpingOnOff.requests_in]
theorem requests_in (rid : Nat) (l : List (HelpThreadPair.{g} («Σ» := «Σ»))) :
    rid ∈ requests l →
      ∃ (stid : Nat) (st : help_state.{g})
        (no : Option (SAny.t.{g} × Option Namespace)),
        (l.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
          some (some (Sum.inl (rid, st, no))) := by
  induction l with
  | nil =>
      simp [requests]
  | cons item tl ih =>
      cases item with
      | mk itrs tag =>
          cases tag with
          | none =>
              intro h
              have htl : rid ∈ requests tl := by
                simpa [requests] using h
              rcases ih htl with ⟨stid, st, no, hlookup⟩
              exact ⟨stid + 1, st, no, by simp [hlookup]⟩
          | some tag' =>
              cases tag' with
              | inl req =>
                  rcases req with ⟨rid2, st, no⟩
                  intro h
                  have hmem : rid = rid2 ∨ rid ∈ requests tl := by
                    simpa [requests] using h
                  rcases hmem with hEq | htail
                  · subst rid
                    exact ⟨0, st, no, by simp⟩
                  · rcases ih htail with ⟨stid, st', no', hlookup⟩
                    exact ⟨stid + 1, st', no', by simp [hlookup]⟩
              | inr arg =>
                  intro h
                  have htl : rid ∈ requests tl := by
                    simpa [requests] using h
                  rcases ih htl with ⟨stid, st, no, hlookup⟩
                  exact ⟨stid + 1, st, no, by simp [hlookup]⟩

@[rocq_alias HelpingOnOff.requests_inr]
theorem requests_inr (stid : Nat)
    (es0 es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (arg : Nat × (SAny.t.{g} × Option Namespace)) (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) :
    (tl[stid]? = some (es0, none) ∨
        ∃ arg0 : Nat × (SAny.t.{g} × Option Namespace),
          tl[stid]? = some (es0, some (Sum.inr arg0))) →
    requests (tl.set stid (es1, some (Sum.inr arg))) = requests tl := by
  revert stid
  induction tl with
  | nil =>
      intro stid h
      cases stid <;> simp at h
  | cons item tl ih =>
      intro stid h
      cases stid with
      | zero =>
          rcases h with h | ⟨arg0, h⟩
          · cases item
            simp at h
            rcases h with ⟨_, htag⟩
            subst htag
            simp [requests]
          · cases item
            simp at h
            rcases h with ⟨_, htag⟩
            subst htag
            simp [requests]
      | succ stid =>
          have htail :
              tl[stid]? = some (es0, none) ∨
                ∃ arg0 : Nat × (SAny.t.{g} × Option Namespace),
                  tl[stid]? = some (es0, some (Sum.inr arg0)) := by
            simpa using h
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  simpa [requests] using ih stid htail
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid, st, no⟩
                      simpa [requests] using congrArg (fun xs => rid :: xs) (ih stid htail)
                  | inr arg' =>
                      simpa [requests] using ih stid htail

theorem requests_set_inr_of_map_noninl (stid : Nat)
    (es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (arg : Nat × (SAny.t.{g} × Option Namespace)) (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) :
    ((tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? = some none ∨
        ∃ arg0 : Nat × (SAny.t.{g} × Option Namespace),
          (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
            some (some (Sum.inr arg0))) →
    requests (tl.set stid (es1, some (Sum.inr arg))) = requests tl := by
  revert stid
  induction tl with
  | nil =>
      intro stid h
      cases stid <;> simp at h
  | cons item tl ih =>
      intro stid h
      cases stid with
      | zero =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  simp [requests]
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid, st, no⟩
                      rcases h with h | ⟨arg0, h⟩ <;> simp at h
                  | inr arg0 =>
                      simp [requests]
      | succ stid =>
          have htail :
              ((tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? = some none ∨
                  ∃ arg0 : Nat × (SAny.t.{g} × Option Namespace),
                    (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                      some (some (Sum.inr arg0))) := by
            simpa using h
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  simpa [requests] using ih stid htail
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid, st, no⟩
                      simpa [requests] using congrArg (fun xs => rid :: xs) (ih stid htail)
                  | inr arg0 =>
                      simpa [requests] using ih stid htail

theorem requests_set_none_mem (stid : Nat)
    (es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (rid : Nat) :
    rid ∈ requests (tl.set stid (es1, none)) → rid ∈ requests tl := by
  revert stid
  induction tl with
  | nil =>
      intro stid h
      cases stid <;> simp [requests] at h
  | cons item tl ih =>
      intro stid h
      cases stid with
      | zero =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  simpa [requests] using h
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st, no⟩
                      exact (by simpa [requests] using Or.inr h)
                  | inr arg =>
                      simpa [requests] using h
      | succ stid =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  exact ih stid (by simpa [requests] using h)
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st, no⟩
                      have hm :
                          rid = rid0 ∨ rid ∈ requests (tl.set stid (es1, none)) := by
                        simpa [requests] using h
                      rcases hm with hEq | htail
                      · exact (by simpa [requests] using Or.inl hEq)
                      · exact (by simpa [requests] using Or.inr (ih stid htail))
                  | inr arg =>
                      exact ih stid (by simpa [requests] using h)

theorem requests_mem_of_map_inl (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (i rid : Nat) (st : help_state.{g})
    (no : Option (SAny.t.{g} × Option Namespace)) :
    (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[i]? =
      some (some (Sum.inl (rid, st, no))) →
    rid ∈ requests tl := by
  revert i
  induction tl with
  | nil =>
      intro i h
      cases i <;> simp at h
  | cons item tl ih =>
      intro i h
      cases i with
      | zero =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  simp at h
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st0, no0⟩
                      simp at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      simp [requests]
                  | inr arg =>
                      simp at h
      | succ i =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  exact ih i (by simpa using h)
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st0, no0⟩
                      exact (by simpa [requests] using Or.inr (ih i (by simpa using h)))
                  | inr arg =>
                      exact ih i (by simpa using h)

theorem requests_set_none_not_mem_of_nodup (stid : Nat)
    (es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (rid : Nat) (st : help_state.{g})
    (no : Option (SAny.t.{g} × Option Namespace)) :
    (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
      some (some (Sum.inl (rid, st, no))) →
    List.Nodup (requests tl) →
    rid ∉ requests (tl.set stid (es1, none)) := by
  revert stid
  induction tl with
  | nil =>
      intro stid Hin Hnd hmem
      cases stid <;> simp at Hin
  | cons item tl ih =>
      intro stid Hin Hnd hmem
      cases stid with
      | zero =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  simp at Hin
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st0, no0⟩
                      simp at Hin
                      rcases Hin with ⟨rfl, rfl, rfl⟩
                      have hcons : List.Nodup (rid0 :: requests tl) := by
                        simpa [requests] using Hnd
                      exact (List.nodup_cons.mp hcons).1 (by simpa [requests] using hmem)
                  | inr arg =>
                      simp at Hin
      | succ stid =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  exact ih stid (by simpa using Hin) (by simpa [requests] using Hnd)
                    (by simpa [requests] using hmem)
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st0, no0⟩
                      have hcons : List.Nodup (rid0 :: requests tl) := by
                        simpa [requests] using Hnd
                      have htail_nd := (List.nodup_cons.mp hcons).2
                      have hnot_head := (List.nodup_cons.mp hcons).1
                      have HinTail :
                          (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                            some (some (Sum.inl (rid, st, no))) := by
                        simpa using Hin
                      have hmem_split :
                          rid = rid0 ∨ rid ∈ requests (tl.set stid (es1, none)) := by
                        simpa [requests] using hmem
                      rcases hmem_split with hEq | htail
                      · subst rid0
                        exact hnot_head (requests_mem_of_map_inl tl stid rid st no HinTail)
                      · exact ih stid HinTail htail_nd htail
                  | inr arg =>
                      exact ih stid (by simpa using Hin) (by simpa [requests] using Hnd)
                        (by simpa [requests] using hmem)

theorem requests_set_inl_mem_ne (stid : Nat)
    (es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (rid x : Nat) (st : help_state.{g}) :
    x ≠ rid →
    x ∈ requests (tl.set stid (es1, some (Sum.inl (rid, st, none)))) →
    x ∈ requests (tl.set stid (es1, none)) := by
  intro Hne
  revert stid
  induction tl with
  | nil =>
      intro stid hmem
      cases stid <;> simp [requests] at hmem
  | cons item tl ih =>
      intro stid hmem
      cases stid with
      | zero =>
          cases item with
          | mk itrs tag =>
              have hx : x = rid ∨ x ∈ requests tl := by
                simpa [requests] using hmem
              rcases hx with hx | htail
              · exact False.elim (Hne hx)
              · simpa [requests] using htail
      | succ stid =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  exact ih stid (by simpa [requests] using hmem)
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st0, no0⟩
                      have hx :
                          x = rid0 ∨
                            x ∈ requests (tl.set stid (es1, some (Sum.inl (rid, st, none)))) := by
                        simpa [requests] using hmem
                      rcases hx with hx | htail
                      · exact (by simpa [requests] using Or.inl hx)
                      · exact (by simpa [requests] using Or.inr (ih stid htail))
                  | inr arg =>
                      exact ih stid (by simpa [requests] using hmem)

theorem requests_set_inl_no_irrel (stid : Nat)
    (es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (rid : Nat) (st : help_state.{g})
    (no : Option (SAny.t.{g} × Option Namespace)) :
    requests (tl.set stid (es1, some (Sum.inl (rid, st, no)))) =
      requests (tl.set stid (es1, some (Sum.inl (rid, st, none)))) := by
  revert stid
  induction tl with
  | nil =>
      intro stid
      cases stid <;> simp [requests]
  | cons item tl ih =>
      intro stid
      cases stid with
      | zero =>
          cases item
          simp [requests]
      | succ stid =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  simpa [requests] using ih stid
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st0, no0⟩
                      simpa [requests] using congrArg (fun xs => rid0 :: xs) (ih stid)
                  | inr arg =>
                      simpa [requests] using ih stid

theorem requests_set_inl_nodup (stid : Nat)
    (es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (rid : Nat) (st stOld : help_state.{g})
    (no : Option (SAny.t.{g} × Option Namespace)) :
    (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
      some (some (Sum.inl (rid, stOld, no))) →
    List.Nodup (requests tl) →
    rid ∉ requests (tl.set stid (es1, none)) →
    List.Nodup (requests (tl.set stid (es1, some (Sum.inl (rid, st, none))))) := by
  revert stid
  induction tl with
  | nil =>
      intro stid Hin Hnodup Hrid_not_removed
      cases stid <;> simp at Hin
  | cons item tl ih =>
      intro stid Hin Hnodup Hrid_not_removed
      cases stid with
      | zero =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  simp at Hin
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st0, no0⟩
                      simp at Hin
                      rcases Hin with ⟨rfl, rfl, rfl⟩
                      apply List.nodup_cons.mpr
                      constructor
                      · simpa [requests] using Hrid_not_removed
                      · have hcons : List.Nodup (rid0 :: requests tl) := by
                          simpa [requests] using Hnodup
                        exact (List.nodup_cons.mp hcons).2
                  | inr a =>
                      simp at Hin
      | succ stid =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  exact ih stid (by simpa using Hin) (by simpa [requests] using Hnodup)
                    (by simpa [requests] using Hrid_not_removed)
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st0, no0⟩
                      have hcons : List.Nodup (rid0 :: requests tl) := by
                        simpa [requests] using Hnodup
                      have htail_nd := (List.nodup_cons.mp hcons).2
                      have hnot := (List.nodup_cons.mp hcons).1
                      apply List.nodup_cons.mpr
                      constructor
                      · intro hmem
                        have hmem_none :
                            rid0 ∈ requests (tl.set stid (es1, none)) := by
                          by_cases Hr : rid0 = rid
                          · subst rid0
                            exact False.elim
                              (Hrid_not_removed (by simpa [requests] using hmem))
                          · exact requests_set_inl_mem_ne stid es1 tl rid rid0 st Hr hmem
                        exact hnot (requests_set_none_mem stid es1 tl rid0 hmem_none)
                      · have Hrid_not_tail : rid ∉ requests (tl.set stid (es1, none)) := by
                          intro h
                          by_cases Hr : rid = rid0
                          · exact Hrid_not_removed (by
                              have hfull :
                                  rid = rid0 ∨ rid ∈ requests (tl.set stid (es1, none)) :=
                                Or.inl Hr
                              simpa [requests] using hfull)
                          · exact Hrid_not_removed (by
                              have hfull :
                                  rid = rid0 ∨ rid ∈ requests (tl.set stid (es1, none)) :=
                                Or.inr h
                              simpa [requests] using hfull)
                        exact ih stid (by simpa using Hin) htail_nd Hrid_not_tail
                  | inr a =>
                      exact ih stid (by simpa using Hin) (by simpa [requests] using Hnodup)
                        (by simpa [requests] using Hrid_not_removed)

theorem requests_set_inl_fresh_nodup (stid : Nat)
    (es0 es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (rid : Nat) (st : help_state.{g}) :
    tl[stid]? = some (es0, none) →
    rid ∉ requests tl →
    List.Nodup (requests tl) →
    List.Nodup (requests (tl.set stid (es1, some (Sum.inl (rid, st, none))))) := by
  revert stid
  induction tl with
  | nil =>
      intro stid Hin Hfresh Hnd
      cases stid <;> simp at Hin
  | cons item tl ih =>
      intro stid Hin Hfresh Hnd
      cases stid with
      | zero =>
          cases item with
          | mk itrs tag =>
              simp at Hin
              rcases Hin with ⟨_, htag⟩
              subst tag
              apply List.nodup_cons.mpr
              constructor
              · simpa [requests] using Hfresh
              · simpa [requests] using Hnd
      | succ stid =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  exact ih stid (by simpa using Hin) (by simpa [requests] using Hfresh)
                    (by simpa [requests] using Hnd)
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid0, st0, no0⟩
                      have hcons : List.Nodup (rid0 :: requests tl) := by
                        simpa [requests] using Hnd
                      apply List.nodup_cons.mpr
                      constructor
                      · intro hmem
                        have hmem_old : rid0 ∈ requests tl := by
                          by_cases Hr : rid0 = rid
                          · subst rid0
                            exact False.elim (Hfresh (by simpa [requests] using Or.inl rfl))
                          · exact requests_set_none_mem stid es1 tl rid0
                              (requests_set_inl_mem_ne stid es1 tl rid rid0 st Hr hmem)
                        exact (List.nodup_cons.mp hcons).1 hmem_old
                      · exact ih stid (by simpa using Hin)
                          (by
                            intro hmem
                            exact Hfresh (by simpa [requests] using Or.inr hmem))
                          (List.nodup_cons.mp hcons).2
                  | inr arg =>
                      exact ih stid (by simpa using Hin) (by simpa [requests] using Hfresh)
                        (by simpa [requests] using Hnd)

@[rocq_alias HelpingOnOff.requests_id]
theorem requests_id (stid : Nat)
    (es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) :
    List.Nodup (requests tl) → List.Nodup (requests (tl.set stid (es1, none))) := by
  revert stid
  induction tl with
  | nil =>
      intro stid hnd
      cases stid <;> simp [requests]
  | cons item tl ih =>
      intro stid hnd
      cases stid with
      | zero =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  simpa [requests] using hnd
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid, st, no⟩
                      exact (List.nodup_cons.mp (by simpa [requests] using hnd)).2
                  | inr arg =>
                      simpa [requests] using hnd
      | succ stid =>
          cases item with
          | mk itrs tag =>
              cases tag with
              | none =>
                  exact ih stid (by simpa [requests] using hnd)
              | some tag' =>
                  cases tag' with
                  | inl req =>
                      rcases req with ⟨rid, st, no⟩
                      have hcons : List.Nodup (rid :: requests tl) := by
                        simpa [requests] using hnd
                      have htail_nd := (List.nodup_cons.mp hcons).2
                      have hnot := (List.nodup_cons.mp hcons).1
                      apply List.nodup_cons.mpr
                      constructor
                      · intro hin
                        exact hnot (requests_set_none_mem stid es1 tl rid hin)
                      · exact ih stid htail_nd
                  | inr arg =>
                      exact ih stid (by simpa [requests] using hnd)

@[rocq_alias HelpingOnOff.requests_fmap_snd]
theorem requests_fmap_snd (tl tl2 : List (HelpThreadPair.{g} («Σ» := «Σ»))) :
    tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2) =
      tl2.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2) →
    requests tl = requests tl2 := by
  revert tl2
  induction tl with
  | nil =>
      intro tl2 h
      cases tl2 with
      | nil => rfl
      | cons item tl2 =>
          simp at h
  | cons item tl ih =>
      intro tl2 h
      cases tl2 with
      | nil =>
          simp at h
      | cons item2 tl2 =>
          simp at h
          rcases h with ⟨hhead, htail⟩
          cases item with
          | mk itrs tag =>
              cases item2 with
              | mk itrs2 tag2 =>
                  simp at hhead
                  subst tag2
                  have hreq := ih tl2 htail
                  cases tag with
                  | none =>
                      simpa [requests] using hreq
                  | some tag' =>
                      cases tag' with
                      | inl req =>
                          rcases req with ⟨rid, st, no⟩
                          simpa [requests, hreq]
                      | inr arg =>
                          simpa [requests] using hreq

@[rocq_alias HelpingOnOff.reqmap_rel]
def reqmap_rel (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (reqmap : GMap Nat help_state.{g}) :
    Prop :=
  List.Nodup (requests tl) ∧
    (∃ f : Nat → Option Nat,
      (∀ ⦃x y⦄, (∃ z, f x = some z ∧ f y = some z) → x = y) ∧
      (∀ (stid : Nat),
        Iff (∃ stid2, f stid = some stid2)
          (∃ arg, (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
            some (some (Sum.inr arg)))) ∧
      (∀ (stid stid2 reqid : Nat) (arg : SAny.t.{g} × Option Namespace),
        f stid = some stid2 →
        (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
          some (some (Sum.inr (reqid, arg))) →
        (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid2]? =
          some (some (Sum.inl (reqid, help_state.InProgress, some arg))))) ∧
    (∀ (stid rid : Nat) (st : help_state.{g})
      (no : Option (SAny.t.{g} × Option Namespace)),
      (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
        some (some (Sum.inl (rid, st, no))) →
        PartialMap.get? reqmap rid = some st) ∧
    (∀ (rid : Nat) (N : Option Namespace) (arg : SAny.t.{g}),
      PartialMap.get? reqmap rid = some (help_state.Pend N arg) →
      ∃ stid : Nat, (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
        some (some (Sum.inl (rid, help_state.Pend N arg, none))))

theorem reqmap_rel_of_map_equiv (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap0 reqmap1 : GMap Nat help_state.{g}) :
    reqmap1 ≡ₘ reqmap0 →
    reqmap_rel tl reqmap0 →
    reqmap_rel tl reqmap1 := by
  intro Heq Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  refine ⟨Hnodup, Hfrel, ?_, ?_⟩
  · intro stid rid st no Hstid
    rw [Heq rid]
    exact Hlookup stid rid st no Hstid
  · intro rid N arg Hreq
    rw [Heq rid] at Hreq
    exact Hpend rid N arg Hreq

@[rocq_alias HelpingOnOff.reqmap_rel_Some]
theorem reqmap_rel_Some (reqmap : GMap Nat help_state.{g}) (rid : Nat)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (stid : Nat)
    (es : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (st : help_state.{g}) (no : Option (SAny.t.{g} × Option Namespace)) :
    tl[stid]? = some (es, some (Sum.inl (rid, st, no))) →
    reqmap_rel tl reqmap →
    PartialMap.get? reqmap rid = some st := by
  intro Hin Hrel
  exact Hrel.2.2.1 stid rid st no (by
    simp [Hin])

@[rocq_alias HelpingOnOff.reqmap_rel_Some_2]
theorem reqmap_rel_Some_2 (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap : GMap Nat help_state.{g}) (rid : Nat) (N : Option Namespace)
    (arg : SAny.t.{g}) :
    reqmap_rel tl reqmap →
    PartialMap.get? reqmap rid = some (help_state.Pend N arg) →
    ∃ (stid : Nat)
      (i_s i_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}),
      tl[stid]? = some ((i_s, i_t), some (Sum.inl (rid, help_state.Pend N arg, none))) := by
  intro Hrel Hlookup
  rcases Hrel.2.2.2 rid N arg Hlookup with ⟨stid, Hstid⟩
  cases Hitem : tl[stid]? with
  | none =>
      rw [List.getElem?_map, Hitem] at Hstid
      simp at Hstid
  | some item =>
      rw [List.getElem?_map, Hitem] at Hstid
      cases item with
      | mk itrs tag =>
          cases itrs with
          | mk i_s i_t =>
              simp at Hstid
              subst tag
              exact ⟨stid, i_s, i_t, by simpa using Hitem⟩

@[rocq_alias HelpingOnOff.reqmap_rel_id]
theorem reqmap_rel_id (stid : Nat)
    (es0 es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (r : HelpThreadTag.{g}) (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap : GMap Nat help_state.{g}) :
    tl[stid]? = some (es0, r) →
    reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, r)) reqmap := by
  intro Hin Hrel
  have Htags :
      ((tl.set stid (es1, r)).map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2)) =
        tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    by_cases Hi : i = stid
    · subst i
      have Hlt : stid < tl.length := Iris.Std.List.lookup_lt_Some Hin
      simp [List.getElem?_set_self Hlt, Hin]
    · rw [List.getElem?_set_ne (by intro h; exact Hi h.symm)]
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  constructor
  · have Hreq : requests (tl.set stid (es1, r)) = requests tl :=
      requests_fmap_snd (tl.set stid (es1, r)) tl Htags
    simpa [Hreq] using Hnodup
  · rcases Hfrel with ⟨f, Hinj, HfSome, HfMatch⟩
    constructor
    · refine ⟨f, Hinj, ?_, ?_⟩
      · intro stid0
        rw [Htags]
        exact HfSome stid0
      · intro stid0 stid2 reqid arg Hfstid Hstid
        rw [Htags] at Hstid
        rw [Htags]
        exact HfMatch stid0 stid2 reqid arg Hfstid Hstid
    · constructor
      · intro stid0 rid st no Hstid
        rw [Htags] at Hstid
        exact Hlookup stid0 rid st no Hstid
      · intro rid N arg Hreq
        rcases Hpend rid N arg Hreq with ⟨stid0, Hstid0⟩
        exact ⟨stid0, by
          rw [Htags]
          exact Hstid0⟩

theorem helpThreadPair_map_set_src (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (stid : Nat)
    (src tgt : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tag : HelpThreadTag.{g}) :
    (tl.set stid ((src, tgt), tag)).map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)) =
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).set stid src := by
  apply List.ext_getElem?
  intro i
  simp [List.getElem?_map, List.getElem?_set]

theorem helpThreadPair_map_set_tgt (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (stid : Nat)
    (src tgt : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tag : HelpThreadTag.{g}) :
    (tl.set stid ((src, tgt), tag)).map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)) =
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).set stid tgt := by
  apply List.ext_getElem?
  intro i
  simp [List.getElem?_map, List.getElem?_set]

def helpTagActive (ths : thpool.{g}) (i : Nat) :
    HelpThreadTag.{g} → Prop
  | some (Sum.inl (_, help_state.Pend _ _, _))
  | some (Sum.inl (_, help_state.InProgress, _)) =>
      ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
        ths[mtid_i]? = some (i, ro_i)
  | _ => True

theorem list_set_eq_self_of_getElem?_eq_some {A : Type u}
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

theorem list_set_comm_of_ne {A : Type u} (l : List A)
    {i j : Nat} (a b : A) (h : i ≠ j) :
    (l.set i a).set j b = (l.set j b).set i a := by
  apply List.ext_getElem?
  intro k
  by_cases hk_i : k = i
  · subst k
    have hji : j ≠ i := fun h' => h h'.symm
    simp [List.getElem?_set, hji, h]
  · by_cases hk_j : k = j
    · subst k
      simp [List.getElem?_set, hk_i, h]
    · have hki : i ≠ k := fun h' => hk_i h'.symm
      have hkj : j ≠ k := fun h' => hk_j h'.symm
      simp [List.getElem?_set, hk_i, hk_j, hki, hkj]

theorem list_set_left_overwritten_of_ne {A : Type u} (l : List A)
    {i j : Nat} (a b c : A) (h : i ≠ j) :
    ((l.set i a).set j b).set i c = (l.set j b).set i c := by
  rw [list_set_comm_of_ne (l := l) (i := i) (j := j) a b h]
  rw [List.set_set]

@[rocq_alias HelpingOnOff.reqmap_rel_id_2]
theorem reqmap_rel_id_2
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee rid : Nat)
    (arg arg2 : SAny.t.{g} × Option Namespace)
    (helper1 helpee1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}) :
    (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helper]? =
      some (some (Sum.inr (rid, arg))) →
    (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helpee]? =
      some (some (Sum.inl (rid, help_state.InProgress, some arg))) →
    reqmap_rel tl reqmap →
    (∃ f : Nat → Option Nat,
      (∀ ⦃x y⦄, (∃ z, f x = some z ∧ f y = some z) → x = y) ∧
      (∀ (stid : Nat),
        Iff (∃ stid2, f stid = some stid2)
          (∃ arg, (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
            some (some (Sum.inr arg)))) ∧
      (∀ (stid stid2 reqid : Nat) (arg : SAny.t.{g} × Option Namespace),
        f stid = some stid2 →
        (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
          some (some (Sum.inr (reqid, arg))) →
        (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid2]? =
          some (some (Sum.inl (reqid, help_state.InProgress, some arg)))) ∧
      f stid_helper = some stid_helpee) →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (Sum.inl
          (rid, help_state.InProgress, some arg2)))).set
        stid_helper (helper1, some (Sum.inr (rid, arg2))))
      (PartialMap.insert reqmap rid help_state.InProgress) := by
  intro Hhelper Hhelpee Hrel Hwit
  rcases Hrel with ⟨Hnodup, _Hfrel, Hlookup, Hpend⟩
  rcases Hwit with ⟨f, Hinj, HfSome, HfMatch, Hfstid⟩
  have Hhelper_ne_helpee : stid_helper ≠ stid_helpee := by
    intro h
    subst stid_helper
    rw [Hhelper] at Hhelpee
    simp at Hhelpee
  have Hhelpee_ne_helper : stid_helpee ≠ stid_helper := fun h => Hhelper_ne_helpee h.symm
  have Hlen_helper : stid_helper < tl.length := by
    simpa [List.length_map] using Iris.Std.List.lookup_lt_Some Hhelper
  have Hlen_helpee : stid_helpee < tl.length := by
    simpa [List.length_map] using Iris.Std.List.lookup_lt_Some Hhelpee
  have Hrid_not_removed :
      rid ∉ requests (tl.set stid_helpee (helpee1, none)) :=
    requests_set_none_not_mem_of_nodup stid_helpee helpee1 tl rid
      help_state.InProgress (some arg) Hhelpee Hnodup
  have Hnodup_helpee :
      List.Nodup
        (requests (tl.set stid_helpee
          (helpee1, some (Sum.inl (rid, help_state.InProgress, some arg2))))) :=
    by
      have Hnodup_none :
          List.Nodup
            (requests (tl.set stid_helpee
              (helpee1, some (Sum.inl (rid, help_state.InProgress, none))))) :=
        requests_set_inl_nodup stid_helpee helpee1 tl rid help_state.InProgress
          help_state.InProgress (some arg) Hhelpee Hnodup Hrid_not_removed
      simpa [requests_set_inl_no_irrel stid_helpee helpee1 tl rid
        help_state.InProgress (some arg2)] using Hnodup_none
  have Hhelper_after_helpee :
      ((tl.set stid_helpee
          (helpee1, some (Sum.inl (rid, help_state.InProgress, some arg2)))).map
        (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helper]? =
          some (some (Sum.inr (rid, arg))) := by
    rw [List.getElem?_map] at Hhelper ⊢
    simpa [List.getElem?_set, Hhelpee_ne_helper] using Hhelper
  constructor
  · rw [requests_set_inr_of_map_noninl stid_helper helper1 (rid, arg2)
      (tl.set stid_helpee
        (helpee1, some (Sum.inl (rid, help_state.InProgress, some arg2))))
      (Or.inr ⟨(rid, arg), Hhelper_after_helpee⟩)]
    exact Hnodup_helpee
  · constructor
    · refine ⟨f, Hinj, ?_, ?_⟩
      · intro stid
        constructor
        · intro hsome
          by_cases Hstid_helper : stid = stid_helper
          · subst stid
            refine ⟨(rid, arg2), ?_⟩
            have Hlen :
                stid_helper <
                  (tl.set stid_helpee
                    (helpee1, some (Sum.inl (rid, help_state.InProgress, some arg2)))).length := by
              simpa [List.length_set] using Hlen_helper
            rw [List.getElem?_map, List.getElem?_set_self Hlen]
            simp
          · rcases (HfSome stid).mp hsome with ⟨arg0, Harg0⟩
            by_cases Hstid_helpee : stid = stid_helpee
            · subst stid
              rw [Hhelpee] at Harg0
              simp at Harg0
            · refine ⟨arg0, ?_⟩
              rw [List.getElem?_map] at Harg0 ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Harg0
        · intro harg
          rcases harg with ⟨arg0, Harg0⟩
          by_cases Hstid_helper : stid = stid_helper
          · subst stid
            exact ⟨stid_helpee, Hfstid⟩
          · by_cases Hstid_helpee : stid = stid_helpee
            · subst stid
              rw [List.getElem?_map] at Harg0
              have Hlen :
                  stid_helpee <
                    (tl.set stid_helpee
                      (helpee1, some (Sum.inl (rid, help_state.InProgress, some arg2)))).length := by
                simpa [List.length_set] using Hlen_helpee
              have Houter : stid_helper ≠ stid_helpee := Hhelper_ne_helpee
              simp [List.getElem?_set, Houter, List.getElem?_set_self Hlen] at Harg0
            · apply (HfSome stid).mpr
              refine ⟨arg0, ?_⟩
              rw [List.getElem?_map] at Harg0 ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Harg0
      · intro stid stid2 reqid arg0 Hfstid0 Hstid
        by_cases Hstid_helper : stid = stid_helper
        · subst stid
          have Harg_eq : reqid = rid ∧ arg0 = arg2 := by
            rw [List.getElem?_map] at Hstid
            have Hlen :
                stid_helper <
                  (tl.set stid_helpee
                    (helpee1, some (Sum.inl (rid, help_state.InProgress, some arg2)))).length := by
              simpa [List.length_set] using Hlen_helper
            simp [List.getElem?_set_self Hlen] at Hstid
            rcases Hstid with ⟨hrid, harg⟩
            exact ⟨hrid.symm, harg.symm⟩
          rcases Harg_eq with ⟨Hreqid, Harg0eq⟩
          subst reqid
          subst arg0
          have Hstid2 : stid2 = stid_helpee := by
            rw [Hfstid] at Hfstid0
            exact (Option.some.inj Hfstid0).symm
          subst stid2
          rw [List.getElem?_map]
          rw [List.getElem?_set_ne Hhelper_ne_helpee]
          rw [List.getElem?_set_self Hlen_helpee]
          simp
        · by_cases Hstid_helpee : stid = stid_helpee
          · subst stid
            rw [List.getElem?_map] at Hstid
            have Hlen :
                stid_helpee <
                  (tl.set stid_helpee
                    (helpee1, some (Sum.inl (rid, help_state.InProgress, some arg2)))).length := by
              simpa [List.length_set] using Hlen_helpee
            have Houter : stid_helper ≠ stid_helpee := Hhelper_ne_helpee
            simp [List.getElem?_set, Houter, List.getElem?_set_self Hlen] at Hstid
          · have HstidOld :
                (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                  some (some (Sum.inr (reqid, arg0))) := by
              rw [List.getElem?_map] at Hstid ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Hstid
            have HtargetOld := HfMatch stid stid2 reqid arg0 Hfstid0 HstidOld
            by_cases Htarget_helper : stid2 = stid_helper
            · subst stid2
              rw [Hhelper] at HtargetOld
              simp at HtargetOld
            · by_cases Htarget_helpee : stid2 = stid_helpee
              · subst stid2
                have Hsame : stid = stid_helper :=
                  Hinj ⟨stid_helpee, Hfstid0, Hfstid⟩
                exact False.elim (Hstid_helper Hsame)
              · rw [List.getElem?_map] at HtargetOld ⊢
                have Houter : stid_helper ≠ stid2 := fun h => Htarget_helper h.symm
                have Hinner : stid_helpee ≠ stid2 := fun h => Htarget_helpee h.symm
                simpa [List.getElem?_set, Houter, Hinner] using HtargetOld
    · constructor
      · intro stid rid1 st no Hstid
        by_cases Hstid_helper : stid = stid_helper
        · subst stid
          rw [List.getElem?_map] at Hstid
          have Hlen :
              stid_helper <
                (tl.set stid_helpee
                  (helpee1, some (Sum.inl (rid, help_state.InProgress, some arg2)))).length := by
            simpa [List.length_set] using Hlen_helper
          simp [List.getElem?_set_self Hlen] at Hstid
        · by_cases Hstid_helpee : stid = stid_helpee
          · subst stid
            rw [List.getElem?_map] at Hstid
            have Houter : stid_helper ≠ stid_helpee := Hhelper_ne_helpee
            rw [List.getElem?_set_ne Houter] at Hstid
            rw [List.getElem?_set_self Hlen_helpee] at Hstid
            simp at Hstid
            rcases Hstid with ⟨rfl, rfl, rfl⟩
            rw [Iris.Std.lookup_insert]
          · have HstidOld :
                (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                  some (some (Sum.inl (rid1, st, no))) := by
              rw [List.getElem?_map] at Hstid ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Hstid
            by_cases Hrid : rid = rid1
            · subst rid1
              have HstidRemoved :
                  ((tl.set stid_helpee (helpee1, none)).map
                    (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                    some (some (Sum.inl (rid, st, no))) := by
                rw [List.getElem?_map] at HstidOld ⊢
                have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
                simpa [List.getElem?_set, Hinner] using HstidOld
              exact False.elim
                (Hrid_not_removed
                  (requests_mem_of_map_inl (tl.set stid_helpee (helpee1, none))
                    stid rid st no HstidRemoved))
            · rw [Iris.Std.lookup_insert_ne Hrid]
              exact Hlookup stid rid1 st no HstidOld
      · intro rid1 N arg0 Hreq
        by_cases Hrid : rid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at Hreq
          cases Hreq
        · rw [Iris.Std.lookup_insert_ne Hrid] at Hreq
          rcases Hpend rid1 N arg0 Hreq with ⟨stid, Hstid⟩
          by_cases Hstid_helper : stid = stid_helper
          · subst stid
            rw [Hhelper] at Hstid
            simp at Hstid
          · by_cases Hstid_helpee : stid = stid_helpee
            · subst stid
              rw [Hhelpee] at Hstid
              simp at Hstid
            · refine ⟨stid, ?_⟩
              rw [List.getElem?_map] at Hstid ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Hstid

@[rocq_alias HelpingOnOff.reqmap_rel_inprogress_done]
theorem reqmap_rel_inprogress_done
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee reqid : Nat) (arg : SAny.t.{g} × Option Namespace)
    (ret : SAny.t.{g})
    (helper1 helpee1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}) :
    (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helper]? =
      some (some (Sum.inr (reqid, arg))) →
    (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helpee]? =
      some (some (Sum.inl (reqid, help_state.InProgress, some arg))) →
    reqmap_rel tl reqmap →
    (∃ f : Nat → Option Nat,
      (∀ ⦃x y⦄, (∃ z, f x = some z ∧ f y = some z) → x = y) ∧
      (∀ (stid : Nat),
        Iff (∃ stid2, f stid = some stid2)
          (∃ arg, (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
            some (some (Sum.inr arg)))) ∧
      (∀ (stid stid2 reqid : Nat) (arg : SAny.t.{g} × Option Namespace),
        f stid = some stid2 →
        (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
          some (some (Sum.inr (reqid, arg))) →
        (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid2]? =
          some (some (Sum.inl (reqid, help_state.InProgress, some arg)))) ∧
      f stid_helper = some stid_helpee) →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (Sum.inl
          (reqid, help_state.Done ret, none)))).set
        stid_helper (helper1, none))
      (PartialMap.insert reqmap reqid (help_state.Done ret)) := by
  intro Hhelper Hhelpee Hrel Hwit
  rcases Hrel with ⟨Hnodup, _Hfrel, Hlookup, Hpend⟩
  rcases Hwit with ⟨f, Hinj, HfSome, HfMatch, Hfstid⟩
  have Hhelper_ne_helpee : stid_helper ≠ stid_helpee := by
    intro h
    subst stid_helper
    rw [Hhelper] at Hhelpee
    simp at Hhelpee
  have Hhelpee_ne_helper : stid_helpee ≠ stid_helper := fun h => Hhelper_ne_helpee h.symm
  have Hlen_helper : stid_helper < tl.length := by
    simpa [List.length_map] using Iris.Std.List.lookup_lt_Some Hhelper
  have Hlen_helpee : stid_helpee < tl.length := by
    simpa [List.length_map] using Iris.Std.List.lookup_lt_Some Hhelpee
  have Hrid_not_removed :
      reqid ∉ requests (tl.set stid_helpee (helpee1, none)) :=
    requests_set_none_not_mem_of_nodup stid_helpee helpee1 tl reqid
      help_state.InProgress (some arg) Hhelpee Hnodup
  have Hnodup_helpee :
      List.Nodup
        (requests (tl.set stid_helpee
          (helpee1, some (Sum.inl (reqid, help_state.Done ret, none))))) :=
    requests_set_inl_nodup stid_helpee helpee1 tl reqid
      (help_state.Done ret) help_state.InProgress (some arg) Hhelpee Hnodup Hrid_not_removed
  constructor
  · exact requests_id stid_helper helper1
      (tl.set stid_helpee (helpee1, some (Sum.inl (reqid, help_state.Done ret, none))))
      Hnodup_helpee
  · constructor
    · refine ⟨(fun x => if x = stid_helper then none else f x), ?_, ?_, ?_⟩
      · intro x y hxy
        by_cases Hx : x = stid_helper
        · subst x
          by_cases Hy : y = stid_helper
          · exact Hy.symm
          · rcases hxy with ⟨z, hx, hy⟩
            simp at hx
        · by_cases Hy : y = stid_helper
          · subst y
            rcases hxy with ⟨z, hx, hy⟩
            simp at hy
          · apply Hinj
            rcases hxy with ⟨z, hx, hy⟩
            refine ⟨z, ?_, ?_⟩
            · simpa [Hx] using hx
            · simpa [Hy] using hy
      · intro stid
        constructor
        · intro hsome
          by_cases Hstid_helper : stid = stid_helper
          · subst stid
            rcases hsome with ⟨stid2, hstid2⟩
            simp at hstid2
          · have hsome_old : ∃ stid2, f stid = some stid2 := by
              rcases hsome with ⟨stid2, hstid2⟩
              exact ⟨stid2, by simpa [Hstid_helper] using hstid2⟩
            rcases (HfSome stid).mp hsome_old with ⟨arg0, Harg0⟩
            by_cases Hstid_helpee : stid = stid_helpee
            · subst stid
              rw [Hhelpee] at Harg0
              simp at Harg0
            · refine ⟨arg0, ?_⟩
              rw [List.getElem?_map] at Harg0 ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Harg0
        · intro harg
          rcases harg with ⟨arg0, Harg0⟩
          by_cases Hstid_helper : stid = stid_helper
          · subst stid
            rw [List.getElem?_map] at Harg0
            have Hlen :
                stid_helper <
                  (tl.set stid_helpee
                    (helpee1, some (Sum.inl (reqid, help_state.Done ret, none)))).length := by
              simpa [List.length_set] using Hlen_helper
            simp [List.getElem?_set_self Hlen] at Harg0
          · by_cases Hstid_helpee : stid = stid_helpee
            · subst stid
              rw [List.getElem?_map] at Harg0
              rw [List.getElem?_set_ne Hhelper_ne_helpee] at Harg0
              rw [List.getElem?_set_self Hlen_helpee] at Harg0
              simp at Harg0
            · have HargOld :
                  (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                    some (some (Sum.inr arg0)) := by
                rw [List.getElem?_map] at Harg0 ⊢
                have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
                have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
                simpa [List.getElem?_set, Houter, Hinner] using Harg0
              rcases (HfSome stid).mpr ⟨arg0, HargOld⟩ with ⟨stid2, hstid2⟩
              refine ⟨stid2, ?_⟩
              simpa [Hstid_helper] using hstid2
      · intro stid stid2 rid1 arg0 Hfstid0 Hstid
        by_cases Hstid_helper : stid = stid_helper
        · subst stid
          simp at Hfstid0
        · have HfstidOld : f stid = some stid2 := by
            simpa [Hstid_helper] using Hfstid0
          by_cases Hstid_helpee : stid = stid_helpee
          · subst stid
            rw [List.getElem?_map] at Hstid
            rw [List.getElem?_set_ne Hhelper_ne_helpee] at Hstid
            rw [List.getElem?_set_self Hlen_helpee] at Hstid
            simp at Hstid
          · have HstidOld :
                (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                  some (some (Sum.inr (rid1, arg0))) := by
              rw [List.getElem?_map] at Hstid ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Hstid
            have HtargetOld := HfMatch stid stid2 rid1 arg0 HfstidOld HstidOld
            by_cases Htarget_helper : stid2 = stid_helper
            · subst stid2
              rw [Hhelper] at HtargetOld
              simp at HtargetOld
            · by_cases Htarget_helpee : stid2 = stid_helpee
              · subst stid2
                have Hsame : stid = stid_helper :=
                  Hinj ⟨stid_helpee, HfstidOld, Hfstid⟩
                exact False.elim (Hstid_helper Hsame)
              · rw [List.getElem?_map] at HtargetOld ⊢
                have Houter : stid_helper ≠ stid2 := fun h => Htarget_helper h.symm
                have Hinner : stid_helpee ≠ stid2 := fun h => Htarget_helpee h.symm
                simpa [List.getElem?_set, Houter, Hinner] using HtargetOld
    · constructor
      · intro stid rid1 st no Hstid
        by_cases Hstid_helper : stid = stid_helper
        · subst stid
          rw [List.getElem?_map] at Hstid
          have Hlen :
              stid_helper <
                (tl.set stid_helpee
                  (helpee1, some (Sum.inl (reqid, help_state.Done ret, none)))).length := by
            simpa [List.length_set] using Hlen_helper
          simp [List.getElem?_set_self Hlen] at Hstid
        · by_cases Hstid_helpee : stid = stid_helpee
          · subst stid
            rw [List.getElem?_map] at Hstid
            rw [List.getElem?_set_ne Hhelper_ne_helpee] at Hstid
            rw [List.getElem?_set_self Hlen_helpee] at Hstid
            simp at Hstid
            rcases Hstid with ⟨rfl, rfl, rfl⟩
            rw [Iris.Std.lookup_insert]
          · have HstidOld :
                (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                  some (some (Sum.inl (rid1, st, no))) := by
              rw [List.getElem?_map] at Hstid ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Hstid
            by_cases Hrid : reqid = rid1
            · subst rid1
              have HstidRemoved :
                  ((tl.set stid_helpee (helpee1, none)).map
                    (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                    some (some (Sum.inl (reqid, st, no))) := by
                rw [List.getElem?_map] at HstidOld ⊢
                have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
                simpa [List.getElem?_set, Hinner] using HstidOld
              exact False.elim
                (Hrid_not_removed
                  (requests_mem_of_map_inl (tl.set stid_helpee (helpee1, none))
                    stid reqid st no HstidRemoved))
            · rw [Iris.Std.lookup_insert_ne Hrid]
              exact Hlookup stid rid1 st no HstidOld
      · intro rid1 N arg0 Hreq
        by_cases Hrid : reqid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at Hreq
          cases Hreq
        · rw [Iris.Std.lookup_insert_ne Hrid] at Hreq
          rcases Hpend rid1 N arg0 Hreq with ⟨stid, Hstid⟩
          by_cases Hstid_helper : stid = stid_helper
          · subst stid
            rw [Hhelper] at Hstid
            simp at Hstid
          · by_cases Hstid_helpee : stid = stid_helpee
            · subst stid
              rw [Hhelpee] at Hstid
              simp at Hstid
            · refine ⟨stid, ?_⟩
              rw [List.getElem?_map] at Hstid ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Hstid

@[rocq_alias HelpingOnOff.reqmap_rel_pend_inprogress]
theorem reqmap_rel_pend_inprogress
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee rid : Nat) (N : Option Namespace)
    (jid arg : SAny.t.{g})
    (helper0 helper1 helpee0 helpee1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}) :
    tl[stid_helper]? = some (helper0, none) →
    tl[stid_helpee]? =
      some (helpee0, some (Sum.inl (rid, help_state.Pend N jid, none))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (Sum.inl
          (rid, help_state.InProgress, some (arg, N))))).set
        stid_helper (helper1, some (Sum.inr (rid, (arg, N)))))
      (PartialMap.insert reqmap rid help_state.InProgress) := by
  intro Hhelper Hhelpee Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  rcases Hfrel with ⟨f, Hinj, HfSome, HfMatch⟩
  have HhelperMap :
      (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helper]? = some none := by
    simp [Hhelper]
  have HhelpeeMap :
      (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helpee]? =
        some (some (Sum.inl (rid, help_state.Pend N jid, none))) := by
    simp [Hhelpee]
  have Hhelper_ne_helpee : stid_helper ≠ stid_helpee := by
    intro h
    subst stid_helper
    rw [Hhelper] at Hhelpee
    simp at Hhelpee
  have Hhelpee_ne_helper : stid_helpee ≠ stid_helper := fun h => Hhelper_ne_helpee h.symm
  have Hlen_helper : stid_helper < tl.length := Iris.Std.List.lookup_lt_Some Hhelper
  have Hlen_helpee : stid_helpee < tl.length := Iris.Std.List.lookup_lt_Some Hhelpee
  have Hrid_not_removed :
      rid ∉ requests (tl.set stid_helpee (helpee1, none)) :=
    requests_set_none_not_mem_of_nodup stid_helpee helpee1 tl rid
      (help_state.Pend N jid) none HhelpeeMap Hnodup
  have Hnodup_helpee :
      List.Nodup
        (requests (tl.set stid_helpee
          (helpee1, some (Sum.inl (rid, help_state.InProgress, some (arg, N)))))) := by
    have Hnodup_none :
        List.Nodup
          (requests (tl.set stid_helpee
            (helpee1, some (Sum.inl (rid, help_state.InProgress, none))))) :=
      requests_set_inl_nodup stid_helpee helpee1 tl rid help_state.InProgress
        (help_state.Pend N jid) none HhelpeeMap Hnodup Hrid_not_removed
    simpa [requests_set_inl_no_irrel stid_helpee helpee1 tl rid
      help_state.InProgress (some (arg, N))] using Hnodup_none
  have Hhelper_after_helpee :
      ((tl.set stid_helpee
          (helpee1, some (Sum.inl (rid, help_state.InProgress, some (arg, N))))).map
        (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helper]? = some none := by
    rw [List.getElem?_map] at HhelperMap ⊢
    simpa [List.getElem?_set, Hhelpee_ne_helper] using HhelperMap
  constructor
  · rw [requests_set_inr_of_map_noninl stid_helper helper1 (rid, (arg, N))
      (tl.set stid_helpee
        (helpee1, some (Sum.inl (rid, help_state.InProgress, some (arg, N)))))
      (Or.inl Hhelper_after_helpee)]
    exact Hnodup_helpee
  · constructor
    · refine ⟨(fun x => if x = stid_helper then some stid_helpee else f x), ?_, ?_, ?_⟩
      · intro x y hxy
        by_cases Hx : x = stid_helper
        · subst x
          by_cases Hy : y = stid_helper
          · exact Hy.symm
          · rcases hxy with ⟨z, hx, hy⟩
            simp at hx
            subst z
            have HyOld : f y = some stid_helpee := by simpa [Hy] using hy
            rcases (HfSome y).mp ⟨stid_helpee, HyOld⟩ with ⟨argY, HargY⟩
            rcases argY with ⟨ridY, argY⟩
            have Htarget := HfMatch y stid_helpee ridY argY HyOld HargY
            rw [HhelpeeMap] at Htarget
            simp at Htarget
        · by_cases Hy : y = stid_helper
          · subst y
            rcases hxy with ⟨z, hx, hy⟩
            simp at hy
            subst z
            have HxOld : f x = some stid_helpee := by simpa [Hx] using hx
            rcases (HfSome x).mp ⟨stid_helpee, HxOld⟩ with ⟨argX, HargX⟩
            rcases argX with ⟨ridX, argX⟩
            have Htarget := HfMatch x stid_helpee ridX argX HxOld HargX
            rw [HhelpeeMap] at Htarget
            simp at Htarget
          · apply Hinj
            rcases hxy with ⟨z, hx, hy⟩
            refine ⟨z, ?_, ?_⟩
            · simpa [Hx] using hx
            · simpa [Hy] using hy
      · intro stid
        constructor
        · intro hsome
          by_cases Hstid_helper : stid = stid_helper
          · subst stid
            refine ⟨(rid, (arg, N)), ?_⟩
            have Hlen :
                stid_helper <
                  (tl.set stid_helpee
                    (helpee1, some (Sum.inl (rid, help_state.InProgress, some (arg, N))))).length := by
              simpa [List.length_set] using Hlen_helper
            rw [List.getElem?_map, List.getElem?_set_self Hlen]
            simp
          · have hsome_old : ∃ stid2, f stid = some stid2 := by
              rcases hsome with ⟨stid2, hstid2⟩
              exact ⟨stid2, by simpa [Hstid_helper] using hstid2⟩
            rcases (HfSome stid).mp hsome_old with ⟨arg0, Harg0⟩
            by_cases Hstid_helpee : stid = stid_helpee
            · subst stid
              rw [HhelpeeMap] at Harg0
              simp at Harg0
            · refine ⟨arg0, ?_⟩
              rw [List.getElem?_map] at Harg0 ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Harg0
        · intro harg
          rcases harg with ⟨arg0, Harg0⟩
          by_cases Hstid_helper : stid = stid_helper
          · subst stid
            exact ⟨stid_helpee, by simp⟩
          · by_cases Hstid_helpee : stid = stid_helpee
            · subst stid
              rw [List.getElem?_map] at Harg0
              rw [List.getElem?_set_ne Hhelper_ne_helpee] at Harg0
              rw [List.getElem?_set_self Hlen_helpee] at Harg0
              simp at Harg0
            · have HargOld :
                  (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                    some (some (Sum.inr arg0)) := by
                rw [List.getElem?_map] at Harg0 ⊢
                have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
                have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
                simpa [List.getElem?_set, Houter, Hinner] using Harg0
              rcases (HfSome stid).mpr ⟨arg0, HargOld⟩ with ⟨stid2, hstid2⟩
              refine ⟨stid2, ?_⟩
              simpa [Hstid_helper] using hstid2
      · intro stid stid2 rid1 arg0 Hfstid0 Hstid
        by_cases Hstid_helper : stid = stid_helper
        · subst stid
          have Hstid2 : stid2 = stid_helpee := by
            simp at Hfstid0
            exact Hfstid0.symm
          subst stid2
          have Harg_eq : rid1 = rid ∧ arg0 = (arg, N) := by
            rw [List.getElem?_map] at Hstid
            have Hlen :
                stid_helper <
                  (tl.set stid_helpee
                    (helpee1, some (Sum.inl (rid, help_state.InProgress, some (arg, N))))).length := by
              simpa [List.length_set] using Hlen_helper
            simp [List.getElem?_set_self Hlen] at Hstid
            rcases Hstid with ⟨hrid, harg⟩
            exact ⟨hrid.symm, harg.symm⟩
          rcases Harg_eq with ⟨Hrid1, Harg0⟩
          subst rid1
          subst arg0
          rw [List.getElem?_map]
          rw [List.getElem?_set_ne Hhelper_ne_helpee]
          rw [List.getElem?_set_self Hlen_helpee]
          simp
        · have HfstidOld : f stid = some stid2 := by
            simpa [Hstid_helper] using Hfstid0
          by_cases Hstid_helpee : stid = stid_helpee
          · subst stid
            rw [List.getElem?_map] at Hstid
            rw [List.getElem?_set_ne Hhelper_ne_helpee] at Hstid
            rw [List.getElem?_set_self Hlen_helpee] at Hstid
            simp at Hstid
          · have HstidOld :
                (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                  some (some (Sum.inr (rid1, arg0))) := by
              rw [List.getElem?_map] at Hstid ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Hstid
            have HtargetOld := HfMatch stid stid2 rid1 arg0 HfstidOld HstidOld
            by_cases Htarget_helper : stid2 = stid_helper
            · subst stid2
              rw [HhelperMap] at HtargetOld
              simp at HtargetOld
            · by_cases Htarget_helpee : stid2 = stid_helpee
              · subst stid2
                rw [HhelpeeMap] at HtargetOld
                simp at HtargetOld
              · rw [List.getElem?_map] at HtargetOld ⊢
                have Houter : stid_helper ≠ stid2 := fun h => Htarget_helper h.symm
                have Hinner : stid_helpee ≠ stid2 := fun h => Htarget_helpee h.symm
                simpa [List.getElem?_set, Houter, Hinner] using HtargetOld
    · constructor
      · intro stid rid1 st no Hstid
        by_cases Hstid_helper : stid = stid_helper
        · subst stid
          rw [List.getElem?_map] at Hstid
          have Hlen :
              stid_helper <
                (tl.set stid_helpee
                  (helpee1, some (Sum.inl (rid, help_state.InProgress, some (arg, N))))).length := by
            simpa [List.length_set] using Hlen_helper
          simp [List.getElem?_set_self Hlen] at Hstid
        · by_cases Hstid_helpee : stid = stid_helpee
          · subst stid
            rw [List.getElem?_map] at Hstid
            rw [List.getElem?_set_ne Hhelper_ne_helpee] at Hstid
            rw [List.getElem?_set_self Hlen_helpee] at Hstid
            simp at Hstid
            rcases Hstid with ⟨rfl, rfl, rfl⟩
            rw [Iris.Std.lookup_insert]
          · have HstidOld :
                (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                  some (some (Sum.inl (rid1, st, no))) := by
              rw [List.getElem?_map] at Hstid ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Hstid
            by_cases Hrid : rid = rid1
            · subst rid1
              have HstidRemoved :
                  ((tl.set stid_helpee (helpee1, none)).map
                    (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                    some (some (Sum.inl (rid, st, no))) := by
                rw [List.getElem?_map] at HstidOld ⊢
                have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
                simpa [List.getElem?_set, Hinner] using HstidOld
              exact False.elim
                (Hrid_not_removed
                  (requests_mem_of_map_inl (tl.set stid_helpee (helpee1, none))
                    stid rid st no HstidRemoved))
            · rw [Iris.Std.lookup_insert_ne Hrid]
              exact Hlookup stid rid1 st no HstidOld
      · intro rid1 N1 arg1 Hreq
        by_cases Hrid : rid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at Hreq
          cases Hreq
        · rw [Iris.Std.lookup_insert_ne Hrid] at Hreq
          rcases Hpend rid1 N1 arg1 Hreq with ⟨stid, Hstid⟩
          by_cases Hstid_helper : stid = stid_helper
          · subst stid
            rw [HhelperMap] at Hstid
            simp at Hstid
          · by_cases Hstid_helpee : stid = stid_helpee
            · subst stid
              rw [HhelpeeMap] at Hstid
              simp at Hstid
              exact False.elim (Hrid Hstid.1)
            · refine ⟨stid, ?_⟩
              rw [List.getElem?_map] at Hstid ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              simpa [List.getElem?_set, Houter, Hinner] using Hstid

theorem reqmap_rel_pend_inprogress_done
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee rid : Nat) (N : Option Namespace)
    (jid arg ret : SAny.t.{g})
    (helper0 helper1 helpee0 helpee1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}) :
    tl[stid_helper]? = some (helper0, none) →
    tl[stid_helpee]? =
      some (helpee0, some (Sum.inl (rid, help_state.Pend N jid, none))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (Sum.inl
          (rid, help_state.Done ret, none)))).set
        stid_helper (helper1, none))
      (PartialMap.insert (PartialMap.insert reqmap rid help_state.InProgress)
        rid (help_state.Done ret)) := by
  intro Hhelper Hhelpee Hrel
  rcases Hrel with ⟨Hnodup, ⟨f, Hinj, HfSome, HfMatch⟩, Hlookup, Hpend⟩
  have HhelperMap :
      (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helper]? =
        some none := by
    simp [Hhelper]
  have HhelpeeMap :
      (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helpee]? =
        some (some (Sum.inl (rid, help_state.Pend N jid, none))) := by
    simp [Hhelpee]
  have Hhelper_ne_helpee : stid_helper ≠ stid_helpee := by
    intro h
    subst stid_helper
    rw [Hhelper] at Hhelpee
    simp at Hhelpee
  have Hhelpee_ne_helper : stid_helpee ≠ stid_helper := fun h => Hhelper_ne_helpee h.symm
  have Hlen_helper : stid_helper < tl.length := Iris.Std.List.lookup_lt_Some Hhelper
  have Hlen_helpee : stid_helpee < tl.length := Iris.Std.List.lookup_lt_Some Hhelpee
  let helperTag : HelpThreadTag.{g} := some (Sum.inr (rid, (arg, N)))
  let helpeeInProgressTag : HelpThreadTag.{g} :=
    some (Sum.inl (rid, help_state.InProgress, some (arg, N)))
  let helpeeDoneTag : HelpThreadTag.{g} :=
    some (Sum.inl (rid, help_state.Done ret, none))
  let tl_ip : List (HelpThreadPair.{g} («Σ» := «Σ»)) :=
    (tl.set stid_helpee (helpee1, helpeeInProgressTag)).set
      stid_helper (helper1, helperTag)
  have Hrel_ip :
      reqmap_rel tl_ip
        (PartialMap.insert reqmap rid help_state.InProgress) := by
    dsimp [tl_ip, helperTag, helpeeInProgressTag]
    exact
      reqmap_rel_pend_inprogress tl reqmap stid_helper stid_helpee rid N jid arg
        helper0 helper1 helpee0 helpee1 Hhelper Hhelpee
        ⟨Hnodup, ⟨f, Hinj, HfSome, HfMatch⟩, Hlookup, Hpend⟩
  have Hhelper_ip :
      (tl_ip.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helper]? =
        some helperTag := by
    dsimp [tl_ip]
    rw [List.getElem?_map]
    have Hlen :
        stid_helper < (tl.set stid_helpee (helpee1, helpeeInProgressTag)).length := by
      simpa [List.length_set] using Hlen_helper
    rw [List.getElem?_set_self Hlen]
    rfl
  have Hhelpee_ip :
      (tl_ip.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid_helpee]? =
        some helpeeInProgressTag := by
    dsimp [tl_ip]
    rw [List.getElem?_map]
    rw [List.getElem?_set_ne Hhelper_ne_helpee]
    rw [List.getElem?_set_self Hlen_helpee]
    rfl
  have Hwit :
      ∃ f' : Nat → Option Nat,
        (∀ ⦃x y⦄, (∃ z, f' x = some z ∧ f' y = some z) → x = y) ∧
        (∀ (stid : Nat),
          Iff (∃ stid2, f' stid = some stid2)
            (∃ arg, (tl_ip.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
              some (some (Sum.inr arg)))) ∧
        (∀ (stid stid2 reqid : Nat) (arg : SAny.t.{g} × Option Namespace),
          f' stid = some stid2 →
          (tl_ip.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
            some (some (Sum.inr (reqid, arg))) →
          (tl_ip.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid2]? =
            some (some (Sum.inl (reqid, help_state.InProgress, some arg)))) ∧
        f' stid_helper = some stid_helpee := by
    refine ⟨(fun x => if x = stid_helper then some stid_helpee else f x), ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      by_cases Hx : x = stid_helper
      · subst x
        by_cases Hy : y = stid_helper
        · exact Hy.symm
        · rcases hxy with ⟨z, hx, hy⟩
          simp at hx
          subst z
          have HyOld : f y = some stid_helpee := by simpa [Hy] using hy
          rcases (HfSome y).mp ⟨stid_helpee, HyOld⟩ with ⟨argY, HargY⟩
          rcases argY with ⟨ridY, argY⟩
          have Htarget := HfMatch y stid_helpee ridY argY HyOld HargY
          rw [HhelpeeMap] at Htarget
          simp at Htarget
      · by_cases Hy : y = stid_helper
        · subst y
          rcases hxy with ⟨z, hx, hy⟩
          simp at hy
          subst z
          have HxOld : f x = some stid_helpee := by simpa [Hx] using hx
          rcases (HfSome x).mp ⟨stid_helpee, HxOld⟩ with ⟨argX, HargX⟩
          rcases argX with ⟨ridX, argX⟩
          have Htarget := HfMatch x stid_helpee ridX argX HxOld HargX
          rw [HhelpeeMap] at Htarget
          simp at Htarget
        · apply Hinj
          rcases hxy with ⟨z, hx, hy⟩
          refine ⟨z, ?_, ?_⟩
          · simpa [Hx] using hx
          · simpa [Hy] using hy
    · intro stid
      constructor
      · intro hsome
        by_cases Hstid_helper : stid = stid_helper
        · subst stid
          refine ⟨(rid, (arg, N)), ?_⟩
          have Hlen :
              stid_helper < (tl.set stid_helpee (helpee1, helpeeInProgressTag)).length := by
            simpa [List.length_set] using Hlen_helper
          rw [List.getElem?_map, List.getElem?_set_self Hlen]
          simp [helperTag]
        · have hsome_old : ∃ stid2, f stid = some stid2 := by
            rcases hsome with ⟨stid2, hstid2⟩
            exact ⟨stid2, by simpa [Hstid_helper] using hstid2⟩
          rcases (HfSome stid).mp hsome_old with ⟨arg0, Harg0⟩
          by_cases Hstid_helpee : stid = stid_helpee
          · subst stid
            rw [HhelpeeMap] at Harg0
            simp at Harg0
          · refine ⟨arg0, ?_⟩
            rw [List.getElem?_map] at Harg0 ⊢
            have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
            have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
            dsimp [tl_ip]
            simpa [List.getElem?_set, Houter, Hinner] using Harg0
      · intro harg
        rcases harg with ⟨arg0, Harg0⟩
        by_cases Hstid_helper : stid = stid_helper
        · subst stid
          exact ⟨stid_helpee, by simp⟩
        · by_cases Hstid_helpee : stid = stid_helpee
          · subst stid
            rw [List.getElem?_map] at Harg0
            dsimp [tl_ip] at Harg0
            rw [List.getElem?_set_ne Hhelper_ne_helpee] at Harg0
            rw [List.getElem?_set_self Hlen_helpee] at Harg0
            simp [helpeeInProgressTag] at Harg0
          · have HargOld :
                (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                  some (some (Sum.inr arg0)) := by
              rw [List.getElem?_map] at Harg0 ⊢
              have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
              have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
              dsimp [tl_ip] at Harg0
              simpa [List.getElem?_set, Houter, Hinner] using Harg0
            rcases (HfSome stid).mpr ⟨arg0, HargOld⟩ with ⟨stid2, hstid2⟩
            refine ⟨stid2, ?_⟩
            simpa [Hstid_helper] using hstid2
    · intro stid stid2 reqid arg0 Hfstid Hstid
      by_cases Hstid_helper : stid = stid_helper
      · subst stid
        have Hstid2 : stid2 = stid_helpee := by
          simp at Hfstid
          exact Hfstid.symm
        subst stid2
        have Harg_eq : reqid = rid ∧ arg0 = (arg, N) := by
          rw [List.getElem?_map] at Hstid
          dsimp [tl_ip] at Hstid
          have Hlen :
              stid_helper < (tl.set stid_helpee (helpee1, helpeeInProgressTag)).length := by
            simpa [List.length_set] using Hlen_helper
          simp [List.getElem?_set_self Hlen, helperTag] at Hstid
          rcases Hstid with ⟨hrid, harg⟩
          exact ⟨hrid.symm, harg.symm⟩
        rcases Harg_eq with ⟨Hreqid, Harg0eq⟩
        subst reqid
        subst arg0
        rw [List.getElem?_map]
        dsimp [tl_ip]
        rw [List.getElem?_set_ne Hhelper_ne_helpee]
        rw [List.getElem?_set_self Hlen_helpee]
        simp [helpeeInProgressTag]
      · have HfstidOld : f stid = some stid2 := by
          simpa [Hstid_helper] using Hfstid
        by_cases Hstid_helpee : stid = stid_helpee
        · subst stid
          rw [List.getElem?_map] at Hstid
          dsimp [tl_ip] at Hstid
          rw [List.getElem?_set_ne Hhelper_ne_helpee] at Hstid
          rw [List.getElem?_set_self Hlen_helpee] at Hstid
          simp [helpeeInProgressTag] at Hstid
        · have HstidOld :
              (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
                some (some (Sum.inr (reqid, arg0))) := by
            rw [List.getElem?_map] at Hstid ⊢
            have Houter : stid_helper ≠ stid := fun h => Hstid_helper h.symm
            have Hinner : stid_helpee ≠ stid := fun h => Hstid_helpee h.symm
            dsimp [tl_ip] at Hstid
            simpa [List.getElem?_set, Houter, Hinner] using Hstid
          have HtargetOld := HfMatch stid stid2 reqid arg0 HfstidOld HstidOld
          by_cases Htarget_helper : stid2 = stid_helper
          · subst stid2
            rw [HhelperMap] at HtargetOld
            simp at HtargetOld
          · by_cases Htarget_helpee : stid2 = stid_helpee
            · subst stid2
              rw [HhelpeeMap] at HtargetOld
              simp at HtargetOld
            · rw [List.getElem?_map] at HtargetOld ⊢
              have Houter : stid_helper ≠ stid2 := fun h => Htarget_helper h.symm
              have Hinner : stid_helpee ≠ stid2 := fun h => Htarget_helpee h.symm
              dsimp [tl_ip]
              simpa [List.getElem?_set, Houter, Hinner] using HtargetOld
    · simp
  have Hdone :=
    reqmap_rel_inprogress_done tl_ip
      (PartialMap.insert reqmap rid help_state.InProgress)
      stid_helper stid_helpee rid (arg, N) ret helper1 helpee1
      Hhelper_ip Hhelpee_ip Hrel_ip Hwit
  convert Hdone using 1
  · dsimp [tl_ip, helperTag, helpeeInProgressTag, helpeeDoneTag]
    rw [list_set_left_overwritten_of_ne
      (l := tl.set stid_helpee
        (helpee1, some (Sum.inl (rid, help_state.InProgress, some (arg, N)))))
      (i := stid_helper) (j := stid_helpee)
      ((helper1, some (Sum.inr (rid, (arg, N)))))
      ((helpee1, some (Sum.inl (rid, help_state.Done ret, none))))
      ((helper1, none)) Hhelper_ne_helpee]
    rw [List.set_set]

@[rocq_alias HelpingOnOff.reqmap_rel_done]
theorem reqmap_rel_done (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (stid rid : Nat)
    (es0 es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (reqmap : GMap Nat help_state.{g}) (ret : SAny.t.{g}) :
    tl[stid]? = some (es0, some (Sum.inl (rid, help_state.Done ret, none))) →
    reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, none)) reqmap := by
  intro Hin Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  constructor
  · exact requests_id stid es1 tl Hnodup
  · rcases Hfrel with ⟨f, Hinj, HfSome, HfMatch⟩
    constructor
    · refine ⟨f, Hinj, ?_, ?_⟩
      · intro stid0
        constructor
        · intro hsome
          by_cases Heq : stid0 = stid
          · subst stid0
            rcases (HfSome stid).mp hsome with ⟨arg, Harg⟩
            rw [List.getElem?_map, Hin] at Harg
            simp at Harg
          · rcases (HfSome stid0).mp hsome with ⟨arg, Harg⟩
            refine ⟨arg, ?_⟩
            rw [List.getElem?_map] at Harg ⊢
            have Hne : stid ≠ stid0 := fun h => Heq h.symm
            simp [List.getElem?_set, Hne, Harg]
        · intro harg
          rcases harg with ⟨arg, Harg⟩
          by_cases Heq : stid0 = stid
          · subst stid0
            rw [List.getElem?_map] at Harg
            simp [List.getElem?_set, Hin] at Harg
          · apply (HfSome stid0).mpr
            refine ⟨arg, ?_⟩
            rw [List.getElem?_map] at Harg ⊢
            have Hne : stid ≠ stid0 := fun h => Heq h.symm
            simpa [List.getElem?_set, Hne] using Harg
      · intro stid0 stid2 reqid arg Hfstid Hstid
        by_cases H0 : stid0 = stid
        · subst stid0
          rw [List.getElem?_map] at Hstid
          simp [List.getElem?_set, Hin] at Hstid
        · have HstidOld :
              (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid0]? =
                some (some (Sum.inr (reqid, arg))) := by
            rw [List.getElem?_map] at Hstid ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simpa [List.getElem?_set, Hne] using Hstid
          have HtargetOld := HfMatch stid0 stid2 reqid arg Hfstid HstidOld
          by_cases H2 : stid2 = stid
          · subst stid2
            rw [List.getElem?_map, Hin] at HtargetOld
            simp at HtargetOld
          · rw [List.getElem?_map] at HtargetOld ⊢
            have Hne : stid ≠ stid2 := fun h => H2 h.symm
            simp [List.getElem?_set, Hne, HtargetOld]
    · constructor
      · intro stid0 rid1 st no Hstid
        by_cases H0 : stid0 = stid
        · subst stid0
          rw [List.getElem?_map] at Hstid
          simp [List.getElem?_set, Hin] at Hstid
        · have HstidOld :
              (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid0]? =
                some (some (Sum.inl (rid1, st, no))) := by
            rw [List.getElem?_map] at Hstid ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simpa [List.getElem?_set, Hne] using Hstid
          exact Hlookup stid0 rid1 st no HstidOld
      · intro rid1 N arg Hreq
        rcases Hpend rid1 N arg Hreq with ⟨stid0, Hstid0⟩
        by_cases H0 : stid0 = stid
        · subst stid0
          rw [List.getElem?_map, Hin] at Hstid0
          simp at Hstid0
        · refine ⟨stid0, ?_⟩
          rw [List.getElem?_map] at Hstid0 ⊢
          have Hne : stid ≠ stid0 := fun h => H0 h.symm
          simp [List.getElem?_set, Hne, Hstid0]

@[rocq_alias HelpingOnOff.reqmap_rel_done_2]
theorem reqmap_rel_done_2 (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (stid rid : Nat)
    (st : help_state.{g})
    (es0 es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (reqmap : GMap Nat help_state.{g}) (ret : SAny.t.{g}) :
    tl[stid]? = some (es0, some (Sum.inl (rid, st, none))) →
    reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, none))
      (PartialMap.insert reqmap rid (help_state.Done ret)) := by
  intro Hin Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  have HinMap :
      (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
        some (some (Sum.inl (rid, st, none))) := by
    simp [Hin]
  have Hrid_not_new : rid ∉ requests (tl.set stid (es1, none)) :=
    requests_set_none_not_mem_of_nodup stid es1 tl rid st none HinMap Hnodup
  constructor
  · exact requests_id stid es1 tl Hnodup
  · rcases Hfrel with ⟨f, Hinj, HfSome, HfMatch⟩
    constructor
    · refine ⟨f, Hinj, ?_, ?_⟩
      · intro stid0
        constructor
        · intro hsome
          by_cases Heq : stid0 = stid
          · subst stid0
            rcases (HfSome stid).mp hsome with ⟨arg0, Harg0⟩
            rw [List.getElem?_map, Hin] at Harg0
            simp at Harg0
          · rcases (HfSome stid0).mp hsome with ⟨arg0, Harg0⟩
            refine ⟨arg0, ?_⟩
            rw [List.getElem?_map] at Harg0 ⊢
            have Hne : stid ≠ stid0 := fun h => Heq h.symm
            simp [List.getElem?_set, Hne, Harg0]
        · intro harg
          rcases harg with ⟨arg0, Harg0⟩
          by_cases Heq : stid0 = stid
          · subst stid0
            rw [List.getElem?_map] at Harg0
            simp [List.getElem?_set, Hin] at Harg0
          · apply (HfSome stid0).mpr
            refine ⟨arg0, ?_⟩
            rw [List.getElem?_map] at Harg0 ⊢
            have Hne : stid ≠ stid0 := fun h => Heq h.symm
            simpa [List.getElem?_set, Hne] using Harg0
      · intro stid0 stid2 reqid arg0 Hfstid Hstid
        by_cases H0 : stid0 = stid
        · subst stid0
          rw [List.getElem?_map] at Hstid
          simp [List.getElem?_set, Hin] at Hstid
        · have HstidOld :
              (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid0]? =
                some (some (Sum.inr (reqid, arg0))) := by
            rw [List.getElem?_map] at Hstid ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simpa [List.getElem?_set, Hne] using Hstid
          have HtargetOld := HfMatch stid0 stid2 reqid arg0 Hfstid HstidOld
          by_cases H2 : stid2 = stid
          · subst stid2
            rw [List.getElem?_map, Hin] at HtargetOld
            simp at HtargetOld
          · rw [List.getElem?_map] at HtargetOld ⊢
            have Hne : stid ≠ stid2 := fun h => H2 h.symm
            simp [List.getElem?_set, Hne, HtargetOld]
    · constructor
      · intro stid0 rid1 st1 no1 Hstid
        by_cases H0 : stid0 = stid
        · subst stid0
          rw [List.getElem?_map] at Hstid
          simp [List.getElem?_set, Hin] at Hstid
        · have HstidOld :
              (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid0]? =
                some (some (Sum.inl (rid1, st1, no1))) := by
            rw [List.getElem?_map] at Hstid ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simpa [List.getElem?_set, Hne] using Hstid
          by_cases Hrid : rid = rid1
          · subst rid1
            have hmem : rid ∈ requests (tl.set stid (es1, none)) :=
              requests_mem_of_map_inl (tl.set stid (es1, none)) stid0 rid st1 no1 Hstid
            exact False.elim (Hrid_not_new hmem)
          · rw [Iris.Std.lookup_insert_ne Hrid]
            exact Hlookup stid0 rid1 st1 no1 HstidOld
      · intro rid1 N arg Hreq
        by_cases Hrid : rid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at Hreq
          cases Hreq
        · rw [Iris.Std.lookup_insert_ne Hrid] at Hreq
          rcases Hpend rid1 N arg Hreq with ⟨stid0, Hstid0⟩
          by_cases H0 : stid0 = stid
          · subst stid0
            rw [List.getElem?_map, Hin] at Hstid0
            simp at Hstid0
            exact False.elim (Hrid Hstid0.1)
          · refine ⟨stid0, ?_⟩
            rw [List.getElem?_map] at Hstid0 ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simp [List.getElem?_set, Hne, Hstid0]

@[rocq_alias HelpingOnOff.reqmap_rel_pend]
theorem reqmap_rel_pend (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap : GMap Nat help_state.{g}) (stid : Nat)
    (es0 es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (rid : Nat) (st : help_state.{g}) (N : Option Namespace) (arg : SAny.t.{g})
    (no : Option (SAny.t.{g} × Option Namespace)) :
    tl[stid]? = some (es0, some (Sum.inl (rid, help_state.Pend N arg, no))) →
    reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, some (Sum.inl (rid, st, none))))
      (PartialMap.insert reqmap rid st) := by
  intro Hin Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  have HinMap :
      (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid]? =
        some (some (Sum.inl (rid, help_state.Pend N arg, no))) := by
    simp [Hin]
  have Hrid_not_removed : rid ∉ requests (tl.set stid (es1, none)) :=
    requests_set_none_not_mem_of_nodup stid es1 tl rid (help_state.Pend N arg) no
      HinMap Hnodup
  have Hnodup_new :
      List.Nodup (requests (tl.set stid (es1, some (Sum.inl (rid, st, none))))) := by
    exact requests_set_inl_nodup stid es1 tl rid st (help_state.Pend N arg) no
      HinMap Hnodup Hrid_not_removed
  constructor
  · exact Hnodup_new
  · rcases Hfrel with ⟨f, Hinj, HfSome, HfMatch⟩
    constructor
    · refine ⟨f, Hinj, ?_, ?_⟩
      · intro stid0
        constructor
        · intro hsome
          by_cases Heq : stid0 = stid
          · subst stid0
            rcases (HfSome stid).mp hsome with ⟨arg0, Harg0⟩
            rw [List.getElem?_map, Hin] at Harg0
            simp at Harg0
          · rcases (HfSome stid0).mp hsome with ⟨arg0, Harg0⟩
            refine ⟨arg0, ?_⟩
            rw [List.getElem?_map] at Harg0 ⊢
            have Hne : stid ≠ stid0 := fun h => Heq h.symm
            simp [List.getElem?_set, Hne, Harg0]
        · intro harg
          rcases harg with ⟨arg0, Harg0⟩
          by_cases Heq : stid0 = stid
          · subst stid0
            rw [List.getElem?_map] at Harg0
            simp [List.getElem?_set, Hin] at Harg0
          · apply (HfSome stid0).mpr
            refine ⟨arg0, ?_⟩
            rw [List.getElem?_map] at Harg0 ⊢
            have Hne : stid ≠ stid0 := fun h => Heq h.symm
            simpa [List.getElem?_set, Hne] using Harg0
      · intro stid0 stid2 reqid arg0 Hfstid Hstid
        by_cases H0 : stid0 = stid
        · subst stid0
          rw [List.getElem?_map] at Hstid
          simp [List.getElem?_set, Hin] at Hstid
        · have HstidOld :
              (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid0]? =
                some (some (Sum.inr (reqid, arg0))) := by
            rw [List.getElem?_map] at Hstid ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simpa [List.getElem?_set, Hne] using Hstid
          have HtargetOld := HfMatch stid0 stid2 reqid arg0 Hfstid HstidOld
          by_cases H2 : stid2 = stid
          · subst stid2
            rw [List.getElem?_map, Hin] at HtargetOld
            simp at HtargetOld
          · rw [List.getElem?_map] at HtargetOld ⊢
            have Hne : stid ≠ stid2 := fun h => H2 h.symm
            simp [List.getElem?_set, Hne, HtargetOld]
    · constructor
      · intro stid0 rid1 st1 no1 Hstid
        by_cases H0 : stid0 = stid
        · subst stid0
          have Hlen : stid < tl.length := Iris.Std.List.lookup_lt_Some Hin
          rw [List.getElem?_map, List.getElem?_set_self Hlen] at Hstid
          simp at Hstid
          rcases Hstid with ⟨rfl, rfl, rfl⟩
          rw [Iris.Std.lookup_insert]
        · have HstidOld :
              (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid0]? =
                some (some (Sum.inl (rid1, st1, no1))) := by
            rw [List.getElem?_map] at Hstid ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simpa [List.getElem?_set, Hne] using Hstid
          by_cases Hrid : rid = rid1
          · subst rid1
            have hmem : rid ∈ requests (tl.set stid (es1, none)) :=
              requests_mem_of_map_inl (tl.set stid (es1, none)) stid0 rid st1 no1 (by
                rw [List.getElem?_map]
                rw [List.getElem?_map] at HstidOld
                have Hne : stid ≠ stid0 := fun h => H0 h.symm
                simp [List.getElem?_set, Hne, HstidOld])
            exact False.elim (Hrid_not_removed hmem)
          · rw [Iris.Std.lookup_insert_ne Hrid]
            exact Hlookup stid0 rid1 st1 no1 HstidOld
      · intro rid1 N1 arg1 Hreq
        by_cases Hrid : rid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at Hreq
          cases Hreq
          exact ⟨stid, by
            have Hlen : stid < tl.length := Iris.Std.List.lookup_lt_Some Hin
            rw [List.getElem?_map, List.getElem?_set_self Hlen]
            simp⟩
        · rw [Iris.Std.lookup_insert_ne Hrid] at Hreq
          rcases Hpend rid1 N1 arg1 Hreq with ⟨stid0, Hstid0⟩
          by_cases H0 : stid0 = stid
          · subst stid0
            rw [List.getElem?_map, Hin] at Hstid0
            simp at Hstid0
            exact False.elim (Hrid Hstid0.1)
          · refine ⟨stid0, ?_⟩
            rw [List.getElem?_map] at Hstid0 ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simp [List.getElem?_set, Hne, Hstid0]

@[rocq_alias HelpingOnOff.reqmap_rel_insert_false]
theorem reqmap_rel_insert_false (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap : GMap Nat help_state.{g}) (rid : Nat) (ret : SAny.t.{g}) :
    rid ∉ FinMapDom.dom reqmap →
    reqmap_rel tl reqmap →
    reqmap_rel tl (PartialMap.insert reqmap rid (help_state.Done ret)) := by
  intro Hrid Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  constructor
  · exact Hnodup
  · constructor
    · exact Hfrel
    · constructor
      · intro stid rid1 st no Hstid
        have Hold := Hlookup stid rid1 st no Hstid
        by_cases HridEq : rid = rid1
        · subst rid1
          exact False.elim (Hrid (Iris.Std.elem_of_dom_2 Hold))
        · rw [Iris.Std.lookup_insert_ne HridEq]
          exact Hold
      · intro rid1 N arg HlookupNew
        by_cases HridEq : rid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at HlookupNew
          cases HlookupNew
        · rw [Iris.Std.lookup_insert_ne HridEq] at HlookupNew
          exact Hpend rid1 N arg HlookupNew

@[rocq_alias HelpingOnOff.reqmap_rel_insert_false_2]
theorem reqmap_rel_insert_false_2 (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap : GMap Nat help_state.{g}) (rid : Nat) :
    rid ∉ FinMapDom.dom reqmap →
    reqmap_rel tl reqmap →
    reqmap_rel tl (PartialMap.insert reqmap rid help_state.InProgress) := by
  intro Hrid Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  constructor
  · exact Hnodup
  · constructor
    · exact Hfrel
    · constructor
      · intro stid rid1 st no Hstid
        have Hold := Hlookup stid rid1 st no Hstid
        by_cases HridEq : rid = rid1
        · subst rid1
          exact False.elim (Hrid (Iris.Std.elem_of_dom_2 Hold))
        · rw [Iris.Std.lookup_insert_ne HridEq]
          exact Hold
      · intro rid1 N arg HlookupNew
        by_cases HridEq : rid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at HlookupNew
          cases HlookupNew
        · rw [Iris.Std.lookup_insert_ne HridEq] at HlookupNew
          exact Hpend rid1 N arg HlookupNew

@[rocq_alias HelpingOnOff.reqmap_rel_insert_true]
theorem reqmap_rel_insert_true (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap : GMap Nat help_state.{g}) (stid : Nat)
    (es0 es1 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (rid : Nat) (st : help_state.{g}) :
    rid ∉ FinMapDom.dom reqmap →
    tl[stid]? = some (es0, none) →
    reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, some (Sum.inl (rid, st, none))))
      (PartialMap.insert reqmap rid st) := by
  intro HfreshDom Hin Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  have HfreshReq : rid ∉ requests tl := by
    intro Hmem
    rcases requests_in rid tl Hmem with ⟨stid0, st0, no0, Hstid0⟩
    have Hget := Hlookup stid0 rid st0 no0 Hstid0
    exact HfreshDom (Iris.Std.elem_of_dom_2 Hget)
  constructor
  · exact requests_set_inl_fresh_nodup stid es0 es1 tl rid st Hin HfreshReq Hnodup
  · rcases Hfrel with ⟨f, Hinj, HfSome, HfMatch⟩
    constructor
    · refine ⟨f, Hinj, ?_, ?_⟩
      · intro stid0
        constructor
        · intro hsome
          by_cases Heq : stid0 = stid
          · subst stid0
            rcases (HfSome stid).mp hsome with ⟨arg0, Harg0⟩
            rw [List.getElem?_map, Hin] at Harg0
            simp at Harg0
          · rcases (HfSome stid0).mp hsome with ⟨arg0, Harg0⟩
            refine ⟨arg0, ?_⟩
            rw [List.getElem?_map] at Harg0 ⊢
            have Hne : stid ≠ stid0 := fun h => Heq h.symm
            simp [List.getElem?_set, Hne, Harg0]
        · intro harg
          rcases harg with ⟨arg0, Harg0⟩
          by_cases Heq : stid0 = stid
          · subst stid0
            rw [List.getElem?_map] at Harg0
            simp [List.getElem?_set, Hin] at Harg0
          · apply (HfSome stid0).mpr
            refine ⟨arg0, ?_⟩
            rw [List.getElem?_map] at Harg0 ⊢
            have Hne : stid ≠ stid0 := fun h => Heq h.symm
            simpa [List.getElem?_set, Hne] using Harg0
      · intro stid0 stid2 reqid arg0 Hfstid Hstid
        by_cases H0 : stid0 = stid
        · subst stid0
          rw [List.getElem?_map] at Hstid
          simp [List.getElem?_set, Hin] at Hstid
        · have HstidOld :
              (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid0]? =
                some (some (Sum.inr (reqid, arg0))) := by
            rw [List.getElem?_map] at Hstid ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simpa [List.getElem?_set, Hne] using Hstid
          have HtargetOld := HfMatch stid0 stid2 reqid arg0 Hfstid HstidOld
          by_cases H2 : stid2 = stid
          · subst stid2
            rw [List.getElem?_map, Hin] at HtargetOld
            simp at HtargetOld
          · rw [List.getElem?_map] at HtargetOld ⊢
            have Hne : stid ≠ stid2 := fun h => H2 h.symm
            simp [List.getElem?_set, Hne, HtargetOld]
    · constructor
      · intro stid0 rid1 st1 no1 Hstid
        by_cases H0 : stid0 = stid
        · subst stid0
          have Hlen : stid < tl.length := Iris.Std.List.lookup_lt_Some Hin
          rw [List.getElem?_map, List.getElem?_set_self Hlen] at Hstid
          simp at Hstid
          rcases Hstid with ⟨rfl, rfl, rfl⟩
          rw [Iris.Std.lookup_insert]
        · have HstidOld :
              (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2))[stid0]? =
                some (some (Sum.inl (rid1, st1, no1))) := by
            rw [List.getElem?_map] at Hstid ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simpa [List.getElem?_set, Hne] using Hstid
          by_cases Hrid : rid = rid1
          · subst rid1
            have hmem : rid ∈ requests tl :=
              requests_mem_of_map_inl tl stid0 rid st1 no1 HstidOld
            exact False.elim (HfreshReq hmem)
          · rw [Iris.Std.lookup_insert_ne Hrid]
            exact Hlookup stid0 rid1 st1 no1 HstidOld
      · intro rid1 N arg Hreq
        by_cases Hrid : rid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at Hreq
          cases Hreq
          exact ⟨stid, by
            have Hlen : stid < tl.length := Iris.Std.List.lookup_lt_Some Hin
            rw [List.getElem?_map, List.getElem?_set_self Hlen]
            simp⟩
        · rw [Iris.Std.lookup_insert_ne Hrid] at Hreq
          rcases Hpend rid1 N arg Hreq with ⟨stid0, Hstid0⟩
          by_cases H0 : stid0 = stid
          · subst stid0
            rw [List.getElem?_map, Hin] at Hstid0
            simp at Hstid0
          · refine ⟨stid0, ?_⟩
            rw [List.getElem?_map] at Hstid0 ⊢
            have Hne : stid ≠ stid0 := fun h => H0 h.symm
            simp [List.getElem?_set, Hne, Hstid0]

@[rocq_alias HelpingOnOff.reqmap_rel_append]
theorem reqmap_rel_append (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap : GMap Nat help_state.{g})
    (es :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
        Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}) :
    reqmap_rel tl reqmap →
    reqmap_rel (tl ++ [(es, none)]) reqmap := by
  intro Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  have Hmap :
      ((tl ++ [(es, none)]).map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2)) =
        (tl.map (fun item : (HelpThreadPair.{g} («Σ» := «Σ»)) => item.2)) ++ [none] := by
    simp
  constructor
  · simpa [requests_app, requests] using Hnodup
  · rcases Hfrel with ⟨f, Hinj, HfSome, HfMatch⟩
    constructor
    · refine ⟨f, Hinj, ?_, ?_⟩
      · intro stid
        constructor
        · intro hsome
          rcases (HfSome stid).mp hsome with ⟨arg, Harg⟩
          exact ⟨arg, by
            rw [Hmap]
            exact Iris.Std.List.lookup_app_l_Some Harg⟩
        · intro harg
          rcases harg with ⟨arg, Harg⟩
          rw [Hmap] at Harg
          rcases (Iris.Std.List.lookup_app_Some.mp Harg) with HargOld | HargNew
          · exact (HfSome stid).mpr ⟨arg, HargOld⟩
          · rcases HargNew with ⟨_, HargNew⟩
            have Hnone := (Iris.Std.List.list_lookup_singleton_Some.mp HargNew).2
            cases Hnone
      · intro stid stid2 reqid arg Hfstid Hstid
        rw [Hmap] at Hstid
        rcases (Iris.Std.List.lookup_app_Some.mp Hstid) with HstidOld | HstidNew
        · rw [Hmap]
          exact Iris.Std.List.lookup_app_l_Some
            (HfMatch stid stid2 reqid arg Hfstid HstidOld)
        · rcases HstidNew with ⟨_, HstidNew⟩
          have Hnone := (Iris.Std.List.list_lookup_singleton_Some.mp HstidNew).2
          cases Hnone
    · constructor
      · intro stid rid st no Hstid
        rw [Hmap] at Hstid
        rcases (Iris.Std.List.lookup_app_Some.mp Hstid) with HstidOld | HstidNew
        · exact Hlookup stid rid st no HstidOld
        · rcases HstidNew with ⟨_, HstidNew⟩
          have Hnone := (Iris.Std.List.list_lookup_singleton_Some.mp HstidNew).2
          cases Hnone
      · intro rid N arg Hreq
        rcases Hpend rid N arg Hreq with ⟨stid, Hstid⟩
        exact ⟨stid, by
          rw [Hmap]
          exact Iris.Std.List.lookup_app_l_Some Hstid⟩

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

@[rocq_alias HelpingOnOff.help_rel]
inductive help_rel :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} →
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} →
      HelpThreadTag.{g} → Prop
  | help_rel_ret (ret : Any.t.{g+1}) :
      help_rel (Ret ret) (Ret ret) none
  | help_rel_eq (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
      (itr : itree (crisE.{g+1} «Σ») Any.t.{g+1}) (msk' : emask.{g+1} «Σ») :
      itr_s = ⇓cris (x <- SB.sandbox msk' itr ;; ktr_s x) →
      itr_t = ⇓cris (x <- SB.sandbox msk' itr ;; ktr_t x) →
      msk_ctx mn msk' →
      (∀ ret, itr ≠ Ret ret) →
      (∀ ret : Any.t.{g+1}, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none
  | help_rel_job_loop (arg : SAny.t.{g}) (N : Option Namespace) (rid : Nat)
      (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg ktr_s →
      itr_t = helpee_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg rid ktr_t →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t (some (Sum.inl (rid, help_state.InProgress, none)))
  | help_rel_helpee_inprogress (arg jobarg : SAny.t.{g}) (N : Option Namespace)
      (rid : Nat)
      (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg ktr_s →
      itr_t = helpee_pend_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N rid jobarg ktr_t →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t (some (Sum.inl (rid, help_state.InProgress, some (arg, N))))
  | help_rel_helper_inprogress (arg : SAny.t.{g}) (N_helper N_helpee : Option Namespace)
      (rid : Nat) (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = ⇓cris (Tau (x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N_helper ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
              (β := β) N_helper ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) (ULift.up ())))) ;;
        ktr_s x)) →
      itr_t = helper_inprogress_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs
        N_helper N_helpee arg rid ktr_t →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t (some (Sum.inr (rid, (arg, N_helpee))))
  | help_rel_helpee_done (N : Option Namespace) (rid : Nat) (arg : SAny.t.{g})
      (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
      (ret : SAny.t.{g}) :
      itr_t = helpee_pend_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N rid arg ktr_t →
      itr_s = ⇓cris (Tau (x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
              (β := β) N ;;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SAny.t.{g}) ret))) ;;
        ktr_s x)) →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t (some (Sum.inl (rid, help_state.Done ret, none)))
  | help_rel_helpee_pend (N : Option Namespace) (reqid : Nat) (arg : SAny.t.{g})
      (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (k_s k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = helpee_inprogress_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn jobs N arg k_s →
      itr_t = helpee_pend_t (Γ := Γ) (α := α) (β := β) (τ := τ)
        mn jobs N reqid arg k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) none) →
      help_rel itr_s itr_t (some (Sum.inl (reqid, help_state.Pend N arg, none)))
  | help_rel_call (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_t ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
      (ctx : Mod.t.{g+1} «Σ») (rs_s rs_t : GRAUR «Σ»)
      (fn : String) (arg : Any.t.{g+1}) :
      (fname.funid fn ∈ FinMapDom.dom (Mod.fnsems (HelpingOn.t (Γ := Γ) (α := α)
        (β := β) mn jobs)) ∨
        fname.funid fn ∈ FinMapDom.dom (Mod.fnsems (SchI.t (Γ := Γ)
          («Σ» := «Σ») (α := α) (β := β)))) →
      Mod.wf ((HelpingOn.t (Γ := Γ) (α := α) (β := β) mn jobs ★
          CFilter.filter msk (SchI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))) ★ ctx) →
      itr_s = (bd <- unwrapU (E := (lmodE.{g+1} (GRAUR «Σ»)))
          ((prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s) fn) ;;
        x <- bd arg ;; ⇓cris (ktr_s x)) →
      itr_t = (bd <- unwrapU (E := (lmodE.{g+1} (GRAUR «Σ»)))
          ((prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t) fn) ;;
        x <- bd arg ;; ⇓cris (ktr_t x)) →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none
  | help_rel_inner_spawn (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (arg : Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_t = inner_spawn_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg ktr_t →
      itr_s = inner_spawn_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg ktr_s →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none
  | help_rel_join (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (arg : Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1})
      (tid : Nat) :
      itr_t = join_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg tid ktr_t →
      itr_s = join_pend (Γ := Γ) (α := α) (β := β) (τ := τ)
        (msk := msk) arg tid ktr_s →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none
  | help_rel_terminate (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
      (ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
      itr_s = ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (x_ <- Sch.terminate (E := crisE.{g+1} «Σ») ;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) (ULift.up x_)))) ;;
        ktr_s x) →
      itr_t = ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk
        (msk_real (msk_scp SchI.scopes msk_true)))
        (SModTr.trans (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
          (x_ <- Sch.terminate (E := crisE.{g+1} «Σ») ;;
            Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
              (Any.upcast (T := SchUnit.{g}) (ULift.up x_)))) ;;
        ktr_t x) →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
      help_rel itr_s itr_t none

theorem help_rel_tau_of
    {ktr_s ktr_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}} :
    (∀ ret, help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) jobs (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) none) →
    ∀ ret, help_rel (Γ := Γ) (α := α) (β := β) (τ := τ)
      (mn := mn) (msk := msk) jobs
      (⇓cris (Tau (ktr_s ret))) (⇓cris (Tau (ktr_t ret))) none := by
  intro Hkont ret
  refine help_rel.help_rel_eq
    (Γ := Γ) (α := α) (β := β) (τ := τ)
    (mn := mn) (msk := msk) (jobs := jobs)
    (itr_s := ⇓cris (Tau (ktr_s ret)))
    (itr_t := ⇓cris (Tau (ktr_t ret)))
    (ktr_s := fun _ => ktr_s ret)
    (ktr_t := fun _ => ktr_t ret)
    (itr := Tau (Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1}) ret))
    (msk' := msk_scp [] msk_true) ?_ ?_ ?_ ?_ ?_
  · simp [SBRed.tau, SBRed.ret, itreeS.bind_tau, itreeS.bind_ret_l]
  · simp [SBRed.tau, SBRed.ret, itreeS.bind_tau, itreeS.bind_ret_l]
  · constructor
    · intro k hk
      exact False.elim (by
        exact bool_decide_eq_true_1 False
          (by simpa [msk_scp, subevent_pg_cris_eq] using hk))
    · intro k v hk
      exact False.elim (by
        exact bool_decide_eq_true_1 False
          (by simpa [msk_scp, subevent_pg_cris_eq] using hk))
  · intro ret0 hret0
    have ho := congrArg observe hret0
    unfold Tau Ret at ho
    simp at ho
  · intro _
    exact Hkont ret

theorem help_lookup_set_two
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (ths : thpool.{g})
    (i1 i2 : Nat)
    (src1 tgt1 src2 tgt2 :
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tag1 tag2 : HelpThreadTag.{g}) :
    i1 < tl.length →
    i2 < tl.length →
    i1 ≠ i2 →
    (∀ (i : Nat) (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
        (tag : HelpThreadTag.{g}),
      tl[i]? = some ((itr_s, itr_t), tag) →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
          jobs itr_s itr_t tag ∧ helpTagActive ths i tag) →
    help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
      jobs src1 tgt1 tag1 →
    helpTagActive ths i1 tag1 →
    help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
      jobs src2 tgt2 tag2 →
    helpTagActive ths i2 tag2 →
    ∀ (i : Nat) (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
        (tag : HelpThreadTag.{g}),
      ((tl.set i1 ((src1, tgt1), tag1)).set i2
        ((src2, tgt2), tag2))[i]? = some ((itr_s, itr_t), tag) →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
          jobs itr_s itr_t tag ∧ helpTagActive ths i tag := by
  intro Hi1 Hi2 Hne Hlookup Hrel1 Hactive1 Hrel2 Hactive2 i itr_s itr_t tag Hget
  by_cases hi2 : i = i2
  · subst i
    have Hi2' : i2 < (tl.set i1 ((src1, tgt1), tag1)).length := by
      simpa [List.length_set] using Hi2
    rw [List.getElem?_set_self Hi2'] at Hget
    cases Hget
    exact ⟨Hrel2, Hactive2⟩
  · by_cases hi1 : i = i1
    · subst i
      rw [List.getElem?_set_ne (by intro h; exact Hne h.symm)] at Hget
      rw [List.getElem?_set_self Hi1] at Hget
      cases Hget
      exact ⟨Hrel1, Hactive1⟩
    · rw [List.getElem?_set_ne (by intro h; exact hi2 h.symm)] at Hget
      rw [List.getElem?_set_ne (by intro h; exact hi1 h.symm)] at Hget
      exact Hlookup i itr_s itr_t tag Hget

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
            (List.map Prod.fst ths)[mtid_next]? = some tid_next := by
          rw [List.getElem?_map, Hnext]
          rfl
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

def helpingOnOffRel
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ») :
    GSimRel.{g+1,g+2,g+2} :=
  fun R_src R_tgt RR' ps pt itr_src itr_tgt =>
    ∃ hRsrc : R_src = threadRet.{g+1} «Σ»,
    ∃ hRtgt : R_tgt = threadRet.{g+1} «Σ»,
    HEq RR' RR ∧
    ∃ (res_t res_s : GRAUR «Σ») (p_s p_t : smj)
      (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (mtid stid : Nat)
      (ths : thpool.{g}) (st_ctx : GMap key (Option Any.t.{g+1}))
      (reqmap : GMap Nat help_state.{g}),
      ps = p_s ∧ pt = p_t ∧
      HEq itr_src
        (@interpThread.{g+1} «Σ»
          (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_s) stid
          (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.1 : lmodThread.{g+1} «Σ»)))
          (yieldSrcState ths mtid st_ctx, res_s)) ∧
      HEq itr_tgt
        (@interpThread.{g+1} «Σ»
          (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ)
            mn msk jobs ctx rs_t) stid
          (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
            (x.1.2 : lmodThread.{g+1} «Σ»)))
          (yieldTgtState ths mtid st_ctx, res_t)) ∧
      reqmap_rel tl reqmap ∧
      (∀ (i : Nat) (itr_s itr_t : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
          (no : HelpThreadTag.{g}), tl[i]? = some ((itr_s, itr_t), no) →
        help_rel (Γ := Γ) (α := α) (β := β) (τ := τ) (mn := mn) (msk := msk)
          jobs itr_s itr_t no ∧
        match no with
        | some (Sum.inl (_, help_state.Pend _ _, _))
        | some (Sum.inl (_, help_state.InProgress, _)) =>
            ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}),
              ths[mtid_i]? = some (i, ro_i)
        | _ => True) ∧
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
        (yieldSrcState ths mtid st_ctx) ∧
      FinMap.map_Forall (fun _ (v : Option Any.t.{g+1}) => v.isSome = true)
        (yieldTgtState ths mtid st_ctx) ∧
      HelpingResources.res_rel (hhelp := hhelp) reqmap res_t res_s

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
