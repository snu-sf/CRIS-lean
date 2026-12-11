/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.Coqlib
public import itreeS.ITree
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ITree helper library (CRIS port)

Partial Lean port of `theories/lib/ITreelib.v`.

This file currently provides the productive one-step tree wrapper and iterator
needed by `theories/modules/LModTr.v`: `itreeV`, `itreeV_itree`,
`itreeV_map`, `_iterV`, and `iterV`.
-/

namespace CRIS

open itreeS
open scoped itreeS.ITreeNotations

@[rocq_alias bind_ret_l_forall]
theorem bind_ret_l_forall {E : iEvent.{e, ev}} {X : Type x} {R : Type r}
    (P : X → itree E R → Prop) (k : X → itree E R) :
    (∀ v : X, P v (_v <- Ret v ;; k _v)) → ∀ v : X, P v (k v) := by
  intro H v
  simpa only [itreeS.bind_ret_l] using H v

@[rocq_alias bind_ret_r_rev]
theorem bind_ret_r_rev (E : iEvent.{e, ev}) (R : Type r) (s : itree E R) :
    s = (x <- s ;; Ret x) := by
  exact (itreeS.bind_ret_r s).symm

@[rocq_alias map_vis]
theorem map_vis {E : iEvent.{e, ev}} {X : Type e} {R1 : Type r₁} {R2 : Type r₂}
    (e : E X) (k : X → itree E R1) (f : R1 → R2) :
    ITree.map f (Vis e k) = Vis e (fun x => ITree.map f (k x)) := by
  unfold ITree.map
  rw [itreeS.bind_vis]

@[rocq_alias map_trigger]
theorem map_trigger {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} [E -< F]
    {X : Type e} {S : Type s} (f : X → S) (e : E X) :
    ITree.map f (itreeS.trigger (E := E) (F := F) X e) =
      (x <- itreeS.trigger (E := E) (F := F) X e ;; Ret (f x)) := by
  rfl

@[rocq_alias interp_trigger]
theorem interp_trigger (E : iEvent.{e, ev₁}) (F : iEvent.{e, ev₂})
    (X : Type e) (e : E X) (f : E ~> itree F) :
    interp f X (ITree.trigger X e) = (x <- f X e ;; Tau (Ret x)) := by
  unfold ITree.trigger
  rw [itreeS.interp_vis]
  congr 1
  funext r
  rw [itreeS.interp_ret]

@[rocq_alias subst_bind]
theorem subst_bind (E : iEvent.{e, ev}) (T : Type t) (U : Type u)
    (k : T → itree E U) (i : itree E T) :
    ITree.subst k i = (i >>= k) := by
  rfl

@[rocq_alias taus]
inductive taus (E : iEvent.{e, ev}) (R : Type r) : itree E R → Nat → Prop where
  | taus_tau (itr0 : itree E R) (n : Nat) (TL : taus E R itr0 n) :
      taus E R (Tau itr0) (1 + n)
  | taus_ret (r : R) : taus E R (Ret r) 0
  | taus_vis (X : Type e) (e : E X) (k : X → itree E R) :
      taus E R (Vis e k) 0

export taus (taus_tau taus_ret taus_vis)

@[rocq_alias tauK]
def tauK {E : iEvent.{e, ev}} {R : Type r} : R → itree E R :=
  fun r => Tau (Ret r)

@[rocq_alias idK]
def idK {E : iEvent.{e, ev}} {R : Type r} : R → itree E R :=
  fun r => Ret r

@[rocq_alias idK_spec]
theorem idK_spec (E : iEvent.{e, ev}) (R : Type r) (i0 : itree E R) :
    i0 = (x <- i0 ;; idK x) := by
  simpa only [idK] using (itreeS.bind_ret_r i0).symm

@[rocq_alias trivial_Handler]
def trivial_Handler {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} [E -< F] :
    ∀ T : Type e, E T → itree F T :=
  fun T e => itreeS.trigger (E := E) (F := F) T e

@[rocq_alias observe_eta]
theorem observe_eta (E : iEvent.{e, ev}) (R : Type r) (itr0 itr1 : itree E R)
    (EQ : observe itr0 = observe itr1) : itr0 = itr1 := by
  calc
    itr0 = go (observe itr0) := itreeS.itree_eta itr0
    _ = go (observe itr1) := congrArg go EQ
    _ = itr1 := (itreeS.itree_eta itr1).symm

@[rocq_alias bind_ret_l_eta]
theorem bind_ret_l_eta (A : Type a) {E : iEvent.{e, ev}} {R : Type r}
    (k : A → itree E R) :
    (fun x : A => x0 <- Ret x ;; k x0) = k := by
  funext x
  rw [itreeS.bind_ret_l]

@[rocq_alias trigger_vis]
theorem trigger_vis {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} [E -< F]
    {X : Type e} (ev : E X) :
    itreeS.trigger (E := E) (F := F) X ev =
      itreeS.vis (E := E) (F := F) ev (fun x => Ret x) := rfl

@[rocq_alias vis_trigger]
theorem vis_trigger {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} [E -< F]
    {X : Type e} {R : Type r} (ev : E X) (k : X → itree F R) :
    itreeS.vis (E := E) (F := F) ev k =
      (x <- itreeS.trigger (E := E) (F := F) X ev ;; k x) := by
  rw [trigger_vis]
  unfold itreeS.vis
  rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]

@[rocq_alias vis_bind]
theorem vis_bind {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} [E -< F]
    {X : Type e} {T : Type t} {U : Type u} (ev : E X)
    (k₁ : X → itree F T) (k₂ : T → itree F U) :
    (y <- itreeS.vis (E := E) (F := F) ev k₁ ;; k₂ y) =
      itreeS.vis (E := E) (F := F) ev (fun x => y <- k₁ x ;; k₂ y) := by
  rw [vis_trigger, itreeS.bind_bind]
  rw [← vis_trigger]

@[rocq_alias bind_ext]
theorem bind_ext {E : iEvent.{e, ev}} {X : Type x} {Y : Type y}
    (itr0 itr1 : itree E X) (ktr : ktree E X Y) :
    itr0 = itr1 → (x <- itr0 ;; ktr x) = (x <- itr1 ;; ktr x) := by
  intro EQ
  subst itr1
  rfl

@[rocq_alias bind_extk]
theorem bind_extk {E : iEvent.{e, ev}} {X : Type x} {Y : Type y}
    {itr : itree E X} (ktr0 ktr1 : ktree E X Y) :
    (∀ x, ktr0 x = ktr1 x) →
      (x <- itr ;; ktr0 x) = (x <- itr ;; ktr1 x) := by
  intro EQ
  exact congrArg (fun ktr : ktree E X Y => x <- itr ;; ktr x) (funext EQ)

@[rocq_alias tau_ext]
theorem tau_ext {E : iEvent.{e, ev}} {X : Type x} {itr0 itr1 : itree E X} :
    itr0 = itr1 → Tau itr0 = Tau itr1 := by
  intro EQ
  exact congrArg Tau EQ

/-!
`itreeV E R` is the productive wrapper used by CRIS handlers: either a
non-visible tree, guarded by an initial `Tau` when converted back to `itree`,
or one visible event whose continuation resumes as an ordinary tree.
-/

@[rocq_alias itreeV]
inductive itreeV (E : iEvent.{e, ev}) (R : Type r) : Type (max (e + 1) ev r) where
  | itreeV_nvis (t : itree E R)
  | itreeV_vis {X : Type e} (ev : E X) (k : X → itree E R)

export itreeV (itreeV_nvis itreeV_vis)

@[rocq_alias itreeV_itree]
def itreeV_itree {E : iEvent.{e, ev}} {R : Type r} (i : itreeV E R) : itree E R :=
  match i with
  | itreeV_nvis t => Tau t
  | itreeV_vis ev k => ITree.bind (ITree.trigger _ ev) k

@[rocq_alias itreeV_map]
def itreeV_map {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} (f : E ~> F)
    (R : Type r) (t : itreeV E R) : itreeV F R :=
    match t with
    | itreeV_nvis t₀ => itreeV_nvis (translate f _ t₀)
    | itreeV_vis ev k => itreeV_vis (f _ ev) (fun x => translate f _ (k x))

@[rocq_alias _iterV]
def _iterV {E : iEvent.{e, ev}} {R : Type r} {I : Type i}
    (f : I → itreeV E (I ⊕ R)) (itr : itree E (I ⊕ R)) : itree E R :=
  PFunctor.M.corec'
    (fun rec tr =>
      match observe tr with
      | itreeF.RetF (Sum.inl i) =>
          match f i with
          | itreeV_nvis t =>
              Sum.inr <| ITreeCore.toObj <| itreeF.TauF (rec t)
          | itreeV_vis ev k =>
              Sum.inr <| ITreeCore.toObj <| itreeF.VisF ev (fun x => rec (k x))
      | itreeF.RetF (Sum.inr r) =>
          Sum.inr <| ITreeCore.toObj <| itreeF.RetF r
      | itreeF.TauF t =>
          Sum.inr <| ITreeCore.toObj <| itreeF.TauF (rec t)
      | itreeF.VisF ev k =>
          Sum.inr <| ITreeCore.toObj <| itreeF.VisF ev (fun x => rec (k x)))
    itr

@[rocq_alias iterV]
def iterV {E : iEvent.{e, ev}} {R : Type r} {I : Type i}
    (f : I → itreeV E (I ⊕ R)) (i : I) : itree E R :=
  _iterV f (itreeV_itree (f i))

@[rocq_alias _iterV_ret_r]
theorem _iterV_ret_r {E : iEvent.{e, ev}} {R : Type r} {I : Type i}
    (f : I → itreeV E (I ⊕ R)) (r : R) :
    _iterV f (Ret (Sum.inr r)) = Ret r := by
  unfold _iterV Ret go observe
  rw [PFunctor.M.unfold_corec']
  rw [PFunctor.M.dest_mk]
  simp [ITreeCore.fromObj, ITreeCore.toObj]
  congr
  funext i
  nomatch i

@[rocq_alias _iterV_tau]
theorem _iterV_tau {E : iEvent.{e, ev}} {R : Type r} {I : Type i}
    (f : I → itreeV E (I ⊕ R)) (t : itree E (I ⊕ R)) :
    _iterV f (Tau t) = Tau (_iterV f t) := by
  unfold _iterV Tau go observe
  rw [PFunctor.M.unfold_corec']
  rw [PFunctor.M.dest_mk]
  rfl

@[rocq_alias _iterV_vis]
theorem _iterV_vis {E : iEvent.{e, ev}} {R : Type r} {I : Type i}
    (f : I → itreeV E (I ⊕ R)) {X : Type e} (ev : E X)
    (k : X → itree E (I ⊕ R)) :
    _iterV f (Vis ev k) = Vis ev (fun x => _iterV f (k x)) := by
  unfold _iterV Vis go observe
  rw [PFunctor.M.unfold_corec']
  rw [PFunctor.M.dest_mk]
  rfl

@[rocq_alias _iterV_ret_l]
theorem _iterV_ret_l {E : iEvent.{e, ev}} {R : Type r} {I : Type i}
    (f : I → itreeV E (I ⊕ R)) (i : I) :
    _iterV f (Ret (Sum.inl i)) = _iterV f (itreeV_itree (f i)) := by
  cases h : f i with
  | itreeV_nvis t =>
      have hleft : _iterV f (Ret (Sum.inl i)) = Tau (_iterV f t) := by
        unfold _iterV Ret go observe
        rw [PFunctor.M.unfold_corec']
        rw [PFunctor.M.dest_mk]
        simp [ITreeCore.fromObj, ITreeCore.toObj, h]
        rfl
      rw [hleft]
      unfold itreeV_itree
      rw [_iterV_tau]
  | itreeV_vis ev k =>
      have hleft : _iterV f (Ret (Sum.inl i)) = Vis ev (fun x => _iterV f (k x)) := by
        unfold _iterV Ret go observe
        rw [PFunctor.M.unfold_corec']
        rw [PFunctor.M.dest_mk]
        simp [ITreeCore.fromObj, ITreeCore.toObj, h]
        rfl
      rw [hleft]
      unfold itreeV_itree
      change (Vis ev fun x => _iterV f (k x)) =
        _iterV f (ITree.bind (ITree.trigger _ ev) k)
      rw [itreeS.bind_trigger, _iterV_vis]

@[rocq_alias unfold_iterV]
theorem unfold_iterV {E : iEvent.{e, ev}} {R : Type r} {I : Type i}
    (f : I → itreeV E (I ⊕ R)) (i : I) :
    iterV f i =
      ITree.bind (itreeV_itree (f i))
        (fun lr =>
          match lr with
          | Sum.inl l => iterV f l
          | Sum.inr r => Ret r) := by
  let cont : I ⊕ R → itree E R :=
    fun lr =>
      match lr with
      | Sum.inl l => iterV f l
      | Sum.inr r => Ret r
  let Rel : itree E R → itree E R → Prop :=
    fun x y => x = y ∨ ∃ tr : itree E (I ⊕ R), x = _iterV f tr ∧ y = ITree.bind tr cont
  change _iterV f (itreeV_itree (f i)) = ITree.bind (itreeV_itree (f i)) cont
  refine PFunctor.M.bisim Rel ?_ _ _ (Or.inr ⟨itreeV_itree (f i), rfl, rfl⟩)
  intro x y hxy
  have same : ∀ z : itree E R,
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧ ∀ i, Rel (fch i) (gch i) := by
    intro z
    rcases hz : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun _ => Or.inl rfl⟩
  cases hxy with
  | inl h =>
      subst h
      exact same x
  | inr h =>
      rcases h with ⟨tr, hx, hy⟩
      subst x
      subst y
      cases hobs : observe tr with
      | RetF lr =>
          cases lr with
          | inl l =>
              have htr : tr = Ret (Sum.inl l) := by
                rw [itreeS.itree_eta tr, hobs]
                rfl
              rw [htr, _iterV_ret_l, itreeS.bind_ret_l]
              exact same (iterV f l)
          | inr r =>
              have htr : tr = Ret (Sum.inr r) := by
                rw [itreeS.itree_eta tr, hobs]
                rfl
              rw [htr, _iterV_ret_r, itreeS.bind_ret_l]
              exact same (Ret r)
      | TauF t =>
          have htr : tr = Tau t := by
            rw [itreeS.itree_eta tr, hobs]
            rfl
          rw [htr, _iterV_tau, itreeS.bind_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => _iterV f t),
            (fun _ => ITree.bind t cont), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact Or.inr ⟨t, rfl, rfl⟩
      | VisF ev k =>
          have htr : tr = Vis ev k := by
            rw [itreeS.itree_eta tr, hobs]
            rfl
          rw [htr, _iterV_vis, itreeS.bind_vis]
          refine ⟨ITreeCore.Shape.vis _ ev, (fun i => _iterV f (k i)),
            (fun i => ITree.bind (k i) cont), ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact Or.inr ⟨k i, rfl, rfl⟩

/-- Coq `iterC`: `ITree.iter` with one leading silent step. -/
@[rocq_alias iterC]
def iterC {E : iEvent.{e, ev}} {R : Type r} {I : Type i}
    (f : I → itree E (I ⊕ R)) : I → itree E R :=
  fun i => Tau (ITree.iter f i)

@[rocq_alias unfold_iterC]
theorem unfold_iterC {E : iEvent.{e, ev}} {R : Type r} {I : Type i}
    (f : I → itree E (I ⊕ R)) (i : I) :
    iterC f i =
      Tau (ITree.bind (f i) (fun res => ITree.on_left res (fun i' => iterC f i'))) := by
  unfold iterC
  rw [itreeS.unfold_iter]

theorem itreeV_itree_map {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    (f : E ~> F) {R : Type r} (t : itreeV E R) :
    itreeV_itree (itreeV_map f R t) = translate f R (itreeV_itree t) := by
  cases t with
  | itreeV_nvis t =>
      unfold itreeV_map itreeV_itree
      rw [itreeS.translate_tau]
  | itreeV_vis ev k =>
      unfold itreeV_map itreeV_itree ITree.trigger
      rw [itreeS.translate_bind, itreeS.translate_vis]
      rw [itreeS.bind_vis]
      simp [itreeS.translate_ret, itreeS.bind_vis, itreeS.bind_ret_l]

@[rocq_alias translate_ret_eta]
theorem translate_ret_eta {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (h : E ~> F) :
    (fun r : R => translate h R (Ret (E := E) r)) =
      (fun r : R => Ret (E := F) r) := by
  funext r
  rw [itreeS.translate_ret]

/-!
`interpV` is the productive interpreter used by the Coq CRIS transformations.
Unlike `itreeS.interp`, a visible handler result is exposed immediately; only a
non-visible handler result is guarded by a `Tau`.
-/

inductive interpVState (E : iEvent.{e, ev₁}) (F : iEvent.{e, ev₂})
    (R : Type r) : Type (max (e+1) ev₁ ev₂ r) where
  | src (tr : itree E R)
  | tgtTau {U : Type e} (t : itree F U) (k : U → itree E R)
  | tgtVis {U : Type e} {X : Type e} (ev : F X) (h : X → itree F U)
      (k : U → itree E R)

def interpVPlug {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {R : Type r}
    {U : Type e} (t : itree F U) (k : U → itree E R) :
    interpVState E F R :=
  match observe t with
  | itreeF.RetF x => interpVState.src (k x)
  | itreeF.TauF t' => interpVState.tgtTau t' k
  | itreeF.VisF ev h => interpVState.tgtVis ev h k

def interpVStep {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (handler : E ~> itreeV F) :
    ∀ {X : Type (max (max (max (e+1) ev₁) ev₂) r)},
      (interpVState E F R → X) → interpVState E F R → (ITreeCore.P F R).M ⊕
        (ITreeCore.P F R) X
  | _, rec, interpVState.src tr =>
      match observe tr with
      | itreeF.RetF r =>
          Sum.inr <| ITreeCore.toObj <| itreeF.RetF r
      | itreeF.TauF t =>
          Sum.inr <| ITreeCore.toObj <| itreeF.TauF (rec (interpVState.src t))
      | itreeF.VisF ev k =>
          match handler _ ev with
          | itreeV_nvis t =>
              Sum.inr <| ITreeCore.toObj <|
                itreeF.TauF (rec (interpVPlug t (fun x => k x)))
          | itreeV_vis ev' k' =>
              Sum.inr <| ITreeCore.toObj <|
                itreeF.VisF ev' (fun x' => rec (interpVPlug (k' x') (fun x => k x)))
  | _, rec, interpVState.tgtTau t k =>
      Sum.inr <| ITreeCore.toObj <| itreeF.TauF (rec (interpVPlug t k))
  | _, rec, interpVState.tgtVis ev h k =>
      Sum.inr <| ITreeCore.toObj <|
        itreeF.VisF ev (fun x => rec (interpVPlug (h x) k))

def interpVCore {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (handler : E ~> itreeV F) :
    interpVState E F R → itree F R :=
  PFunctor.M.corec' (interpVStep handler)

@[rocq_alias interpV]
def interpV {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    (handler : E ~> itreeV F) (R : Type r) (itr : itree E R) : itree F R :=
  interpVCore handler (interpVState.src itr)

private inductive interpVPlugRel {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (handler : E ~> itreeV F) :
    itree F R → itree F R → Prop where
  | refl (x : itree F R) : interpVPlugRel handler x x
  | plug {U : Type e} (t : itree F U) (k : U → itree E R) :
      interpVPlugRel handler
        (interpVCore handler (interpVPlug t k))
        (ITree.bind t (fun x => interpV handler R (k x)))

private theorem interpVCore_plug {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (handler : E ~> itreeV F) {U : Type e}
    (t : itree F U) (k : U → itree E R) :
    interpVCore handler (interpVPlug t k) =
      ITree.bind t (fun x => interpV handler R (k x)) := by
  refine PFunctor.M.bisim (interpVPlugRel handler) ?_ _ _
    (interpVPlugRel.plug t k)
  intro x y hxy
  have same : ∀ z : itree F R,
      ∃ a fch gch, PFunctor.M.dest z = PFunctor.Obj.mk a fch ∧
        PFunctor.M.dest z = PFunctor.Obj.mk a gch ∧
          ∀ i, interpVPlugRel handler (fch i) (gch i) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun i => interpVPlugRel.refl (ch i)⟩
  cases hxy with
  | refl =>
      exact same x
  | plug t k =>
      cases hobs : observe t with
      | RetF a =>
          have ht : t = Ret a := by
            rw [itreeS.itree_eta t, hobs]
            rfl
          rw [ht, itreeS.bind_ret_l]
          simpa [interpVCore, interpVPlug, interpV, Ret, go, observe]
            using same (interpVCore handler (interpVState.src (k a)))
      | TauF t' =>
          have ht : t = Tau t' := by
            rw [itreeS.itree_eta t, hobs]
            rfl
          rw [ht, itreeS.bind_tau]
          unfold interpVCore interpVPlug
          simp [Tau, go, observe]
          rw [PFunctor.M.unfold_corec']
          simp [interpVStep]
          refine ⟨ITreeCore.Shape.tau,
            (fun _ => interpVCore handler (interpVPlug t' k)), ?_, ?_⟩
          · rfl
          · refine ⟨(fun _ => ITree.bind t' (fun x => interpV handler R (k x))), ?_, ?_⟩
            · rfl
            · intro i
              cases i
              exact interpVPlugRel.plug t' k
      | VisF ev h =>
          have ht : t = Vis ev h := by
            rw [itreeS.itree_eta t, hobs]
            rfl
          rw [ht, itreeS.bind_vis]
          unfold interpVCore interpVPlug
          simp [Vis, go, observe]
          rw [PFunctor.M.unfold_corec']
          simp [interpVStep]
          refine ⟨ITreeCore.Shape.vis _ ev,
            (fun i => interpVCore handler (interpVPlug (h i) k)), ?_, ?_⟩
          · rfl
          · refine ⟨(fun i => ITree.bind (h i) (fun x => interpV handler R (k x))), ?_, ?_⟩
            · rfl
            · intro i
              exact interpVPlugRel.plug (h i) k

@[rocq_alias interpV_ret]
theorem interpV_ret {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r}
    (handler : E ~> itreeV F) (x : R) :
    interpV handler R (Ret x) = Ret x := by
  unfold interpV interpVCore Ret go
  rw [PFunctor.M.unfold_corec']
  apply congrArg PFunctor.M.mk
  simp [ITreeCore.toObj]
  congr
  funext i
  nomatch i

@[rocq_alias interpV_tau]
theorem interpV_tau {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r}
    (handler : E ~> itreeV F) (t : itree E R) :
    interpV handler R (Tau t) = Tau (interpV handler R t) := by
  unfold interpV interpVCore Tau go
  rw [PFunctor.M.unfold_corec']
  simp [interpVStep, observe]
  rfl

@[rocq_alias interpV_vis]
theorem interpV_vis {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r}
    (handler : E ~> itreeV F) {U : Type e} (ev : E U) (k : U → itree E R) :
    interpV handler R (Vis ev k) =
      ITree.bind (itreeV_itree (handler U ev)) (fun x => interpV handler R (k x)) := by
  cases h : handler U ev with
  | itreeV_nvis t =>
        unfold interpV interpVCore Vis go itreeV_itree
        rw [PFunctor.M.unfold_corec']
        simp [interpVStep, observe, h, itreeS.bind_tau]
        apply congrArg PFunctor.M.mk
        simp [ITreeCore.toObj]
        congr
        funext i
        cases i
        change interpVCore handler (interpVPlug t (fun x => k x)) =
          ITree.bind t (fun x => interpV handler R (k x))
        rw [interpVCore_plug]
  | itreeV_vis ev' k' =>
        unfold interpV interpVCore Vis go itreeV_itree ITree.trigger
        rw [PFunctor.M.unfold_corec']
        simp [interpVStep, observe, h]
        rw [itreeS.bind_bind, itreeS.bind_vis]
        simp [itreeS.bind_ret_l]
        apply congrArg PFunctor.M.mk
        simp [ITreeCore.toObj]
        congr
        funext x
        change interpVCore handler (interpVPlug (k' x) (fun x => k x)) =
          ITree.bind (k' x) (fun x => interpV handler R (k x))
        rw [interpVCore_plug]

@[rocq_alias interpV_trigger]
theorem interpV_trigger {E F : iEvent.{e, ev}} {R : Type e} (ev : E R)
    (handler : E ~> itreeV F) :
    interpV handler R (ITree.trigger R ev) = itreeV_itree (handler R ev) := by
  unfold ITree.trigger
  rw [interpV_vis]
  rw [show (fun x => interpV handler R (Ret x)) =
      fun x => Ret x by
    funext x
    rw [interpV_ret]]
  rw [itreeS.bind_ret_r]

private inductive interpV_bind_rel {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} {S : Type s} (handler : E ~> itreeV F) :
    itree F S → itree F S → Prop where
  | refl (x : itree F S) : interpV_bind_rel (R := R) handler x x
  | main (tr : itree E R) (k : R → itree E S) :
      interpV_bind_rel (R := R) handler
        (interpV handler S (ITree.bind tr k))
        (ITree.bind (interpV handler R tr) (fun r => interpV handler S (k r)))
  | tau (x y : itree F S) (rel : interpV_bind_rel (R := R) handler x y) :
      interpV_bind_rel (R := R) handler (Tau x) (Tau y)
  | bind_clo {U : Type e} (tr : itree F U) (k₁ k₂ : U → itree F S)
      (rel : ∀ u, interpV_bind_rel (R := R) handler (k₁ u) (k₂ u)) :
      interpV_bind_rel (R := R) handler (ITree.bind tr k₁) (ITree.bind tr k₂)

@[rocq_alias interpV_bind]
theorem interpV_bind {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} {S : Type s} (handler : E ~> itreeV F)
    (tr : itree E R) (k : R → itree E S) :
    interpV handler S (ITree.bind tr k) =
      ITree.bind (interpV handler R tr) (fun r => interpV handler S (k r)) := by
  refine PFunctor.M.bisim (interpV_bind_rel (R := R) handler) ?_ _ _
    (interpV_bind_rel.main tr k)
  intro x y hxy
  have same : ∀ z : itree F S,
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧
          ∀ i, interpV_bind_rel (R := R) handler (fch i) (gch i) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun i => interpV_bind_rel.refl (ch i)⟩
  induction hxy with
  | refl z =>
      exact same z
  | tau x y hrel ih =>
      refine ⟨ITreeCore.Shape.tau, (fun _ => x), (fun _ => y), ?_, ?_, ?_⟩
      · unfold Tau go
        rfl
      · unfold Tau go
        rfl
      · intro i
        cases i
        exact hrel
  | main tr₀ k₀ =>
      cases hobs : observe tr₀ with
      | RetF a =>
          have htr : tr₀ = Ret a := by
            rw [itreeS.itree_eta tr₀, hobs]
            rfl
          rw [htr, itreeS.bind_ret_l, interpV_ret, itreeS.bind_ret_l]
          exact same (interpV handler S (k₀ a))
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by
            rw [itreeS.itree_eta tr₀, hobs]
            rfl
          rw [htr, itreeS.bind_tau, interpV_tau, interpV_tau, itreeS.bind_tau]
          refine ⟨ITreeCore.Shape.tau,
            (fun _ => interpV handler S (ITree.bind tr' k₀)),
            (fun _ => ITree.bind (interpV handler R tr')
              (fun r => interpV handler S (k₀ r))), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact interpV_bind_rel.main tr' k₀
      | VisF ev kvis =>
            have htr : tr₀ = Vis ev kvis := by
              rw [itreeS.itree_eta tr₀, hobs]
              rfl
            rw [htr, itreeS.bind_vis, interpV_vis, interpV_vis, itreeS.bind_bind]
            cases hbase : handler _ ev with
            | itreeV_nvis base =>
                unfold itreeV_itree
                rw [itreeS.bind_tau, itreeS.bind_tau]
                refine ⟨ITreeCore.Shape.tau,
                  (fun _ => ITree.bind base
                    (fun x => interpV handler S (ITree.bind (kvis x) k₀))),
                  (fun _ => ITree.bind base
                    (fun x => ITree.bind (interpV handler R (kvis x))
                      (fun r => interpV handler S (k₀ r)))), ?_, ?_, ?_⟩
                · unfold Tau go
                  rfl
                · unfold Tau go
                  rfl
                · intro i
                  cases i
                  exact interpV_bind_rel.bind_clo base
                    (fun x => interpV handler S (ITree.bind (kvis x) k₀))
                    (fun x => ITree.bind (interpV handler R (kvis x))
                      (fun r => interpV handler S (k₀ r)))
                    (by
                      intro x
                      exact interpV_bind_rel.main (handler := handler) (kvis x) k₀)
            | itreeV_vis evF kbase =>
                unfold itreeV_itree ITree.trigger
                simp
                rw [itreeS.bind_bind, itreeS.bind_bind]
                rw [itreeS.bind_vis, itreeS.bind_vis]
                simp [itreeS.bind_ret_l]
                refine ⟨ITreeCore.Shape.vis _ evF,
                  (fun i => ITree.bind (kbase i)
                    (fun x => interpV handler S (ITree.bind (kvis x) k₀))), ?_,
                  (fun i => ITree.bind (kbase i)
                    (fun x => ITree.bind (interpV handler R (kvis x))
                      (fun r => interpV handler S (k₀ r)))), ?_, ?_⟩
                · rfl
                · rfl
                · intro i
                  exact interpV_bind_rel.bind_clo (kbase i)
                    (fun x => interpV handler S (ITree.bind (kvis x) k₀))
                    (fun x => ITree.bind (interpV handler R (kvis x))
                      (fun r => interpV handler S (k₀ r)))
                    (by
                      intro x
                      exact interpV_bind_rel.main (handler := handler) (kvis x) k₀)
  | bind_clo tr₀ k₁ k₂ rel ih =>
      cases hobs : observe tr₀ with
      | RetF a =>
          have htr : tr₀ = Ret a := by
            rw [itreeS.itree_eta tr₀, hobs]
            rfl
          rw [htr, itreeS.bind_ret_l, itreeS.bind_ret_l]
          exact ih a
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by
            rw [itreeS.itree_eta tr₀, hobs]
            rfl
          rw [htr, itreeS.bind_tau, itreeS.bind_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => ITree.bind tr' k₁),
            (fun _ => ITree.bind tr' k₂), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact interpV_bind_rel.bind_clo tr' k₁ k₂ rel
      | VisF ev kvis =>
          have htr : tr₀ = Vis ev kvis := by
            rw [itreeS.itree_eta tr₀, hobs]
            rfl
          rw [htr, itreeS.bind_vis, itreeS.bind_vis]
          refine ⟨ITreeCore.Shape.vis _ ev, (fun i => ITree.bind (kvis i) k₁),
            (fun i => ITree.bind (kvis i) k₂), ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact interpV_bind_rel.bind_clo (kvis i) k₁ k₂ rel

end CRIS
