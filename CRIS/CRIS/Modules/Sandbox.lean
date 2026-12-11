/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.FSpec
public import CRIS.ProofMode.HNormClasses
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Sandboxing (CRIS port)

Lean port of `theories/modules/Sandbox.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

namespace SB

variable {«Σ» : GRA.{g+1}}

@[rocq_alias SB.msk_default, reducible]
def msk_default (T : Type (g+1)) (e : crisE.{g} «Σ» T) : Bool := by
  classical
  exact match e with
    | sum1.inl1 ag =>
        match ag with
        | agE.Assume _ => false
        | agE.AssumeRes _ => true
        | agE.Guarantee _ => true
    | sum1.inr1 rest =>
        match rest with
        | sum1.inl1 call =>
            match call with
            | callE.Call _ _ => false
            | callE.Spawn _ _ => false
            | callE.Yield _ => false
            | callE.GetTid => false
        | sum1.inr1 rest =>
            match rest with
            | sum1.inl1 pg =>
                match pg with
                | pgE.SPut _ _ => false
                | pgE.SGet _ => false
            | sum1.inr1 core =>
                match core with
                | coreE.Choose _ => true
                | coreE.Take _ =>
                    if _ : ∃ P : Prop, T = EventProp.{g} P then true else false
                | coreE.IO _ _ => false

@[rocq_alias SB.handle]
def handle (msk : emask.{g} «Σ») : crisE.{g} «Σ» ~> itreeV (crisE.{g} «Σ») :=
  fun T ev =>
    bif msk T ev || msk_default T ev then
      itreeV_vis ev (fun x => Ret x)
    else
      itreeV_vis
        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
          (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
        (fun v => False.elim v.down.down)

@[rocq_alias SB.sandbox]
def sandbox (msk : emask.{g} «Σ») {T : Type r}
    (itr : itree (crisE.{g} «Σ») T) : itree (crisE.{g} «Σ») T :=
  interpV (handle msk) T itr

@[rocq_alias SB.sandbox_body]
def sandbox_body (kb : emask.{g} «Σ» × fbody.{g} «Σ») : fbody.{g} «Σ» :=
  fun arg => sandbox kb.1 (kb.2 arg)

end SB

/-! ## Sandboxing interpretation lemmas -/

namespace SBRed

variable {«Σ» : GRA.{g+1}}

@[rocq_alias SBRed.bind]
theorem bind (msk : emask.{g} «Σ») {A : Type r} {B : Type s}
    (itr : itree (crisE.{g} «Σ») A)
    (ktr : A → itree (crisE.{g} «Σ») B) :
    SB.sandbox msk (itr >>= ktr) =
      ITree.bind (SB.sandbox msk itr) (fun a => SB.sandbox msk (ktr a)) := by
  unfold SB.sandbox
  rw [interpV_bind]

@[rocq_alias SBRed.tau]
theorem tau (msk : emask.{g} «Σ») {A : Type r}
    (itr : itree (crisE.{g} «Σ») A) :
    SB.sandbox msk (Tau itr) = Tau (SB.sandbox msk itr) := by
  unfold SB.sandbox
  rw [interpV_tau]

@[rocq_alias SBRed.ret]
theorem ret (msk : emask.{g} «Σ») {A : Type r} (a : A) :
    SB.sandbox msk (Ret a : itree (crisE.{g} «Σ») A) = Ret a := by
  unfold SB.sandbox
  rw [interpV_ret]

@[rocq_alias SBRed.vis]
theorem vis (msk : emask.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : crisE.{g} «Σ» X) (k : X → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk (Vis ev k) =
      bif msk X ev || SB.msk_default X ev then
        Vis ev (fun x => SB.sandbox msk (k x))
      else
        itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
          (coreE.Take (EventProp.{g} False))
          (fun v => False.elim v.down.down) := by
  unfold SB.sandbox
  rw [interpV_vis]
  unfold SB.handle itreeV_itree
  by_cases h : msk X ev || SB.msk_default X ev
  · simp [h]
    rw [itreeS.bind_bind, itreeS.bind_trigger]
    simp [itreeS.bind_ret_l]
  · simp [h]
    unfold itreeS.vis
    rw [itreeS.bind_bind, itreeS.bind_trigger]
    unfold Vis go
    congr
    funext v
    exact False.elim v.down.down

private theorem sandbox_impossibleU (msk : emask.{g} «Σ») {R : Type r} :
    SB.sandbox msk (impossibleU (E := crisE.{g} «Σ») (A := R)) =
      impossibleU (E := crisE.{g} «Σ») (A := R) := by
  unfold impossibleU
  rw [bind_trigger_vis]
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  congr
  funext v
  exact False.elim v.down.down

private theorem sandbox_impossibleN (msk : emask.{g} «Σ») {R : Type r} :
    SB.sandbox msk (impossibleN (E := crisE.{g} «Σ») (A := R)) =
      impossibleN (E := crisE.{g} «Σ») (A := R) := by
  unfold impossibleN
  rw [bind_trigger_vis]
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  congr
  funext v
  exact False.elim v.down.down

@[rocq_alias SBRed.assumeK]
theorem assumeK (msk : emask.{g} «Σ») {R : Type r} (P : Prop)
    (itr : itree (crisE.{g} «Σ») R) :
    SB.sandbox msk (assumeK (E := crisE.{g} «Σ») P itr) =
      assumeK (E := crisE.{g} «Σ») P (SB.sandbox msk itr) := by
  unfold CRIS.assumeK
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]

@[rocq_alias SBRed.guaranteeK]
theorem guaranteeK (msk : emask.{g} «Σ») {R : Type r} (P : Prop)
    (itr : itree (crisE.{g} «Σ») R) :
    SB.sandbox msk (guaranteeK (E := crisE.{g} «Σ») P itr) =
      guaranteeK (E := crisE.{g} «Σ») P (SB.sandbox msk itr) := by
  unfold CRIS.guaranteeK
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]

@[rocq_alias SBRed.unwrapUK]
theorem unwrapUK (msk : emask.{g} «Σ») {X : Type u} {R : Type r}
    (x : Option X) (ktr : X → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk (CRIS.unwrapUK (E := crisE.{g} «Σ») x ktr) =
      CRIS.unwrapUK (E := crisE.{g} «Σ») x (fun x => SB.sandbox msk (ktr x)) := by
  cases x with
  | none => simp [CRIS.unwrapUK, sandbox_impossibleU]
  | some _ => rfl

@[rocq_alias SBRed.unwrapNK]
theorem unwrapNK (msk : emask.{g} «Σ») {X : Type u} {R : Type r}
    (x : Option X) (ktr : X → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk (CRIS.unwrapNK (E := crisE.{g} «Σ») x ktr) =
      CRIS.unwrapNK (E := crisE.{g} «Σ») x (fun x => SB.sandbox msk (ktr x)) := by
  cases x with
  | none => simp [CRIS.unwrapNK, sandbox_impossibleN]
  | some _ => rfl

private theorem sandbox_RealUpdate (msk : emask.{g} «Σ»)
    (pp : iProp «Σ» → iProp «Σ» → Prop) :
    SB.sandbox msk (RealUpdate («Σ» := «Σ») pp) = RealUpdate («Σ» := «Σ») pp := by
  unfold RealUpdate
  rw [CRIS.Seal.sealing_eq]
  unfold itreeS.trigger ITree.trigger
  repeat rw [SBRed.bind]
  repeat rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq,
    SBRed.ret]
  rw [itreeS.bind_vis]
  rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]
  congr
  funext a
  rw [SBRed.bind]
  rw [SBRed.vis]
  simp [SB.msk_default, SBRed.ret, itreeS.bind_vis, itreeS.bind_ret_l]
  congr
  funext _
  rw [SBRed.vis]
  simp [SB.msk_default, SBRed.ret]

@[rocq_alias SBRed.ruK]
theorem ruK (msk : emask.{g} «Σ») {R : Type r}
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (ktr : Unit → itree (crisE.{g} «Σ») R) :
    SB.sandbox msk (RealUpdateK pp ktr) =
      RealUpdateK pp (fun x => SB.sandbox msk (ktr x)) := by
  unfold RealUpdateK
  rw [SBRed.bind, sandbox_RealUpdate]

end SBRed

section INSTANCES

@[rocq_alias HNormContext_SB_sandbox]
instance {«Σ» : GRA.{g+1}} {R : Type r} (msk : emask.{g} «Σ»)
    (itr : itree (crisE.{g} «Σ») R) :
    HNormContext (SB.sandbox msk itr) (SB.sandbox msk) itr where
  HNormContext_equal := rfl

@[rocq_alias HNormReduce_SB_ret]
instance (priority := default - 10) {«Σ» : GRA.{g+1}} {A : Type a}
    (msk : emask.{g} «Σ») (x : A) :
    HNormReduce (SB.sandbox msk) (Ret x) (Ret x) false where
  HNormReduce_equal := SBRed.ret msk x

@[rocq_alias HNormReduce_SB_tau]
instance (priority := default - 10) {«Σ» : GRA.{g+1}} {A : Type a}
    (msk : emask.{g} «Σ») (t : itree (crisE.{g} «Σ») A) :
    HNormReduce (SB.sandbox msk) (Tau t) (Tau (SB.sandbox msk t)) false where
  HNormReduce_equal := SBRed.tau msk t

@[rocq_alias HNormReduce_SB_vis_choose]
instance (priority := default - 5) {«Σ» : GRA.{g+1}} {X : Type (g+1)} {R : Type r}
    (msk : emask.{g} «Σ») (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SB.sandbox msk)
      (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ») (coreE.Choose X) k)
      (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ») (coreE.Choose X)
        (fun x => SB.sandbox msk (k x))) false where
  HNormReduce_equal := by
    unfold itreeS.vis
    rw [SBRed.vis]
    simp [SB.msk_default, subevent_core_cris_eq]

@[rocq_alias HNormReduce_SB_vis_take]
instance (priority := default - 5) {«Σ» : GRA.{g+1}} {P : Prop} {R : Type r}
    (msk : emask.{g} «Σ»)
    (k : EventProp.{g} P → itree (crisE.{g} «Σ») R) :
    HNormReduce (SB.sandbox msk)
      (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (coreE.Take (EventProp.{g} P)) k)
      (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (coreE.Take (EventProp.{g} P)) (fun x => SB.sandbox msk (k x))) false where
  HNormReduce_equal := by
    unfold itreeS.vis
    rw [SBRed.vis]
    simp [SB.msk_default, subevent_core_cris_eq]

@[rocq_alias HNormReduce_SB_vis]
instance (priority := default - 10) {«Σ» : GRA.{g+1}} {X : Type (g+1)} {R : Type r}
    (msk : emask.{g} «Σ») (e : crisE.{g} «Σ» X) (b : Bool)
    (k : X → itree (crisE.{g} «Σ») R)
    [H : HNormBool (msk X e || SB.msk_default X e) b] :
    HNormReduce (SB.sandbox msk) (Vis e k)
      (bif b then Vis e (fun x => SB.sandbox msk (k x))
       else
         itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
           (coreE.Take (EventProp.{g} False))
           (fun v => False.elim v.down.down)) true where
  HNormReduce_equal := by
    rw [SBRed.vis, H.HNormBool_equal]

@[rocq_alias HNormReduce_SB_assumeK]
instance (priority := default - 5) {«Σ» : GRA.{g+1}} {R : Type r}
    (msk : emask.{g} «Σ») (P : Prop) (t : itree (crisE.{g} «Σ») R) :
    HNormReduce (SB.sandbox msk) (assumeK P t)
      (assumeK P (SB.sandbox msk t)) false where
  HNormReduce_equal := SBRed.assumeK msk P t

@[rocq_alias HNormReduce_SB_guaranteeK]
instance (priority := default - 5) {«Σ» : GRA.{g+1}} {R : Type r}
    (msk : emask.{g} «Σ») (P : Prop) (t : itree (crisE.{g} «Σ») R) :
    HNormReduce (SB.sandbox msk) (guaranteeK P t)
      (guaranteeK P (SB.sandbox msk t)) false where
  HNormReduce_equal := SBRed.guaranteeK msk P t

@[rocq_alias HNormReduce_SB_unwrapUK]
instance (priority := default - 15) {«Σ» : GRA.{g+1}} {X : Type x} {R : Type r}
    (msk : emask.{g} «Σ») (x : Option X)
    (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SB.sandbox msk) (unwrapUK x k)
      (unwrapUK x (fun y => SB.sandbox msk (k y))) false where
  HNormReduce_equal := SBRed.unwrapUK msk x k

@[rocq_alias HNormReduce_SB_unwrapNK]
instance (priority := default - 15) {«Σ» : GRA.{g+1}} {X : Type x} {R : Type r}
    (msk : emask.{g} «Σ») (x : Option X)
    (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SB.sandbox msk) (unwrapNK x k)
      (unwrapNK x (fun y => SB.sandbox msk (k y))) false where
  HNormReduce_equal := SBRed.unwrapNK msk x k

@[rocq_alias HNormReduce_SB_RealUpdateK]
instance (priority := default - 5) {«Σ» : GRA.{g+1}} {R : Type r}
    (msk : emask.{g} «Σ») (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k : Unit → itree (crisE.{g} «Σ») R) :
    HNormReduce (SB.sandbox msk) (RealUpdateK pp k)
      (RealUpdateK pp (fun x => SB.sandbox msk (k x))) false where
  HNormReduce_equal := SBRed.ruK msk pp k

@[rocq_alias HNormReduce_SB_bind]
instance (priority := default - 30) {«Σ» : GRA.{g+1}} {A : Type a} {B : Type b}
    (msk : emask.{g} «Σ») (t : itree (crisE.{g} «Σ») A)
    (k : A → itree (crisE.{g} «Σ») B) :
    HNormReduce (SB.sandbox msk) (t >>= k)
      (x <- SB.sandbox msk t ;; SB.sandbox msk (k x)) false where
  HNormReduce_equal := SBRed.bind msk t k

end INSTANCES

private inductive sandboxSandboxRel.{g,r} {«Σ» : GRA.{g+1}} {R : Type r} :
    itree (crisE.{g} «Σ») R → itree (crisE.{g} «Σ») R → Prop where
  | refl (x : itree (crisE.{g} «Σ») R) : sandboxSandboxRel x x
  | main (t : itree (crisE.{g} «Σ») R)
      (msk1 : emask.{g} «Σ») (msk2 : emask.{g} «Σ»)
      (hsub : msk_sub msk1 msk2) :
      sandboxSandboxRel (SB.sandbox msk2 (SB.sandbox msk1 t)) (SB.sandbox msk1 t)

@[rocq_alias sandbox_sandbox]
theorem sandbox_sandbox.{g,r} {«Σ» : GRA.{g+1}} {R : Type r}
    (t : itree (crisE.{g} «Σ») R) (msk1 msk2 : emask.{g} «Σ») :
    msk_sub msk1 msk2 →
      SB.sandbox msk2 (SB.sandbox msk1 t) = SB.sandbox msk1 t := by
  intro hsub
  refine PFunctor.M.bisim (sandboxSandboxRel.{g,r} («Σ» := «Σ») (R := R)) ?_ _ _
    (sandboxSandboxRel.main t msk1 msk2 hsub)
  intro x y hxy
  have same : ∀ z : itree (crisE.{g} «Σ») R,
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧
          ∀ i, sandboxSandboxRel.{g,r} («Σ» := «Σ») (R := R) (fch i) (gch i) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun i => sandboxSandboxRel.refl (ch i)⟩
  induction hxy with
  | refl z =>
      exact same z
  | main t0 m1 m2 hs =>
      cases hobs : observe t0 with
      | RetF a =>
          have ht : t0 = Ret a := by
            rw [itree_eta t0, hobs]
            rfl
          rw [ht, SBRed.ret, SBRed.ret]
          exact same (Ret a)
      | TauF t' =>
          have ht : t0 = Tau t' := by
            rw [itree_eta t0, hobs]
            rfl
          rw [ht, SBRed.tau, SBRed.tau]
          refine ⟨ITreeCore.Shape.tau,
            (fun _ => SB.sandbox m2 (SB.sandbox m1 t')),
            (fun _ => SB.sandbox m1 t'), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact sandboxSandboxRel.main t' m1 m2 hs
      | VisF ev k =>
          have ht : t0 = Vis ev k := by
            rw [itree_eta t0, hobs]
            rfl
          rw [ht, SBRed.vis]
          by_cases h1 : (m1 _ ev || SB.msk_default _ ev) = true
          · simp [h1]
            have h2 : (m2 _ ev || SB.msk_default _ ev) = true := by
              by_cases hdef : SB.msk_default _ ev = true
              · simp [hdef]
              · simp [hdef] at h1 ⊢
                exact hs _ ev h1
            rw [SBRed.vis]
            simp [h2]
            refine ⟨ITreeCore.Shape.vis _ ev,
              (fun x => SB.sandbox m2 (SB.sandbox m1 (k x))), ?_⟩
            constructor
            · unfold Vis go
              rfl
            · refine ⟨(fun x => SB.sandbox m1 (k x)), ?_, ?_⟩
              · unfold Vis go
                rfl
              · intro i
                exact sandboxSandboxRel.main (k i) m1 m2 hs
          · simp [h1]
            unfold itreeS.vis
            rw [SBRed.vis]
            simp [SB.msk_default, subevent_core_cris_eq]
            refine ⟨ITreeCore.Shape.vis _ (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
                (EventProp.{g} False) (coreE.Take (EventProp.{g} False))),
              (fun v : EventProp.{g} False => SB.sandbox m2 (False.elim v.down.down)), ?_⟩
            constructor
            · unfold Vis go
              rfl
            · refine ⟨(fun v : EventProp.{g} False => False.elim v.down.down), ?_, ?_⟩
              · unfold Vis go
                rfl
              · intro v
                exact False.elim v.down.down

syntax:60 "░ " term:61 : term

@[app_unexpander SB.sandbox]
meta def unexpandSandbox : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $it) => `(░ $it)
  | _ => throw ()

syntax:max "⇓sbox(" term ")" : term
macro_rules
  | `(⇓sbox($msk)) => `(SB.sandbox $msk)

end

end CRIS
