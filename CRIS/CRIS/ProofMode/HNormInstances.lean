/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Modules.FSpec
public import CRIS.Modules.SModTr
public import CRIS.ProofMode.HNormClasses
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Head-normalization instances

Lean port of `theories/proofmode/HNormInstances.v`.
-/

namespace CRIS

open itreeS Iris Iris.Discrete BI
open scoped itreeS.ITreeNotations

noncomputable section

open Iris.Std

/-- Fuel bounds failed searches when the string or part of the set is symbolic.
All three inputs are ordinary parameters (Rocq's `Hint Mode ... + + +`). -/
@[rocq_alias HNormSetMember]
class HNormSetMember (fuel : Nat) (x : String) (s : GSet String) : Prop where
  hnorm_set_member : x ∈ s

@[rocq_alias HNormSetMember_singleton]
instance (priority := default - 1) HNormSetMember_singleton (fuel : Nat) (x : String) :
    HNormSetMember (fuel + 1) x {x} where
  hnorm_set_member := LawfulSet.mem_singleton.mpr rfl

@[rocq_alias HNormSetMember_union_l]
instance (priority := default - 2) HNormSetMember_union_l
    (fuel : Nat) (x : String) (s₁ s₂ : GSet String) [h : HNormSetMember fuel x s₁] :
    HNormSetMember (fuel + 1) x (s₁ ∪ s₂) where
  hnorm_set_member := LawfulSet.mem_union.mpr (.inl h.hnorm_set_member)

@[rocq_alias HNormSetMember_union_r]
instance (priority := default - 3) HNormSetMember_union_r
    (fuel : Nat) (x : String) (s₁ s₂ : GSet String) [h : HNormSetMember fuel x s₂] :
    HNormSetMember (fuel + 1) x (s₁ ∪ s₂) where
  hnorm_set_member := LawfulSet.mem_union.mpr (.inr h.hnorm_set_member)

@[rocq_alias HNormBool_member_and]
instance (priority := default - 1) HNormBool_member_and
    (x : String) (s : GSet String) (b b' : Bool)
    [Hmem : HNormSetMember 32 x s] [Hbool : HNormBool b b'] :
    HNormBool (bool_decide (x ∈ s ∧ b = true)) b' where
  HNormBool_equal := by
    rcases Hbool with ⟨rfl⟩
    cases b <;> simp [bool_decide, Hmem.hnorm_set_member]

section BOOL_INSTANCES

/-- In particular the first scope in a list can be symbolic. -/
@[rocq_alias HNormBool_elem_of_list_here]
instance (priority := default - 1) HNormBool_elem_of_list_here
    {A : Type u} (x : A) (xs : List A) [Decidable (x ∈ x :: xs)] :
    HNormBool (bool_decide (x ∈ x :: xs)) true where
  HNormBool_equal := bool_decide_eq_true_2 _ List.mem_cons_self

@[rocq_alias HNormBool_orb_true_l]
instance (priority := default - 5) (a b : Bool) [HA : HNormBool a true] :
    HNormBool (a || b) true where
  HNormBool_equal := by rcases HA with ⟨rfl⟩; simp

@[rocq_alias HNormBool_orb_true_r]
instance (priority := default - 5) (a b : Bool) [HB : HNormBool b true] :
    HNormBool (a || b) true where
  HNormBool_equal := by rcases HB with ⟨rfl⟩; simp

@[rocq_alias HNormBool_orb_false_l]
instance (priority := default - 10) (a b b' : Bool)
    [HA : HNormBool a false] [HB : HNormBool b b'] :
    HNormBool (a || b) b' where
  HNormBool_equal := by rcases HA with ⟨rfl⟩; rcases HB with ⟨rfl⟩; simp

@[rocq_alias HNormBool_orb_false_r]
instance (priority := default - 10) (a a' b : Bool)
    [HA : HNormBool a a'] [HB : HNormBool b false] :
    HNormBool (a || b) a' where
  HNormBool_equal := by rcases HA with ⟨rfl⟩; rcases HB with ⟨rfl⟩; simp

@[rocq_alias HNormBool_orb_cong]
instance (priority := default - 15) (a a' b b' : Bool)
    [HA : HNormBool a a'] [HB : HNormBool b b'] :
    HNormBool (a || b) (a' || b') where
  HNormBool_equal := by rcases HA with ⟨rfl⟩; rcases HB with ⟨rfl⟩; rfl

@[rocq_alias HNormBool_andb_true_l]
instance (priority := default - 10) (a b b' : Bool)
    [HA : HNormBool a true] [HB : HNormBool b b'] :
    HNormBool (a && b) b' where
  HNormBool_equal := by rcases HA with ⟨rfl⟩; rcases HB with ⟨rfl⟩; simp

@[rocq_alias HNormBool_andb_true_r]
instance (priority := default - 10) (a a' b : Bool)
    [HA : HNormBool a a'] [HB : HNormBool b true] :
    HNormBool (a && b) a' where
  HNormBool_equal := by rcases HA with ⟨rfl⟩; rcases HB with ⟨rfl⟩; simp

@[rocq_alias HNormBool_andb_false_l]
instance (priority := default - 5) (a b : Bool) [HA : HNormBool a false] :
    HNormBool (a && b) false where
  HNormBool_equal := by rcases HA with ⟨rfl⟩; simp

@[rocq_alias HNormBool_andb_false_r]
instance (priority := default - 5) (a b : Bool) [HB : HNormBool b false] :
    HNormBool (a && b) false where
  HNormBool_equal := by rcases HB with ⟨rfl⟩; simp

@[rocq_alias HNormBool_andb_cong]
instance (priority := default - 15) (a a' b b' : Bool)
    [HA : HNormBool a a'] [HB : HNormBool b b'] :
    HNormBool (a && b) (a' && b') where
  HNormBool_equal := by rcases HA with ⟨rfl⟩; rcases HB with ⟨rfl⟩; rfl

@[rocq_alias HNormBool_refl]
instance (priority := default - 20) (a : Bool) : HNormBool a a where
  HNormBool_equal := rfl

end BOOL_INSTANCES

/- Lean class search indexes mask applications by their head constant. The
following instances expose the same Boolean tests that Rocq sees by reduction.
Use the two event representations accepted by the sandbox normalizer. -/
section SymbolicMasks

variable {«Σ» : GRA.{g+1}}

instance (priority := default - 2) hNormBool_sf_scope_here
    (s f : String) (xs : List String) :
    HNormBool (bool_decide ((sf s f).scope ∈ s :: xs)) true :=
  HNormBool_elem_of_list_here s xs

instance (priority := default - 2) hNormBool_msk_true
    {X : Type (g+1)} (ev : crisE.{g} «Σ» X) :
    HNormBool (msk_true («Σ» := «Σ») X ev) true := ⟨rfl⟩

instance (priority := default - 2) hNormBool_msk_scp_get
    (k : key) (scp : List String) (msk : emask.{g} «Σ»)
    [h : HNormBool (bool_decide (k.scope ∈ scp)) true] :
    HNormBool (msk_scp scp msk _
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») _ (pgE.SGet k))) true :=
  h

instance (priority := default - 2) hNormBool_msk_scp_put
    (k : key) (v : Any.t.{g}) (scp : List String) (msk : emask.{g} «Σ»)
    [h : HNormBool (bool_decide (k.scope ∈ scp)) true] :
    HNormBool (msk_scp scp msk _
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») _ (pgE.SPut k v))) true :=
  h

instance (priority := default - 2) hNormBool_msk_scp_call
    {X : Type (g+1)} (ev : callE.{g} X) (scp : List String) (msk : emask.{g} «Σ»)
    [h : HNormBool (msk X (subevent (E := callE.{g}) (F := crisE.{g} «Σ») X ev)) true] :
    HNormBool (msk_scp scp msk X
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») X ev)) true :=
  h

instance (priority := default - 3) hNormBool_raw_pg
    {X : Type (g+1)} (ev : pgE.{g} X) (msk : emask.{g} «Σ»)
    [h : HNormBool (msk X (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)) true] :
    HNormBool (msk X (sum1.inr1 (sum1.inr1 (sum1.inl1 ev)))) true :=
  h

instance (priority := default - 3) hNormBool_raw_call
    {X : Type (g+1)} (ev : callE.{g} X) (msk : emask.{g} «Σ»)
    [h : HNormBool (msk X (subevent (E := callE.{g}) (F := crisE.{g} «Σ») X ev)) true] :
    HNormBool (msk X (sum1.inr1 (sum1.inl1 ev))) true :=
  h

end SymbolicMasks

section BIND_INSTANCES

/-- Lean's standard `do` notation elaborates through the `Monad` projection,
whereas the CRIS ITree notations elaborate directly to `ITree.bind`.  Expose
the former to the Rocq-style head normalizer before applying the shared bind
instances below.  `Monad` itself requires both result types to live in the
same universe, hence the single universe parameter here. -/
instance hNormExpand_monad_bind_itree
    {E : itreeS.iEvent.{e, ev}} {A B : Type a}
    (itr : itree E A) (ktr : A → itree E B) :
    HNormExpand (do let x ← itr; ktr x) (ITree.bind itr ktr) where
  HNormExpand_equal := rfl

@[rocq_alias HNormContext_bind]
instance {E : itreeS.iEvent.{e, ev}} {A : Type a} {B : Type b}
    (itr : itree E A) (ktr : A → itree E B) :
    HNormContext (itr >>= ktr) (fun itr' => itr' >>= ktr) itr where
  HNormContext_equal := rfl

@[rocq_alias HNormReduce_bind_ret]
instance (priority := default - 10) {E : itreeS.iEvent.{e, ev}} {A : Type a} {B : Type b}
    (ktr : A → itree E B) (x : A) :
    HNormReduce (fun t : itree E A => t >>= ktr) (Ret x) (ktr x) true where
  HNormReduce_equal := itreeS.bind_ret_l x ktr

@[rocq_alias HNormReduce_bind_tau]
instance (priority := default - 10) {E : itreeS.iEvent.{e, ev}} {A : Type a} {B : Type b}
    (ktr : A → itree E B) (t : itree E A) :
    HNormReduce (fun t' : itree E A => t' >>= ktr)
      (Tau t) (Tau (t >>= ktr)) false where
  HNormReduce_equal := itreeS.bind_tau t ktr

@[rocq_alias HNormReduce_bind_vis]
instance (priority := default - 20) {E : itreeS.iEvent.{e, ev}} {A : Type a} {B : Type b}
    {X : Type e} (ktr : A → itree E B) (e : E X)
    (k : X → itree E A) :
    HNormReduce (fun t : itree E A => t >>= ktr) (Vis e k)
      (Vis e (fun x => k x >>= ktr)) false where
  HNormReduce_equal := itreeS.bind_vis e k ktr

@[rocq_alias HNormReduce_bind_assumeK]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {A : Type a} {B : Type b} (ktr : A → itree E B) (P : Prop)
    (t : itree E A) :
    HNormReduce (fun t' : itree E A => t' >>= ktr) (assumeK P t)
      (assumeK P (t >>= ktr)) false where
  HNormReduce_equal := assumeK_bind P t ktr

@[rocq_alias HNormReduce_bind_guaranteeK]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {A : Type a} {B : Type b} (ktr : A → itree E B) (P : Prop)
    (t : itree E A) :
    HNormReduce (fun t' : itree E A => t' >>= ktr) (guaranteeK P t)
      (guaranteeK P (t >>= ktr)) false where
  HNormReduce_equal := guaranteeK_bind P t ktr

@[rocq_alias HNormReduce_bind_unwrapUK]
instance (priority := default - 15) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type x} {A : Type a} {B : Type b} (ktr : A → itree E B)
    (x : Option X) (k : X → itree E A) :
    HNormReduce (fun t : itree E A => t >>= ktr) (unwrapUK x k)
      (unwrapUK x (fun y => k y >>= ktr)) false where
  HNormReduce_equal := unwrapUK_bind x k ktr

@[rocq_alias HNormReduce_bind_unwrapNK]
instance (priority := default - 15) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type x} {A : Type a} {B : Type b} (ktr : A → itree E B)
    (x : Option X) (k : X → itree E A) :
    HNormReduce (fun t : itree E A => t >>= ktr) (unwrapNK x k)
      (unwrapNK x (fun y => k y >>= ktr)) false where
  HNormReduce_equal := unwrapNK_bind x k ktr

@[rocq_alias HNormReduce_bind_RealUpdateK]
instance (priority := default - 5) {«Σ» : GRA.{g+1}} {A : Type a} {B : Type b}
    (ktr : A → itree (crisE.{g} «Σ») B)
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k : Unit → itree (crisE.{g} «Σ») A) :
    HNormReduce (fun t : itree (crisE.{g} «Σ») A => t >>= ktr)
      (RealUpdateK pp k) (RealUpdateK pp (fun x => k x >>= ktr)) false where
  HNormReduce_equal := RealUpdateK_bind pp k ktr

@[rocq_alias HNormReduce_bind_bind]
instance (priority := default - 30) {E : itreeS.iEvent.{e, ev}}
    {A : Type a} {B : Type b} {C : Type c}
    (ktr : B → itree E C) (t : itree E A) (k : A → itree E B) :
    HNormReduce (fun t' : itree E B => t' >>= ktr) (t >>= k)
      (t >>= fun x => k x >>= ktr) false where
  HNormReduce_equal := itreeS.bind_bind t k ktr

end BIND_INSTANCES

section FINISH_INSTANCES

/- `unit` is cumulative in Rocq, whereas its direct event-universe
representative in Lean is `PUnit`.  Canonicalizing the sole return value here
recovers the continuation shape produced by Rocq's `simpl` without exposing
that representation detail to the simulation tactics. -/
instance (priority := default - 10) hNormFinish_vis_eventUnit
    {E : itreeS.iEvent.{g+1, ev}} {R : Type r}
    (e : E EventUnit.{g}) (k : EventUnit.{g} → itree E R) :
    HNormFinish (Vis e k)
      (ITree.trigger EventUnit.{g} e >>= fun _ : EventUnit.{g} => k PUnit.unit) where
  HNormFinish_equal := by
    unfold ITree.trigger
    rw [itreeS.bind_vis]
    congr 1
    funext x
    rw [itreeS.bind_ret_l]

@[rocq_alias HNormFinish_vis]
instance (priority := default - 20) {E : itreeS.iEvent.{e, ev}} {X : Type e} {R : Type r}
    (e : E X) (k : X → itree E R) :
    HNormFinish (Vis e k) (ITree.trigger X e >>= k) where
  HNormFinish_equal := by
    unfold ITree.trigger
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]

@[rocq_alias HNormFinish_assumeK]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {R : Type r} (P : Prop) (t : itree E R) :
    HNormFinish (assumeK P t) (assume P ;;; t) where
  HNormFinish_equal := assumeK_assume P t

@[rocq_alias HNormFinish_guaranteeK]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {R : Type r} (P : Prop) (t : itree E R) :
    HNormFinish (guaranteeK P t) (guarantee P ;;; t) where
  HNormFinish_equal := guaranteeK_guarantee P t

@[rocq_alias HNormFinish_unwrapUK]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type x} {R : Type r} (x : Option X) (k : X → itree E R) :
    HNormFinish (unwrapUK x k) (unwrapU x >>= k) where
  HNormFinish_equal := unwrapUK_unwrapU x k

@[rocq_alias HNormFinish_unwrapNK]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type x} {R : Type r} (x : Option X) (k : X → itree E R) :
    HNormFinish (unwrapNK x k) (unwrapN x >>= k) where
  HNormFinish_equal := unwrapNK_unwrapN x k

@[rocq_alias HNormFinish_RealUpdateK]
instance (priority := default - 5) {«Σ» : GRA.{g+1}} {R : Type r}
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k : Unit → itree (crisE.{g} «Σ») R) :
    HNormFinish (RealUpdateK pp k) (RealUpdate pp >>= k) where
  HNormFinish_equal := RealUpdateK_RealUpdate pp k

end FINISH_INSTANCES

section EXPAND_INSTANCES

@[rocq_alias HNormExpand_trigger]
instance (priority := default - 10)
    {subE : itreeS.iEvent.{e, ev₁}} {E : itreeS.iEvent.{e, ev₂}}
    [subE -< E] {X : Type e} (e : subE X) :
    HNormExpand (trigger (E := subE) (F := E) X e : itree E X)
      (vis (E := subE) (F := E) e (fun x => Ret x)) where
  HNormExpand_equal := trigger_vis e

@[rocq_alias HNormExpand_fbody_trivial]
instance (priority := default - 10) {«Σ» : GRA.{g+1}} (a : Any.t.{g}) :
    HNormExpand
      (fbody_trivial ( «Σ» := «Σ» ) a)
      (vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (coreE.Choose Any.t.{g}) (fun x => Ret x)) where
  HNormExpand_equal := trigger_vis (coreE.Choose Any.t.{g})

@[rocq_alias HNormExpand_cput]
instance (priority := default - 10) {E : CRIS.iEvent.{g}} [pgE.{g} -< E]
    {T : Type g} (k : key) (v : T) :
    HNormExpand
      (cput (E := E) k v : itree E Unit)
      (vis (E := pgE.{g}) (F := E) (pgE.SPut k (Any.upcast v))
        (fun _ : EventUnit.{g} => Ret ())) where
  HNormExpand_equal := by
    unfold cput
    rw [← vis_trigger]

@[rocq_alias HNormExpand_assume]
instance (priority := default - 10) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    (P : Prop) :
    HNormExpand (assume (E := E) P : itree E Unit) (assumeK P (Ret ())) where
  HNormExpand_equal := assume_assumeK P

@[rocq_alias HNormExpand_guarantee]
instance (priority := default - 10) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    (P : Prop) :
    HNormExpand (guarantee (E := E) P : itree E Unit)
      (guaranteeK P (Ret ())) where
  HNormExpand_equal := guarantee_guaranteeK P

@[rocq_alias HNormExpand_unwrapU_Any]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type g} (x : X) :
    HNormExpand
      (unwrapU (E := E) (Any.downcast (Any.upcast x)) : itree E X)
      (Ret x) where
  HNormExpand_equal := by rw [Any.upcast_downcast]; rfl

@[rocq_alias HNormExpand_unwrapU_SAny]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type g} (x : X) :
    HNormExpand
      (unwrapU (E := E) (SAny.downcast (SAny.upcast x)) : itree E X)
      (Ret x) where
  HNormExpand_equal := by rw [SAny.upcast_downcast]; rfl

@[rocq_alias HNormExpand_unwrapU]
instance (priority := default - 20) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type x} (x : Option X) :
    HNormExpand (unwrapU (E := E) x : itree E X)
      (unwrapUK x (fun x => Ret x)) where
  HNormExpand_equal := unwrapU_unwrapUK x

@[rocq_alias HNormExpand_unwrapN_Any]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type g} (x : X) :
    HNormExpand
      (unwrapN (E := E) (Any.downcast (Any.upcast x)) : itree E X)
      (Ret x) where
  HNormExpand_equal := by rw [Any.upcast_downcast]; rfl

@[rocq_alias HNormExpand_unwrapN_SAny]
instance (priority := default - 5) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type g} (x : X) :
    HNormExpand
      (unwrapN (E := E) (SAny.downcast (SAny.upcast x)) : itree E X)
      (Ret x) where
  HNormExpand_equal := by rw [SAny.upcast_downcast]; rfl

@[rocq_alias HNormExpand_unwrapN]
instance (priority := default - 20) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {X : Type x} (x : Option X) :
    HNormExpand (unwrapN (E := E) x : itree E X)
      (unwrapNK x (fun x => Ret x)) where
  HNormExpand_equal := unwrapN_unwrapNK x

@[rocq_alias HNormExpand_RealUpdate]
instance (priority := default - 10) {«Σ» : GRA.{g+1}}
    (pp : iProp «Σ» → iProp «Σ» → Prop) :
    HNormExpand (RealUpdate pp)
      (RealUpdateK pp (fun x => Ret x)) where
  HNormExpand_equal := RealUpdate_RealUpdateK pp

/- The Rocq `s` phase unfolds these transparent abbreviations after a
`HoareCall (Some ...)` lookup.  Registering their direct trigger forms here
recovers that reduction without coupling the generic `HNorm` tactic to the
module layer. -/
instance (priority := default - 10) {«Σ» : GRA.{g+1}}
    (fsp : fspec_rel.{g} «Σ») :
    HNormExpand (SModTr.chooseFSpec fsp)
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (FSpec.{g} «Σ» fsp) (coreE.Choose (FSpec.{g} «Σ» fsp))) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}} :
    HNormExpand (SModTr.chooseAny («Σ» := «Σ»))
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (coreE.Choose Any.t.{g})) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}} :
    HNormExpand (SModTr.chooseNat («Σ» := «Σ»))
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} (coreE.Choose EventNat.{g})) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}} :
    HNormExpand (SModTr.takeAny («Σ» := «Σ»))
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (coreE.Take Any.t.{g})) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}}
    (P : iProp «Σ») :
    HNormExpand (SModTr.triggerGuarantee P)
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P) ;;;
       Ret ()) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}}
    (P : iProp «Σ») :
    HNormExpand (SModTr.triggerAssume P)
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P) ;;;
       Ret ()) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}}
    (fn : String) (varg : Any.t.{g}) :
    HNormExpand (SModTr.triggerCall («Σ» := «Σ») fn varg)
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call fn varg)) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}}
    (fn : String) (varg : Any.t.{g}) :
    HNormExpand (SModTr.triggerSpawn («Σ» := «Σ») fn varg)
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} (callE.Spawn fn varg)) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}} (tid : Nat) :
    HNormExpand (SModTr.triggerYield («Σ» := «Σ») tid)
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventUnit.{g} (callE.Yield tid)) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}} :
    HNormExpand (SModTr.triggerGetTid («Σ» := «Σ»))
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} callE.GetTid) where
  HNormExpand_equal := rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}}
    (fsp : fspec_rel.{g} «Σ») :
    HNormExpand (SModTr.takeFSpec fsp)
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
      (FSpec.{g} «Σ» fsp) (coreE.Take (FSpec.{g} «Σ» fsp))) where
  HNormExpand_equal := rfl

instance (priority := default + 10) {«Σ» : GRA.{g+1}}
    (fsp : fspec_rel.{g} «Σ») (fn : String) (varg : Any.t.{g}) :
    HNormExpand (SModTr.HoareCall («Σ» := «Σ») (some fsp) none fn varg)
      (PQ <- SModTr.chooseFSpec fsp ;;
       arg <- SModTr.chooseAny ;;
       SModTr.triggerGuarantee (PQ.Precond varg arg) ;;;
       ret <- SModTr.triggerCall fn arg ;;
       vret <- SModTr.takeAny ;;
       SModTr.triggerAssume (PQ.Postcond vret ret) ;;;
       Ret vret) where
  HNormExpand_equal := rfl

instance (priority := default - 5) {«Σ» : GRA.{g+1}}
    (fsp : fspec_rel.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    (fn : String) (varg : Any.t.{g}) :
    HNormExpand (SModTr.HoareCall ( «Σ» := «Σ» ) (fsp_some fsp) omsk fn varg)
      (let callSpec : fspec_rel.{g} «Σ» :=
          if SModTr.omask_check omsk
              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                Any.t.{g} (callE.Call fn varg))
          then fsp else fspec_to_rel fspec_trivial
       PQ <- SModTr.chooseFSpec callSpec ;;
       arg <- SModTr.chooseAny ;;
       SModTr.triggerGuarantee (PQ.Precond varg arg) ;;;
       ret <- SModTr.triggerCall fn arg ;;
       vret <- SModTr.takeAny ;;
       SModTr.triggerAssume (PQ.Postcond vret ret) ;;;
       Ret vret) where
  HNormExpand_equal := by unfold fsp_some; rfl

instance (priority := default - 10) {«Σ» : GRA.{g+1}}
    (fsp : fspec_rel.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    (fn : String) (varg : Any.t.{g}) :
    HNormExpand (SModTr.HoareCall ( «Σ» := «Σ» ) (some fsp) omsk fn varg)
      (let callSpec : fspec_rel.{g} «Σ» :=
          if SModTr.omask_check omsk
              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                Any.t.{g} (callE.Call fn varg))
          then fsp else fspec_to_rel fspec_trivial
       PQ <- SModTr.chooseFSpec callSpec ;;
       arg <- SModTr.chooseAny ;;
       SModTr.triggerGuarantee (PQ.Precond varg arg) ;;;
       ret <- SModTr.triggerCall fn arg ;;
       vret <- SModTr.takeAny ;;
       SModTr.triggerAssume (PQ.Postcond vret ret) ;;;
       Ret vret) where
  HNormExpand_equal := rfl

@[rocq_alias HNormExpand_HoareCall]
instance (priority := default - 10) {«Σ» : GRA.{g+1}}
    (omsk : Option (emask.{g} «Σ»)) (fn : String) (varg : Any.t.{g}) :
    HNormExpand
      (SModTr.HoareCall ( «Σ» := «Σ» ) none omsk fn varg)
      (vis (E := callE.{g}) (F := crisE.{g} «Σ»)
        (callE.Call fn varg) (fun x => Ret x)) where
  HNormExpand_equal := by
    unfold SModTr.HoareCall SModTr.triggerCall
    exact trigger_vis (callE.Call fn varg)

@[rocq_alias HNormExpand_cgetU]
instance (priority := default - 10) {E : CRIS.iEvent.{g}}
    [coreE.{g} -< E] [pgE.{g} -< E] {T : Type g} (k : key) :
    HNormExpand
      (cgetU (E := E) (T := T) k)
      (v <- trigger (E := pgE.{g}) (F := E) Any.t.{g} (pgE.SGet k) ;;
       unwrapU (E := E) (Any.downcast v)) where
  HNormExpand_equal := rfl

@[rocq_alias HNormExpand_cgetN]
instance (priority := default - 10) {E : CRIS.iEvent.{g}}
    [coreE.{g} -< E] [pgE.{g} -< E] {T : Type g} (k : key) :
    HNormExpand
      (cgetN (E := E) (T := T) k)
      (v <- trigger (E := pgE.{g}) (F := E) Any.t.{g} (pgE.SGet k) ;;
       unwrapN (E := E) (Any.downcast v)) where
  HNormExpand_equal := rfl

@[rocq_alias HNormExpand_cfunU]
instance (priority := default - 10) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {A R : Type g} (ft : fntyp_t A R) (body : A → itree E R)
    (varg : Any.t.{g}) :
    HNormExpand
      (cfunU (E := E) ft body varg)
      (arg <- unwrapU (E := E) (Any.downcast varg) ;;
       ret <- body arg ;;
       Ret (Any.upcast ret)) where
  HNormExpand_equal := rfl

@[rocq_alias HNormExpand_cfunN]
instance (priority := default - 10) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {A R : Type g} (ft : fntyp_t A R) (body : A → itree E R)
    (varg : Any.t.{g}) :
    HNormExpand
      (cfunN (E := E) ft body varg)
      (arg <- unwrapN (E := E) (Any.downcast varg) ;;
       ret <- body arg ;;
       Ret (Any.upcast ret)) where
  HNormExpand_equal := rfl

@[rocq_alias HNormExpand_ccallU]
instance (priority := default - 10) {E : CRIS.iEvent.{g}}
    [coreE.{g} -< E] [callE.{g} -< E] {A R : Type g}
    (fs : fnsig_t A R) (varg : A) :
    HNormExpand
      (ccallU (E := E) fs varg : itree E R)
      (vret <- trigger (E := callE.{g}) (F := E) Any.t.{g}
        (callE.Call (fn_name fs) (Any.upcast varg)) ;;
       unwrapU (E := E) (Any.downcast vret)) where
  HNormExpand_equal := rfl

@[rocq_alias HNormExpand_ccallN]
instance (priority := default - 10) {E : CRIS.iEvent.{g}}
    [coreE.{g} -< E] [callE.{g} -< E] {A R : Type g}
    (fs : fnsig_t A R) (varg : A) :
    HNormExpand
      (ccallN (E := E) fs varg : itree E R)
      (vret <- trigger (E := callE.{g}) (F := E) Any.t.{g}
        (callE.Call (fn_name fs) (Any.upcast varg)) ;;
       unwrapN (E := E) (Any.downcast vret)) where
  HNormExpand_equal := rfl

@[rocq_alias HNormExpand_triggerUB]
instance (priority := default - 10) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {A : Type a} :
    HNormExpand (triggerUB (E := E) (A := A))
      (unwrapUK (none : Option A) (fun x => Ret x)) where
  HNormExpand_equal := unwrapU_unwrapUK none

@[rocq_alias HNormExpand_triggerNB]
instance (priority := default - 10) {E : CRIS.iEvent.{g}} [coreE.{g} -< E]
    {A : Type a} :
    HNormExpand (triggerNB (E := E) (A := A))
      (unwrapNK (none : Option A) (fun x => Ret x)) where
  HNormExpand_equal := unwrapN_unwrapNK none

end EXPAND_INSTANCES

end
end CRIS
