/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.FSpec
public import CRIS.Modules.LMod
public import CRIS.ProofMode.HNormClasses
public import CRIS.IrisCompat.Std.PartialMap
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Module transformer (CRIS port)

Lean port of `theories/modules/ModTr.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete Iris.Discrete.CMRA BI Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

namespace ModTr

variable {«Σ» : GRA.{g+1}}

@[rocq_alias ModTr.put_res]
def put_res (mr : GRAUR «Σ») :
    Citree.{g} (lmodE.{g} (GRAUR «Σ»)) EventUnit.{g} :=
  st <- trigger (E := lstateE.{g} (GRAUR «Σ»))
    (F := lmodE.{g} (GRAUR «Σ»)) (lstateT.{g} (GRAUR «Σ»)) sGet ;;
  trigger (E := lstateE.{g} (GRAUR «Σ»))
    (F := lmodE.{g} (GRAUR «Σ»)) EventUnit.{g} (sPut (st.1, mr))

@[rocq_alias ModTr.get_res]
def get_res {R : Type r}
    (k : GRAUR «Σ» → itree (lmodE.{g} (GRAUR «Σ»)) R) :
    itreeV (lmodE.{g} (GRAUR «Σ»)) R :=
  itreeV_vis
    (subevent (E := lstateE.{g} (GRAUR «Σ»))
      (F := lmodE.{g} (GRAUR «Σ»)) (lstateT.{g} (GRAUR «Σ»)) sGet)
    (fun st : lstateT.{g} (GRAUR «Σ») => k st.2)

@[rocq_alias ModTr.put_kv]
def put_kv (k : key) (v : Any.t.{g}) :
    itreeV (lmodE.{g} (GRAUR «Σ»)) EventUnit.{g} :=
  itreeV_vis
    (subevent (E := lstateE.{g} (GRAUR «Σ»))
      (F := lmodE.{g} (GRAUR «Σ»)) (lstateT.{g} (GRAUR «Σ»)) sGet)
    (fun st : lstateT.{g} (GRAUR «Σ») =>
      trigger (E := lstateE.{g} (GRAUR «Σ»))
        (F := lmodE.{g} (GRAUR «Σ»)) EventUnit.{g}
        (sPut (PartialMap.insert st.1 k (some v), st.2)))

@[rocq_alias ModTr.get_kv]
def get_kv (k : key) : itreeV (lmodE.{g} (GRAUR «Σ»)) Any.t.{g} :=
  itreeV_vis
    (subevent (E := lstateE.{g} (GRAUR «Σ»))
      (F := lmodE.{g} (GRAUR «Σ»)) (lstateT.{g} (GRAUR «Σ»)) sGet)
    (fun st : lstateT.{g} (GRAUR «Σ») =>
      let default : Any.t.{g} :=
        Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())
      let v :=
        match PartialMap.get? st.1 k with
        | some (some v) => v
        | _ => default
      Ret (E := lmodE.{g} (GRAUR «Σ»)) (R := Any.t.{g}) v)

@[rocq_alias ModTr.handle_pgE]
def handle_pgE : pgE.{g} ~> itreeV (lmodE.{g} (GRAUR «Σ»)) :=
  fun _ e =>
    match e with
    | pgE.SPut k v => put_kv k v
    | pgE.SGet k => get_kv k

@[rocq_alias ModTr.handle_Assume]
def handle_Assume (P : iProp «Σ») :
    itreeV (lmodE.{g} (GRAUR «Σ»)) EventUnit.{g} :=
  get_res (fun mr =>
    mr' <- trigger (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»))
      (EventResource.{g} «Σ») (coreE.Take (EventResource.{g} «Σ»)) ;;
    assume (E := lmodE.{g} (GRAUR «Σ»))
      (✓ mr' ∧
        ((Own mr' : iProp «Σ») ⊢ iprop(|==> (P ∗ Own mr)))) ;;;
    put_res mr')

@[rocq_alias ModTr.handle_AssumeRes]
def handle_AssumeRes (r : GRAUR «Σ») :
    itreeV (lmodE.{g} (GRAUR «Σ»)) EventUnit.{g} :=
  get_res (fun mr =>
    assume (E := lmodE.{g} (GRAUR «Σ»)) (✓ (r • mr)) ;;;
    put_res (r • mr))

@[rocq_alias ModTr.handle_Guarantee]
def handle_Guarantee (P : iProp «Σ») :
    itreeV (lmodE.{g} (GRAUR «Σ»)) EventUnit.{g} :=
  get_res (fun mr =>
    mr' <- trigger (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»))
      (EventResource.{g} «Σ») (coreE.Choose (EventResource.{g} «Σ»)) ;;
    guarantee (E := lmodE.{g} (GRAUR «Σ»))
      (✓ mr' ∧
        ((Own mr : iProp «Σ») ⊢ iprop(|==> (P ∗ Own mr')))) ;;;
    put_res mr')

@[rocq_alias ModTr.handle_agE]
def handle_agE : agE.{g} «Σ» ~> itreeV (lmodE.{g} (GRAUR «Σ»)) :=
  fun _ e =>
    match e with
    | agE.Assume P => handle_Assume P
    | agE.AssumeRes r => handle_AssumeRes r
    | agE.Guarantee P => handle_Guarantee P

@[rocq_alias ModTr.handle_crisE]
def handle_crisE : crisE.{g} «Σ» ~> itreeV (lmodE.{g} (GRAUR «Σ»)) :=
  fun _ e =>
    match e with
    | sum1.inl1 ag => handle_agE _ ag
    | sum1.inr1 (sum1.inl1 c) =>
        itreeV_vis (subevent (E := callE.{g})
          (F := lmodE.{g} (GRAUR «Σ»)) _ c)
          (fun r => Ret r)
    | sum1.inr1 (sum1.inr1 (sum1.inl1 pg)) => handle_pgE _ pg
    | sum1.inr1 (sum1.inr1 (sum1.inr1 c)) =>
        itreeV_vis (subevent (E := coreE.{g})
          (F := lmodE.{g} (GRAUR «Σ»)) _ c)
          (fun r => Ret r)

@[rocq_alias ModTr.trans]
def trans (R : Type r) (itr : itree (crisE.{g} «Σ») R) :
    itree (lmodE.{g} (GRAUR «Σ»)) R :=
  interpV handle_crisE R itr

@[rocq_alias ModTr.trans_fnsem]
def trans_fnsem (f : Any.t.{g} → itree (crisE.{g} «Σ») Any.t.{g}) :
    Any.t.{g} → itree (lmodE.{g} (GRAUR «Σ»)) Any.t.{g} :=
  fun x => trans _ (f x)

end ModTr

namespace Red

open ModTr

variable {«Σ» : GRA.{g+1}}

private theorem forward_vis {E : CRIS.iEvent.{g}} [E -< lmodE.{g} (GRAUR «Σ»)]
    {R : Type (g+1)} (ev : E R) :
    itreeV_itree
      (itreeV_vis (subevent (E := E) (F := lmodE.{g} (GRAUR «Σ»)) R ev)
        (fun r => Ret (E := lmodE.{g} (GRAUR «Σ»)) r)) =
      trigger (E := E) (F := lmodE.{g} (GRAUR «Σ»)) R ev := by
  unfold itreeV_itree itreeS.trigger
  simp [ITree.trigger, itreeS.bind_ret_r]

@[rocq_alias Red.bind]
theorem bind {R : Type r} {S : Type s} (itr : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S) :
    trans S (ITree.bind itr k) =
      ITree.bind (trans R itr) (fun st => trans S (k st)) := by
  unfold ModTr.trans
  rw [interpV_bind]

@[rocq_alias Red.tau]
theorem tau {R : Type r} (t : itree (crisE.{g} «Σ») R) :
    trans R (Tau t) = Tau (trans R t) := by
  unfold ModTr.trans
  rw [interpV_tau]

@[rocq_alias Red.ret]
theorem ret {R : Type r} (t : R) :
    trans R (Ret (E := crisE.{g} «Σ») t) = Ret (E := lmodE.{g} (GRAUR «Σ»)) t := by
  unfold ModTr.trans
  rw [interpV_ret]

@[rocq_alias Red.call]
theorem call {R : Type (g+1)} (c : callE.{g} R) :
    trans R (trigger (E := callE.{g}) (F := crisE.{g} «Σ») R c) =
      trigger (E := callE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) R c := by
  unfold ModTr.trans
  unfold itreeS.trigger
  rw [interpV_trigger]
  rw [subevent_call_cris_eq]
  unfold ModTr.handle_crisE
  exact forward_vis c

@[rocq_alias Red.spawn]
theorem spawn (fn : String) (arg : Any.t.{g}) :
    trans EventNat.{g}
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ») EventNat.{g}
        (callE.Spawn fn arg)) =
      trigger (E := callE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) EventNat.{g}
        (callE.Spawn fn arg) := by
  exact call (R := EventNat.{g}) (callE.Spawn fn arg)

@[rocq_alias Red.yield]
theorem yield (tid : Nat) :
    trans EventUnit.{g}
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ») EventUnit.{g}
        (callE.Yield tid)) =
      trigger (E := callE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) EventUnit.{g}
        (callE.Yield tid) := by
  exact call (R := EventUnit.{g}) (callE.Yield tid)

@[rocq_alias Red.pg]
theorem pg {R : Type (g+1)} (i : pgE.{g} R) :
    trans R (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») R i) =
      itreeV_itree (handle_pgE R i) := by
  unfold ModTr.trans
  unfold itreeS.trigger
  rw [interpV_trigger]
  rw [subevent_pg_cris_eq]
  rfl

@[rocq_alias Red.core]
theorem core {R : Type (g+1)} (i : coreE.{g} R) :
    trans R (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») R i) =
      trigger (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) R i := by
  unfold ModTr.trans
  unfold itreeS.trigger
  rw [interpV_trigger]
  rw [subevent_core_cris_eq]
  unfold ModTr.handle_crisE
  exact forward_vis i

@[rocq_alias Red.assumeK]
theorem assumeK {R : Type r} (P : Prop) (itr : itree (crisE.{g} «Σ») R) :
    trans R (CRIS.assumeK P itr) =
      CRIS.assumeK (E := lmodE.{g} (GRAUR «Σ»)) P (trans R itr) := by
  unfold CRIS.assumeK itreeS.vis
  rw [subevent_core_cris_eq]
  unfold ModTr.trans
  rw [interpV_vis]
  simp only [ModTr.handle_crisE, itreeV_itree, itreeS.bind_ret_r]
  exact bind_trigger_vis _ _

@[rocq_alias Red.guaranteeK]
theorem guaranteeK {R : Type r} (P : Prop) (itr : itree (crisE.{g} «Σ») R) :
    trans R (CRIS.guaranteeK P itr) =
      CRIS.guaranteeK (E := lmodE.{g} (GRAUR «Σ»)) P (trans R itr) := by
  unfold CRIS.guaranteeK itreeS.vis
  rw [subevent_core_cris_eq]
  unfold ModTr.trans
  rw [interpV_vis]
  simp only [ModTr.handle_crisE, itreeV_itree, itreeS.bind_ret_r]
  exact bind_trigger_vis _ _

@[rocq_alias Red.triggerUB]
theorem triggerUB {R : Type r} :
    trans R (triggerUB (E := crisE.{g} «Σ») (A := R)) =
      triggerUB (E := lmodE.{g} (GRAUR «Σ»)) (A := R) := by
  unfold CRIS.triggerUB CRIS.unwrapU impossibleU
  rw [bind]
  rw [core]
  apply congrArg (fun k => ITree.bind
    (trigger (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) (EventProp.{g} False)
      (coreE.Take (EventProp.{g} False))) k)
  funext h
  exact False.elim h.down.down

@[rocq_alias Red.triggerNB]
theorem triggerNB {R : Type r} :
    trans R (triggerNB (E := crisE.{g} «Σ») (A := R)) =
      triggerNB (E := lmodE.{g} (GRAUR «Σ»)) (A := R) := by
  unfold CRIS.triggerNB CRIS.unwrapN impossibleN
  rw [bind]
  rw [core]
  apply congrArg (fun k => ITree.bind
    (trigger (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) (EventProp.{g} False)
      (coreE.Choose (EventProp.{g} False))) k)
  funext h
  exact False.elim h.down.down

@[rocq_alias Red.unwrapU]
theorem unwrapU {R : Type r} (i : Option R) :
    trans R (unwrapU (E := crisE.{g} «Σ») i) =
      unwrapU (E := lmodE.{g} (GRAUR «Σ»)) i := by
  cases i with
  | none =>
      change trans R (CRIS.triggerUB (E := crisE.{g} «Σ») (A := R)) =
        CRIS.triggerUB (E := lmodE.{g} (GRAUR «Σ»)) (A := R)
      exact triggerUB
  | some x =>
      unfold CRIS.unwrapU
      exact ret x

@[rocq_alias Red.unwrapN]
theorem unwrapN {R : Type r} (i : Option R) :
    trans R (unwrapN (E := crisE.{g} «Σ») i) =
      unwrapN (E := lmodE.{g} (GRAUR «Σ»)) i := by
  cases i with
  | none =>
      change trans R (CRIS.triggerNB (E := crisE.{g} «Σ») (A := R)) =
        CRIS.triggerNB (E := lmodE.{g} (GRAUR «Σ»)) (A := R)
      exact triggerNB
  | some x =>
      unfold CRIS.unwrapN
      exact ret x

@[rocq_alias Red.Assume]
theorem Assume (P : iProp «Σ») :
    trans EventUnit.{g}
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») EventUnit.{g}
        (agE.Assume P)) =
      itreeV_itree (handle_Assume P) := by
  unfold ModTr.trans
  unfold itreeS.trigger
  rw [interpV_trigger]
  rw [subevent_ag_cris_eq]
  rfl

@[rocq_alias Red.AssumeRes]
theorem AssumeRes (r : GRAUR «Σ») :
    trans EventUnit.{g}
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») EventUnit.{g}
        (agE.AssumeRes r)) =
      itreeV_itree (handle_AssumeRes r) := by
  unfold ModTr.trans
  unfold itreeS.trigger
  rw [interpV_trigger]
  rw [subevent_ag_cris_eq]
  rfl

@[rocq_alias Red.Guarantee]
theorem Guarantee (P : iProp «Σ») :
    trans EventUnit.{g}
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») EventUnit.{g}
        (agE.Guarantee P)) =
      itreeV_itree (handle_Guarantee P) := by
  unfold ModTr.trans
  unfold itreeS.trigger
  rw [interpV_trigger]
  rw [subevent_ag_cris_eq]
  rfl

@[rocq_alias Red.ext]
theorem ext {R : Type r} (itr0 itr1 : itree (crisE.{g} «Σ») R)
    (EQ : itr0 = itr1) :
    trans R itr0 = trans R itr1 := by
  subst EQ
  rfl

end Red

section INSTANCES

variable {«Σ» : GRA.{g+1}}

@[rocq_alias HNormContext_ModTr_trans]
instance {R : Type r} (itr : itree (crisE.{g} «Σ») R) :
    HNormContext
      (ModTr.trans R itr)
      (fun itr' => ModTr.trans R itr') itr where
  HNormContext_equal := rfl

@[rocq_alias HNormReduce_ModTr_ret]
instance (priority := default - 10) {R : Type r} (x : R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (Ret x) (Ret x) false where
  HNormReduce_equal := Red.ret x

@[rocq_alias HNormReduce_ModTr_tau]
instance (priority := default - 10) {R : Type r} (t : itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (Tau t) (Tau (ModTr.trans R t)) false where
  HNormReduce_equal := Red.tau t

@[rocq_alias HNormReduce_ModTr_assumeK]
instance (priority := default - 5) {R : Type r} (P : Prop)
    (t : itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (assumeK P t)
      (assumeK (E := lmodE.{g} (GRAUR «Σ»)) P (ModTr.trans R t)) false where
  HNormReduce_equal := Red.assumeK P t

@[rocq_alias HNormReduce_ModTr_guaranteeK]
instance (priority := default - 5) {R : Type r} (P : Prop)
    (t : itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (guaranteeK P t)
      (guaranteeK (E := lmodE.{g} (GRAUR «Σ»)) P (ModTr.trans R t)) false where
  HNormReduce_equal := Red.guaranteeK P t

@[rocq_alias HNormReduce_ModTr_vis_Assume]
instance (priority := default - 10) {R : Type r} (P : iProp «Σ»)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») (agE.Assume P) k)
      (x <- itreeV_itree (ModTr.handle_Assume P) ;;
       ModTr.trans R (k x)) true where
  HNormReduce_equal := by
    rw [vis_trigger, Red.bind, Red.Assume]

@[rocq_alias HNormReduce_ModTr_vis_Take]
instance (priority := default - 10) {R : Type r} {X : Type (g+1)}
    (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (vis (E := coreE.{g}) (F := crisE.{g} «Σ») (coreE.Take X) k)
      (vis (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»))
        (coreE.Take X) (fun x => ModTr.trans R (k x))) false where
  HNormReduce_equal := by
    rw [vis_trigger, Red.bind, Red.core, ← vis_trigger]

@[rocq_alias HNormReduce_ModTr_vis_agE]
instance (priority := default - 20) {X : Type (g+1)} {R : Type r}
    (e : agE.{g} «Σ» X) (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») e k)
      (x <- itreeV_itree (ModTr.handle_agE X e) ;;
       ModTr.trans R (k x)) true where
  HNormReduce_equal := by
    unfold ModTr.trans itreeS.vis
    rw [interpV_vis, subevent_ag_cris_eq]
    rfl

@[rocq_alias HNormReduce_ModTr_vis_callE]
instance (priority := default - 10) {X : Type (g+1)} {R : Type r}
    (e : callE.{g} X) (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (vis (E := callE.{g}) (F := crisE.{g} «Σ») e k)
      (vis (E := callE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) e
        (fun x => ModTr.trans R (k x))) false where
  HNormReduce_equal := by
    rw [vis_trigger, Red.bind, Red.call, ← vis_trigger]

@[rocq_alias HNormReduce_ModTr_vis_SPut]
instance (priority := default - 5) {R : Type r} (key0 : key) (value : Any.t.{g})
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (vis (E := pgE.{g}) (F := crisE.{g} «Σ») (pgE.SPut key0 value) k)
      (x <- itreeV_itree (ModTr.put_kv key0 value) ;;
       ModTr.trans R (k x)) true where
  HNormReduce_equal := by
    rw [vis_trigger, Red.bind, Red.pg]
    rfl

@[rocq_alias HNormReduce_ModTr_vis_SGet]
instance (priority := default - 10) {R : Type r} (key0 : key)
    (k : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (vis (E := pgE.{g}) (F := crisE.{g} «Σ») (pgE.SGet key0) k)
      (x <- itreeV_itree (ModTr.get_kv key0) ;;
       ModTr.trans R (k x)) true where
  HNormReduce_equal := by
    rw [vis_trigger, Red.bind, Red.pg]
    rfl

@[rocq_alias HNormReduce_ModTr_vis_coreE]
instance (priority := default - 20) {X : Type (g+1)} {R : Type r}
    (e : coreE.{g} X) (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (vis (E := coreE.{g}) (F := crisE.{g} «Σ») e k)
      (vis (E := coreE.{g}) (F := lmodE.{g} (GRAUR «Σ»)) e
        (fun x => ModTr.trans R (k x))) false where
  HNormReduce_equal := by
    rw [vis_trigger, Red.bind, Red.core, ← vis_trigger]

@[rocq_alias HNormReduce_ModTr_bind]
instance (priority := default - 30) {A : Type a} {R : Type r}
    (t : itree (crisE.{g} «Σ») A)
    (k : A → itree (crisE.{g} «Σ») R) :
    HNormReduce
      (fun itr : itree (crisE.{g} «Σ») R => ModTr.trans R itr)
      (t >>= k)
      (x <- ModTr.trans A t ;;
       ModTr.trans R (k x)) false where
  HNormReduce_equal := Red.bind t k

end INSTANCES

end

end CRIS
