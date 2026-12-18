/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import itreeS.ITree
public import CRIS.Lib.Coqlib
public import CRIS.Lib.AList
public import CRIS.Lib.Any
public import CRIS.IrisSystem.Own
public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.Decidable
public import CRIS.IrisCompat.Std.Countable
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std

/-! # CRIS event signatures

Lean port of `theories/common/Events.v`.

The monomorphic Coq baseline exposes one CRIS event universe with direct event
payloads. Lean keeps a single public level `g`; internally event result indices
live in `Type (g+1)` so values such as `Any.t.{g}` are direct payloads rather
than finite-yield `ULift` wrappers.
-/

/-- CRIS event families at one public CRIS level. -/
abbrev iEvent.{g} := Type (g+1) → Type (g+2)

/-- CRIS interaction trees over an event family. -/
abbrev Citree.{g} (E : iEvent.{g}) (R : Type (g+1)) := itree E R

/-! Lean universe representatives for small Coq payloads.  These are not
finite-yield compatibility morphisms; they only put lower-universe payloads into
the single event index universe that also contains `Any.t.{g}`. -/

abbrev EventUnit.{g} : Type (g+1) := PUnit.{g+2}
abbrev EventEmpty.{g} : Type (g+1) := PEmpty.{g+2}
abbrev EventNat.{g} : Type (g+1) := ULift.{g+1,0} Nat
abbrev EventProp.{g} (P : Prop) : Type (g+1) := ULift.{g+1,0} (PLift P)
abbrev EventResource.{g} («Σ» : GRA.{g+1}) : Type (g+1) :=
  GRAUR «Σ»

/-! ## Event families -/

/-- Core events: angelic/demonic choice and observable IO. -/
@[rocq_alias coreE]
inductive coreE.{g} : iEvent.{g} where
  | Choose (X : Type (g+1)) : coreE X
  | Take (X : Type (g+1)) : coreE X
  | IO {O I : Type (g+1)} (fn : String) (args : O) : coreE I

/-- A state key identifies a field in a module scope. -/
@[rocq_alias key]
structure key where
  scope : String
  field : String

@[rocq_alias sf]
def sf (s f : String) : key := ⟨s, f⟩

@[rocq_alias scope]
abbrev scope (k : key) : String := k.scope

@[rocq_alias key_eq_dec]
instance key_eq_dec : DecidableEq key
  | ⟨s, f⟩, ⟨s', f'⟩ => decidable_of_iff (s = s' ∧ f = f') (by simp)

@[rocq_alias key_countable]
instance key_countable : Iris.Std.Countable key :=
  Iris.Std.inj_countable' (fun k => (k.scope, k.field))
    (fun p => sf p.1 p.2) (by intro k; rfl)

/-- Preserve the ordering of keys in Lean's finite maps. -/
def key_encode (k : key) : List String := [k.scope, k.field]

theorem key_encode_inj : ∀ {a b : key}, key_encode a = key_encode b → a = b
  | ⟨_, _⟩, ⟨_, _⟩, h => by simpa [key_encode] using h

instance instOrdKey : Ord key where
  compare a b := compare (key_encode a) (key_encode b)

instance instTransOrdKey : Std.TransOrd key where
  eq_swap {a b} := by
    show compare (key_encode a) (key_encode b) =
         (compare (key_encode b) (key_encode a)).swap
    exact (inferInstance : Std.TransOrd (List String)).eq_swap
  isLE_trans {a b c} := by
    show (compare (key_encode a) (key_encode b)).isLE = true →
         (compare (key_encode b) (key_encode c)).isLE = true →
         (compare (key_encode a) (key_encode c)).isLE = true
    exact (inferInstance : Std.TransOrd (List String)).isLE_trans

instance instLawfulEqOrdKey : Std.LawfulEqOrd key where
  eq_of_compare {a b} h := by
    have h' := (inferInstance : Std.LawfulEqOrd (List String)).eq_of_compare
        (a := key_encode a) (b := key_encode b) h
    exact key_encode_inj h'
  compare_self {a} := by
    show compare (key_encode a) (key_encode a) = .eq
    exact (inferInstance : Std.LawfulEqOrd (List String)).compare_self

/-- Local-module state.  The first component stores program fields; the second
component is the module-specific auxiliary state. -/
@[rocq_alias lstateT]
abbrev lstateT.{g} («Σ» : Type (g+1)) : Type (g+1) :=
  GMap key (Option (Any.t.{g})) × «Σ»

@[rocq_alias lstateE]
inductive lstateE.{g} («Σ» : Type (g+1)) : iEvent.{g} where
  | SUpdate {V : Type (g+1)} (run : lstateT.{g} «Σ» → lstateT.{g} «Σ» × V) : lstateE «Σ» V

@[rocq_alias sPut]
def sPut {«Σ» : Type (g+1)} (x : lstateT.{g} «Σ») : lstateE.{g} «Σ» EventUnit.{g} :=
  lstateE.SUpdate (fun _ => (x, PUnit.unit))

@[rocq_alias sGet]
def sGet {«Σ» : Type (g+1)} : lstateE.{g} «Σ» (lstateT.{g} «Σ») :=
  lstateE.SUpdate (fun x => (x, x))

@[rocq_alias callE]
inductive callE.{g} : iEvent.{g} where
  | Call (fn : String) (args : Any.t.{g}) : callE Any.t.{g}
  | Spawn (fn : String) (args : Any.t.{g}) : callE EventNat.{g}
  | Yield (tid : Nat) : callE EventUnit.{g}
  | GetTid : callE EventNat.{g}

namespace callE

end callE

/-- Local-module event signature: calls, state updates, and core events. -/
@[rocq_alias lmodE]
abbrev lmodE.{g} («Σ» : Type (g+1)) : iEvent.{g} :=
  callE.{g} +' lstateE.{g} «Σ» +' coreE.{g}

@[rocq_alias pgE]
inductive pgE.{g} : iEvent.{g} where
  | SPut (k : key) (v : Any.t.{g}) : pgE EventUnit.{g}
  | SGet (k : key) : pgE Any.t.{g}

@[rocq_alias agE]
inductive agE.{g} («Σ» : GRA.{g+1}) : iEvent.{g} where
  | Assume (P : iProp «Σ») : agE «Σ» EventUnit.{g}
  | AssumeRes (r : GRAUR «Σ») : agE «Σ» EventUnit.{g}
  | Guarantee (P : iProp «Σ») : agE «Σ» EventUnit.{g}

/-- High-level CRIS event signature. -/
@[rocq_alias crisE]
abbrev crisE.{g} («Σ» : GRA.{g+1}) : iEvent.{g} :=
  agE.{g} «Σ» +' callE.{g} +' pgE.{g} +' coreE.{g}

/- Rocq makes `ReSum` transparent to typeclass search in `HNorm.v`.  Lean
keeps synthesized instance arguments opaque while resolving nested classes,
so expose the four canonical `crisE` embeddings directly.  Their functions
are definitionally the same injections selected by the generic `Subevent`
instances. -/
@[reducible] instance (priority := high) subevent_ag_cris.{g}
    {«Σ» : GRA.{g+1}} : agE.{g} «Σ» -< crisE.{g} «Σ» where
  subevent := fun _ ev => sum1.inl1 ev

@[reducible] instance (priority := high) subevent_call_cris.{g}
    {«Σ» : GRA.{g+1}} : callE.{g} -< crisE.{g} «Σ» where
  subevent := fun _ ev => sum1.inr1 (sum1.inl1 ev)

@[reducible] instance (priority := high) subevent_pg_cris.{g}
    {«Σ» : GRA.{g+1}} : pgE.{g} -< crisE.{g} «Σ» where
  subevent := fun _ ev => sum1.inr1 (sum1.inr1 (sum1.inl1 ev))

@[reducible] instance (priority := high) subevent_core_cris.{g}
    {«Σ» : GRA.{g+1}} : coreE.{g} -< crisE.{g} «Σ» where
  subevent := fun _ ev => sum1.inr1 (sum1.inr1 (sum1.inr1 ev))

theorem subevent_ag_cris_eq.{g} {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    (ev : agE.{g} «Σ» X) :
    subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev =
      sum1.inl1 ev :=
  rfl

theorem subevent_call_cris_eq.{g} {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    (ev : callE.{g} X) :
    subevent (E := callE.{g}) (F := crisE.{g} «Σ») X ev =
      sum1.inr1 (sum1.inl1 ev) :=
  rfl

theorem subevent_call_mask_call_eq.{g} (fn : String) (arg : Any.t.{g}) :
    subevent (E := callE.{g}) (F := pgE.{g} +' callE.{g})
      Any.t.{g} (callE.Call.{g} fn arg) =
      (sum1.inr1 (callE.Call.{g} fn arg) :
        (pgE.{g} +' callE.{g}) Any.t.{g}) := rfl

theorem subevent_call_mask_spawn_eq.{g} (fn : String) (arg : Any.t.{g}) :
    subevent (E := callE.{g}) (F := pgE.{g} +' callE.{g})
      EventNat.{g} (callE.Spawn.{g} fn arg) =
      (sum1.inr1 (callE.Spawn.{g} fn arg) :
        (pgE.{g} +' callE.{g}) EventNat.{g}) := rfl

theorem subevent_pg_cris_eq.{g} {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    (ev : pgE.{g} X) :
    subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev =
      sum1.inr1 (sum1.inr1 (sum1.inl1 ev)) :=
  rfl

theorem subevent_core_cris_eq.{g} {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    (ev : coreE.{g} X) :
    subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev =
      sum1.inr1 (sum1.inr1 (sum1.inr1 ev)) :=
  rfl

section WRAP

variable {E : iEvent.{g}} [coreE.{g} -< E]

def impossibleU {A : Type r} : itree E A :=
  ITree.bind
    (trigger (E := coreE.{g}) (F := E) (EventProp.{g} False)
      (coreE.Take (EventProp.{g} False)))
    (fun h : EventProp.{g} False => False.elim h.down.down)

def impossibleN {A : Type r} : itree E A :=
  ITree.bind
    (trigger (E := coreE.{g}) (F := E) (EventProp.{g} False)
      (coreE.Choose (EventProp.{g} False)))
    (fun h : EventProp.{g} False => False.elim h.down.down)

theorem impossibleU_bind {A : Type r} {B : Type s} (k : A → itree E B) :
    ITree.bind (impossibleU (E := E) (A := A)) k = impossibleU (E := E) (A := B) := by
  unfold impossibleU
  rw [itreeS.bind_bind]
  apply congrArg (fun f => ITree.bind
    (trigger (E := coreE.{g}) (F := E) (EventProp.{g} False)
      (coreE.Take (EventProp.{g} False))) f)
  funext h
  exact False.elim h.down.down

theorem impossibleN_bind {A : Type r} {B : Type s} (k : A → itree E B) :
    ITree.bind (impossibleN (E := E) (A := A)) k = impossibleN (E := E) (A := B) := by
  unfold impossibleN
  rw [itreeS.bind_bind]
  apply congrArg (fun f => ITree.bind
    (trigger (E := coreE.{g}) (F := E) (EventProp.{g} False)
      (coreE.Choose (EventProp.{g} False))) f)
  funext h
  exact False.elim h.down.down

@[rocq_alias assumeK]
def assumeK {R : Type r} (P : Prop) (itr : itree E R) : itree E R :=
  vis (E := coreE.{g}) (F := E) (coreE.Take (EventProp.{g} P)) (fun _ => itr)

@[rocq_alias guaranteeK]
def guaranteeK {R : Type r} (P : Prop) (itr : itree E R) : itree E R :=
  vis (E := coreE.{g}) (F := E) (coreE.Choose (EventProp.{g} P)) (fun _ => itr)

@[rocq_alias assume]
def assume (P : Prop) : itree E Unit :=
  ITree.bind
    (trigger (E := coreE.{g}) (F := E) (EventProp.{g} P) (coreE.Take (EventProp.{g} P)))
    (fun _ : EventProp.{g} P => Ret ())

@[rocq_alias guarantee]
def guarantee (P : Prop) : itree E Unit :=
  ITree.bind
    (trigger (E := coreE.{g}) (F := E) (EventProp.{g} P) (coreE.Choose (EventProp.{g} P)))
    (fun _ : EventProp.{g} P => Ret ())

@[rocq_alias unwrapUK]
def unwrapUK {X : Type u} {R : Type r} (x : Option X) (ktr : X → itree E R) :
    itree E R :=
  match x with
  | some x => ktr x
  | none => impossibleU

@[rocq_alias unwrapNK]
def unwrapNK {X : Type u} {R : Type r} (x : Option X) (ktr : X → itree E R) :
    itree E R :=
  match x with
  | some x => ktr x
  | none => impossibleN

@[rocq_alias unwrapU]
def unwrapU {X : Type u} (x : Option X) : itree E X :=
  match x with
  | some x => Ret x
  | none => impossibleU

@[rocq_alias unwrapN]
def unwrapN {X : Type u} (x : Option X) : itree E X :=
  match x with
  | some x => Ret x
  | none => impossibleN

@[rocq_alias triggerUB]
def triggerUB {A : Type r} : itree E A := unwrapU (E := E) (none : Option A)

@[rocq_alias triggerNB]
def triggerNB {A : Type r} : itree E A := unwrapN (E := E) (none : Option A)

@[rocq_alias unleftU]
def unleftU {X : Type u} {Y : Type v} (xy : X ⊕ Y) : itree E X :=
  match xy with
  | Sum.inl x => Ret x
  | Sum.inr _ => triggerUB

@[rocq_alias unleftN]
def unleftN {X : Type u} {Y : Type v} (xy : X ⊕ Y) : itree E X :=
  match xy with
  | Sum.inl x => Ret x
  | Sum.inr _ => triggerNB

@[rocq_alias unrightU]
def unrightU {X : Type u} {Y : Type v} (xy : X ⊕ Y) : itree E Y :=
  match xy with
  | Sum.inl _ => triggerUB
  | Sum.inr y => Ret y

@[rocq_alias unrightN]
def unrightN {X : Type u} {Y : Type v} (xy : X ⊕ Y) : itree E Y :=
  match xy with
  | Sum.inl _ => triggerNB
  | Sum.inr y => Ret y

@[rocq_alias assume_assumeK]
theorem assume_assumeK (P : Prop) :
    assume (E := E) P =
      assumeK (E := E) (R := Unit) P (Ret ()) := by
  unfold assume assumeK itreeS.trigger ITree.trigger vis
  rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]

@[rocq_alias assumeK_assume]
theorem assumeK_assume {R : Type r} (P : Prop) (itr : itree E R) :
    assumeK P itr = ITree.bind (assume P) (fun _ : Unit => itr) := by
  unfold assumeK assume itreeS.trigger ITree.trigger vis
  rw [itreeS.bind_vis]
  rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]

@[rocq_alias assumeK_bind]
theorem assumeK_bind {U : Type u} {T : Type v} (P : Prop)
    (k1 : itree E U) (k2 : U → itree E T) :
    ITree.bind (assumeK P k1) k2 = assumeK P (ITree.bind k1 k2) := by
  unfold assumeK vis
  rw [itreeS.bind_vis]

@[rocq_alias guarantee_guaranteeK]
theorem guarantee_guaranteeK (P : Prop) :
    guarantee (E := E) P =
      guaranteeK (E := E) (R := Unit) P (Ret ()) := by
  unfold guarantee guaranteeK itreeS.trigger ITree.trigger vis
  rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]

@[rocq_alias guaranteeK_guarantee]
theorem guaranteeK_guarantee {R : Type r} (P : Prop) (k : itree E R) :
    guaranteeK P k = ITree.bind (guarantee P) (fun _ : Unit => k) := by
  unfold guaranteeK guarantee itreeS.trigger ITree.trigger vis
  rw [itreeS.bind_vis]
  rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]

@[rocq_alias guaranteeK_bind]
theorem guaranteeK_bind {U : Type u} {T : Type v} (P : Prop)
    (k1 : itree E U) (k2 : U → itree E T) :
    ITree.bind (guaranteeK P k1) k2 = guaranteeK P (ITree.bind k1 k2) := by
  unfold guaranteeK vis
  rw [itreeS.bind_vis]

@[rocq_alias unwrapU_unwrapUK]
theorem unwrapU_unwrapUK {X : Type u} (x : Option X) :
    unwrapU (E := E) x = unwrapUK x (fun x => Ret x) := by
  cases x <;> rfl

@[rocq_alias unwrapUK_unwrapU]
theorem unwrapUK_unwrapU {X : Type u} {R : Type r}
    (x : Option X) (k : X → itree E R) :
    unwrapUK x k = ITree.bind (unwrapU x) k := by
  cases x with
  | none => simp [unwrapUK, unwrapU, impossibleU_bind]
  | some _ => simp [unwrapUK, unwrapU, itreeS.bind_ret_l]

@[rocq_alias unwrapUK_bind]
theorem unwrapUK_bind {X : Type u} {U : Type v} {T : Type r}
    (x : Option X) (k1 : X → itree E U) (k2 : U → itree E T) :
    ITree.bind (unwrapUK x k1) k2 = unwrapUK x (fun x => ITree.bind (k1 x) k2) := by
  cases x with
  | none => simp [unwrapUK, impossibleU_bind]
  | some _ => rfl

@[rocq_alias unwrapN_unwrapNK]
theorem unwrapN_unwrapNK {X : Type u} (x : Option X) :
    unwrapN (E := E) x = unwrapNK x (fun x => Ret x) := by
  cases x <;> rfl

@[rocq_alias unwrapNK_unwrapN]
theorem unwrapNK_unwrapN {X : Type u} {R : Type r}
    (x : Option X) (k : X → itree E R) :
    unwrapNK x k = ITree.bind (unwrapN x) k := by
  cases x with
  | none => simp [unwrapNK, unwrapN, impossibleN_bind]
  | some _ => simp [unwrapNK, unwrapN, itreeS.bind_ret_l]

@[rocq_alias unwrapNK_bind]
theorem unwrapNK_bind {X : Type u} {U : Type v} {T : Type r}
    (x : Option X) (k1 : X → itree E U) (k2 : U → itree E T) :
    ITree.bind (unwrapNK x k1) k2 = unwrapNK x (fun x => ITree.bind (k1 x) k2) := by
  cases x with
  | none => simp [unwrapNK, impossibleN_bind]
  | some _ => rfl

end WRAP

postfix:9 "?" => unwrapU
postfix:9 "!" => unwrapN

infixl:9 " ↯ " => sf

section FancyReal

variable {«Σ» : GRA.{g+1}}

@[irreducible, rocq_alias CRIS_FancyReal]
def CRIS_FancyReal : String := "CRIS-FancyReal"

/-- Epilogue for propheciable specifications: extracts the exact resource
from the precondition. -/
@[rocq_alias RealUpdate]
def RealUpdate (pp : iProp «Σ» → iProp «Σ» → Prop) :
    itree (crisE.{g} «Σ») Unit :=
  CRIS.Seal.sealing CRIS_FancyReal (
    ITree.bind
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (EventResource.{g} «Σ») (coreE.Choose (EventResource.{g} «Σ»)))
      (fun pr : EventResource.{g} «Σ» =>
        ITree.bind
          (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
            EventUnit.{g}
            (agE.Guarantee (iprop(
              ∀ (P Q : iProp «Σ»), ⌜pp P Q⌝ → P ==∗ Own pr ∗ Q))))
          (fun _ : EventUnit.{g} =>
          ITree.bind
            (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
              EventUnit.{g}
              (agE.AssumeRes pr))
            (fun _ : EventUnit.{g} =>
              Ret (E := crisE.{g} «Σ») (R := Unit) ()))))

@[rocq_alias RealUpdateK]
def RealUpdateK {R : Type r} (pp : iProp «Σ» → iProp «Σ» → Prop)
    (ktr : Unit → itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  ITree.bind (RealUpdate pp) ktr

@[rocq_alias RealUpdate_RealUpdateK]
theorem RealUpdate_RealUpdateK (pp : iProp «Σ» → iProp «Σ» → Prop) :
    RealUpdate pp =
      RealUpdateK (R := Unit) pp
        (fun x => Ret (E := crisE.{g} «Σ») (R := Unit) x) := by
  unfold RealUpdateK
  rw [itreeS.bind_ret_r]

@[rocq_alias RealUpdateK_RealUpdate]
theorem RealUpdateK_RealUpdate {R : Type r}
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k : Unit → itree (crisE.{g} «Σ») R) :
    RealUpdateK pp k = ITree.bind (RealUpdate pp) k := rfl

@[rocq_alias RealUpdateK_bind]
theorem RealUpdateK_bind {R1 : Type r} {R2 : Type s}
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k1 : Unit → itree (crisE.{g} «Σ») R1)
    (k2 : R1 → itree (crisE.{g} «Σ») R2) :
    ITree.bind (RealUpdateK pp k1) k2 =
      RealUpdateK pp (fun x => ITree.bind (k1 x) k2) := by
  unfold RealUpdateK
  rw [itreeS.bind_bind]

end FancyReal

/-! ## Function signatures and typed call syntax -/

@[rocq_alias fntyp_t]
structure fntyp_t (A : Type u) (R : Type v) : Type (max (u+1) (v+1)) where

@[rocq_alias mk_fntyp_t]
abbrev mk_fntyp_t {A : Type u} {R : Type v} : fntyp_t A R := {}

@[rocq_alias fntyp]
def fntyp (A : Type u) (R : Type v) : fntyp_t A R := mk_fntyp_t

@[rocq_alias fnsig_t]
abbrev fnsig_t (A : Type u) (R : Type v) := String × fntyp_t A R

@[rocq_alias fnsig]
def fnsig (fn : String) {A : Type u} {R : Type v} (t : fntyp_t A R) :
    fnsig_t A R := (fn, t)

@[rocq_alias fn_name]
def fn_name {A : Type u} {R : Type v} (s : fnsig_t A R) : String := s.1

@[rocq_alias fn_type]
def fn_type {A : Type u} {R : Type v} (s : fnsig_t A R) : fntyp_t A R := s.2

instance instCoeFnsigFntyp {A : Type u} {R : Type v} :
    CoeHead (fnsig_t A R) (fntyp_t A R) where
  coe := fn_type

section SYNTAX

variable {E : iEvent.{g}}
variable [coreE.{g} -< E] [callE.{g} -< E] [pgE.{g} -< E]

@[rocq_alias ccallU]
noncomputable def ccallU {A R : Type g} (fs : fnsig_t A R) (varg : A) :
    itree E R :=
  ITree.bind
    (trigger (E := callE.{g}) (F := E) Any.t.{g}
      (callE.Call.{g} (fn_name fs) (varg↑)))
    (fun vret : Any.t.{g} =>
      unwrapU (E := E) (X := R) (Any.downcast (T := R) vret))

@[rocq_alias ccallN]
noncomputable def ccallN {A R : Type g} (fs : fnsig_t A R) (varg : A) :
    itree E R :=
  ITree.bind
    (trigger (E := callE.{g}) (F := E) Any.t.{g}
      (callE.Call.{g} (fn_name fs) (varg↑)))
    (fun vret : Any.t.{g} =>
      unwrapN (E := E) (X := R) (Any.downcast (T := R) vret))

@[rocq_alias cfunN]
noncomputable def cfunN {A R : Type g} (_ft : fntyp_t A R)
    (body : A → itree E R) :
    Any.t.{g} → Citree.{g} E Any.t.{g} :=
  fun varg =>
    ITree.bind (unwrapN (E := E) (X := A) (Any.downcast (T := A) varg))
      (fun varg : A =>
    ITree.bind (body varg)
      (fun vret => Ret (E := E) (R := Any.t.{g}) (vret↑)))

@[rocq_alias cfunU]
noncomputable def cfunU {A R : Type g} (_ft : fntyp_t A R)
    (body : A → itree E R) :
    Any.t.{g} → Citree.{g} E Any.t.{g} :=
  fun varg =>
    ITree.bind (unwrapU (E := E) (X := A) (Any.downcast (T := A) varg))
      (fun varg : A =>
    ITree.bind (body varg)
      (fun vret => Ret (E := E) (R := Any.t.{g}) (vret↑)))

@[rocq_alias cput]
def cput {T : Type g} (k : key) (v : T) :
    itree E Unit :=
  ITree.bind
    (trigger (E := pgE.{g}) (F := E) EventUnit.{g} (pgE.SPut k (v↑)))
    (fun _ : EventUnit.{g} => Ret ())

@[rocq_alias cgetU]
noncomputable def cgetU {T : Type g} (k : key) :
    itree E T :=
  ITree.bind
    (trigger (E := pgE.{g}) (F := E) Any.t.{g} (pgE.SGet k))
    (fun v : Any.t.{g} =>
      unwrapU (E := E) (X := T) (Any.downcast (T := T) v))

@[rocq_alias cgetN]
noncomputable def cgetN {T : Type g} (k : key) :
    itree E T :=
  ITree.bind
    (trigger (E := pgE.{g}) (F := E) Any.t.{g} (pgE.SGet k))
    (fun v : Any.t.{g} =>
      unwrapN (E := E) (X := T) (Any.downcast (T := T) v))

end SYNTAX

theorem bind_trigger_vis {E : iEvent.{g}} {F : iEvent.{g}}
    [E -< F] {X : Type (g+1)} {R : Type r}
    (evnt : E X) (k : X → itree F R) :
    ITree.bind (trigger (E := E) (F := F) X evnt) k =
      vis (E := E) (F := F) evnt k := by
  unfold itreeS.trigger vis
  exact itreeS.bind_trigger (subevent (E := E) (F := F) X evnt) k

@[rocq_alias case_itrL]
theorem case_itrL {«Σ» : Type (g+1)} {R : Type r} (itr : itree (lmodE.{g} «Σ») R) :
    (∃ r, itr = Ret r) ∨
    (∃ itr', itr = Tau itr') ∨
      (∃ V : Type (g+1), ∃ e : coreE.{g} V,
        ∃ ktr : V → itree (lmodE.{g} «Σ») R,
        itr = ITree.bind
        (trigger (E := coreE.{g}) (F := lmodE.{g} «Σ») V e) ktr) ∨
      (∃ V : Type (g+1), ∃ run : lstateT.{g} «Σ» → lstateT.{g} «Σ» × V,
        ∃ ktr : V → itree (lmodE.{g} «Σ») R,
        itr = ITree.bind
          (trigger (E := lstateE.{g} «Σ») (F := lmodE.{g} «Σ») V
            (lstateE.SUpdate run))
          ktr) ∨
      (∃ V : Type (g+1), ∃ e : callE.{g} V,
        ∃ ktr : V → itree (lmodE.{g} «Σ») R,
        itr = ITree.bind
        (trigger (E := callE.{g}) (F := lmodE.{g} «Σ») V e) ktr) := by
  cases hobs : observe itr with
  | RetF r =>
      left
      exact ⟨r, by rw [itreeS.itree_eta itr, hobs]; rfl⟩
  | TauF itr' =>
      right; left
      exact ⟨itr', by rw [itreeS.itree_eta itr, hobs]; rfl⟩
  | VisF e k =>
      have hitr : itr = Vis e k := by rw [itreeS.itree_eta itr, hobs]; rfl
      right; right
      cases e with
      | inl1 c =>
          right; right
          exact ⟨_, c, k, by
            rw [hitr]
            exact
              (bind_trigger_vis (E := callE.{g}) (F := lmodE.{g} «Σ») c k).symm⟩
      | inr1 sc =>
          cases sc with
          | inl1 s =>
              right; left
              cases s with
              | SUpdate run =>
                  exact ⟨_, run, k, by
                    rw [hitr]
                    exact
                      (bind_trigger_vis (E := lstateE.{g} «Σ») (F := lmodE.{g} «Σ»)
                        (lstateE.SUpdate run) k).symm⟩
          | inr1 c =>
              left
              exact ⟨_, c, k, by
                rw [hitr]
                exact
                  (bind_trigger_vis (E := coreE.{g}) (F := lmodE.{g} «Σ») c k).symm⟩

@[rocq_alias case_itrH]
theorem case_itrH {«Σ» : GRA.{g+1}} {R : Type r}
    (itrH : itree (crisE.{g} «Σ») R) :
    (∃ v, itrH = Ret v) ∨
    (∃ itrH', itrH = Tau itrH') ∨
      (∃ P itrH', itrH = ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g}
          (agE.Assume P))
        (fun _ : EventUnit.{g} => itrH')) ∨
      (∃ r, ∃ ktrH' :
        EventUnit.{g} → itree (crisE.{g} «Σ») R,
        itrH = ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g}
          (agE.AssumeRes r)) ktrH') ∨
      (∃ P itrH', itrH = ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g}
          (agE.Guarantee P))
        (fun _ : EventUnit.{g} => itrH')) ∨
      (∃ V : Type (g+1), ∃ c : callE.{g} V,
        ∃ ktrH' : V →
          itree (crisE.{g} «Σ») R,
        itrH = ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ») V c)
          ktrH') ∨
      (∃ V : Type (g+1), ∃ s : pgE.{g} V,
        ∃ ktrH' : V →
          itree (crisE.{g} «Σ») R,
        itrH = ITree.bind
          (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») V s)
          ktrH') ∨
      (∃ V : Type (g+1), ∃ e : coreE.{g} V,
        ∃ ktrH' : V →
          itree (crisE.{g} «Σ») R,
        itrH = ITree.bind
          (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») V e)
          ktrH') := by
  cases hobs : observe itrH with
  | RetF v =>
      left
      exact ⟨v, by rw [itreeS.itree_eta itrH, hobs]; rfl⟩
  | TauF itrH' =>
      right; left
      exact ⟨itrH', by rw [itreeS.itree_eta itrH, hobs]; rfl⟩
  | VisF e k =>
      have hitr : itrH = Vis e k := by rw [itreeS.itree_eta itrH, hobs]; rfl
      right; right
      cases e with
      | inl1 a =>
          cases a with
          | Assume P =>
              left
              refine ⟨P, k PUnit.unit, ?_⟩
              rw [hitr]
              have hk : k = fun _ : EventUnit.{g} => k PUnit.unit := by
                funext x
                cases x
                rfl
              rw [hk]
              exact
                (bind_trigger_vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                  (agE.Assume P) (fun _ : EventUnit.{g} => k PUnit.unit)).symm
          | AssumeRes r =>
              right; left
              exact ⟨r, k, by
                rw [hitr]
                exact
                  (bind_trigger_vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                    (agE.AssumeRes r) k).symm⟩
          | Guarantee P =>
              right; right; left
              refine ⟨P, k PUnit.unit, ?_⟩
              rw [hitr]
              have hk : k = fun _ : EventUnit.{g} => k PUnit.unit := by
                funext x
                cases x
                rfl
              rw [hk]
              exact
                (bind_trigger_vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                  (agE.Guarantee P) (fun _ : EventUnit.{g} => k PUnit.unit)).symm
      | inr1 rest =>
          cases rest with
          | inl1 c =>
              right; right; right; left
              exact ⟨_, c, k, by
                rw [hitr]
                exact
                  (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ») c k).symm⟩
          | inr1 rest' =>
              cases rest' with
              | inl1 p =>
                  right; right; right; right; left
                  exact ⟨_, p, k, by
                    rw [hitr]
                    exact
                      (bind_trigger_vis (E := pgE.{g})
                        (F := crisE.{g} «Σ») p k).symm⟩
              | inr1 c =>
                  right; right; right; right; right
                  exact ⟨_, c, k, by
                    rw [hitr]
                    exact
                      (bind_trigger_vis (E := coreE.{g}) (F := crisE.{g} «Σ») c k).symm⟩

/-! ## Masks for sandboxing -/

@[rocq_alias emask]
abbrev emask.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  ∀ X : Type (g+1), crisE.{g} «Σ» X → Bool

@[rocq_alias msk_true]
def msk_true.{g} {«Σ» : GRA.{g+1}} : emask.{g} «Σ» := fun _ _ => true

@[rocq_alias msk_scp]
def msk_scp.{g} {«Σ» : GRA.{g+1}} (scp : List String)
    (msk : emask.{g} «Σ») : emask.{g} «Σ» :=
  fun X e =>
    match X, e with
    | _, sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SPut k _))) =>
        bool_decide (k.scope ∈ scp)
    | _, sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SGet k))) =>
        bool_decide (k.scope ∈ scp)
    | X, e => msk X e

@[rocq_alias msk_real]
noncomputable def msk_real.{g} {«Σ» : GRA.{g+1}} (msk : emask.{g} «Σ») :
    emask.{g} «Σ» :=
  fun X e =>
    match X, e with
    | _, sum1.inl1 (agE.Assume _) => false
    | _, sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Take Y))) =>
        letI : Decidable (∃ P : Prop, Y = EventProp.{g} P) :=
          Classical.propDecidable _
        bool_decide (∃ P : Prop, Y = EventProp.{g} P)
    | X, e => msk X e

@[rocq_alias msk_pure]
def msk_pure.{g} {«Σ» : GRA.{g+1}} : emask.{g} «Σ» :=
  fun _ e =>
    match e with
    | sum1.inl1 _ => true
    | sum1.inr1 (sum1.inl1 _) => false
    | sum1.inr1 (sum1.inr1 (sum1.inl1 _)) => false
    | sum1.inr1 (sum1.inr1 (sum1.inr1 _)) => true

@[rocq_alias msk_sys]
def msk_sys.{g} {«Σ» : GRA.{g+1}} : emask.{g} «Σ» :=
  fun X e =>
    match X, e with
    | _, sum1.inr1 (sum1.inl1 (callE.Spawn _ _)) => true
    | _, sum1.inr1 (sum1.inl1 (callE.Yield _)) => true
    | _, sum1.inr1 (sum1.inl1 callE.GetTid) => true
    | _, _ => false

@[rocq_alias msk_and]
def msk_and.{g} {«Σ» : GRA.{g+1}} (msk1 msk2 : emask.{g} «Σ») :
    emask.{g} «Σ» :=
  fun X e => msk1 X e && msk2 X e

@[rocq_alias msk_or]
def msk_or.{g} {«Σ» : GRA.{g+1}} (msk1 msk2 : emask.{g} «Σ») :
    emask.{g} «Σ» :=
  fun X e => msk1 X e || msk2 X e

@[rocq_alias img_msk]
def img_msk.{g} {«Σ» : GRA.{g+1}} (msk : emask.{g} «Σ») : Prop :=
  (∀ T : Type (g+1),
      msk _ (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») T (coreE.Take T)) = true) ∧
  (∀ T : Type (g+1),
      msk _ (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») T (coreE.Choose T)) = true) ∧
  (∀ P : iProp «Σ»,
      msk _ (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») EventUnit.{g}
        (agE.Assume P)) = true) ∧
  (∀ r : GRAUR «Σ»,
      msk _ (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») EventUnit.{g}
        (agE.AssumeRes r)) = true) ∧
  (∀ P : iProp «Σ»,
      msk _ (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») EventUnit.{g}
        (agE.Guarantee P)) = true)

@[rocq_alias call_msk]
def call_msk.{g} {«Σ» : GRA.{g+1}} (msk : emask.{g} «Σ») : Prop :=
  ∀ fn x y,
    msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
      Any.t.{g} (callE.Call.{g} fn x)) =
      msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        Any.t.{g} (callE.Call.{g} fn y)) ∧
    msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
      EventNat.{g} (callE.Spawn.{g} fn x)) =
      msk _ (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} (callE.Spawn.{g} fn y))

@[rocq_alias msk_sub]
def msk_sub.{g} {«Σ» : GRA.{g+1}} (m1 m2 : emask.{g} «Σ») : Prop :=
  ∀ X (e : crisE.{g} «Σ» X), m1 X e = true → m2 X e = true

end CRIS
