module

public meta import Lean.PrettyPrinter.Delaborator
public import itreeS.CategoryOps
public import itreeS.Sum
public import itreeS.ITreeDefinition

@[expose] public section

set_option linter.unusedVariables false

/-!
Extensible effects via indexed sums.
-/

universe e ev ev₁ ev₂ ev₃ ev₄

namespace itreeS

abbrev IFun (E F : iEvent.{e, ev}) : Type (max (e + 1) ev) :=
  (T : Type e) → E T → F T

instance Id_IFun : Id_ (obj := iEvent.{e, ev}) (fun E F => IFun E F) where
  id_ E := fun _ ev => ev

instance Cat_IFun : Cat (obj := iEvent.{e, ev}) (fun E F => IFun E F) where
  cat f g := fun R ev => g R (f R ev)

instance Initial_void1 : Initial (obj := iEvent.{e, ev}) (fun E F => IFun E F) void1 where
  empty _ := fun _ ev => nomatch ev

instance Case_sum1 : Case (obj := iEvent.{e, ev}) (fun E F => IFun E F) sum1 where
  case_ f g := fun _ ev =>
    match ev with
    | sum1.inl1 a => f _ a
    | sum1.inr1 b => g _ b

instance Inl_sum1 : Inl (obj := iEvent.{e, ev}) (fun E F => IFun E F) sum1 where
  inl_ := fun _ ev => inl1 ev

instance Inr_sum1 : Inr (obj := iEvent.{e, ev}) (fun E F => IFun E F) sum1 where
  inr_ := fun _ ev => inr1 ev

/-- `E -< F` says that event family `E` embeds into event family `F`. -/
class Subevent (E : iEvent.{e, ev₁}) (F : iEvent.{e, ev₂}) where
  subevent : (T : Type e) → E T → F T

infixl:92 " -< " => Subevent

@[reducible] def subevent {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} [E -< F] : E ~> F :=
  Subevent.subevent

@[reducible] instance Subevent_refl (E : iEvent.{e, ev}) : E -< E where
  subevent := fun _ ev => ev

@[reducible] instance subevent_void1 (E : iEvent.{e, ev₂}) : void1.{e, ev₁} -< E where
  subevent := fun _ ev => nomatch ev

@[reducible] instance Subevent_sum {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {G : iEvent.{e, ev₃}}
    [E -< G] [F -< G] : (E +' F) -< G where
  subevent := fun _ ev =>
    match ev with
    | sum1.inl1 a => subevent (E := E) (F := G) _ a
    | sum1.inr1 b => subevent (E := F) (F := G) _ b

@[reducible] instance Subevent_inl {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {G : iEvent.{e, ev₃}}
    [E -< F] : E -< (F +' G) where
  subevent := fun _ ev => inl1 (subevent (E := E) (F := F) _ ev)

@[reducible] instance Subevent_inr {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {G : iEvent.{e, ev₃}}
    [E -< F] : E -< (G +' F) where
  subevent := fun _ ev => inr1 (subevent (E := E) (F := F) _ ev)

@[reducible] def vis {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} [E -< F]
    {R : Type r} {X : Type e}
    (ev : E X) (k : X → itree F R) : itree F R :=
  Vis (subevent _ ev) k

syntax:max "svis " term:arg term:arg : term
macro_rules
  | `(svis $ev $k) => `(itreeS.vis $ev $k)

@[app_unexpander itreeS.vis]
meta def unexpandSubeventVis : Lean.PrettyPrinter.Unexpander
  | `($_ $ev $k) => `(svis $ev $k)
  | _ => throw ()

@[reducible] def trigger {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} [E -< F] : E ~> itree F :=
  fun _ ev => ITree.trigger _ (subevent _ ev)

syntax:max "strigger " term:arg : term
macro_rules
  | `(strigger $ev) => `(itreeS.trigger _ $ev)

@[app_unexpander itreeS.trigger]
meta def unexpandSubeventTrigger : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $ev) => `(strigger $ev)
  | _ => throw ()

@[app_unexpander ITree.trigger]
meta def unexpandITreeTrigger : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $ev) => `(strigger $ev)
  | _ => throw ()

theorem resum_to_subevent (E : iEvent.{e, ev₁}) (F : iEvent.{e, ev₂}) [E -< F]
    (T : Type e) (ev : E T) :
    subevent (E := E) (F := F) T ev = subevent (E := E) (F := F) T ev := rfl

theorem subevent_subevent' {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} [E -< F]
    {X : Type e} (ev : E X) :
    subevent (E := F) (F := F) X (subevent (E := E) (F := F) X ev) =
      subevent (E := E) (F := F) X ev := rfl

theorem subevent_subevent {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {G : iEvent.{e, ev₃}} (SEF : E -< F) (SFG : F -< G)
    (T : Type e) (ev : E T) :
    SFG.subevent T (SEF.subevent T ev) =
      (fun T ev => SFG.subevent T (SEF.subevent T ev)) T ev := rfl

theorem subevent_left {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {R : Type e} (ev : E R) :
    (Subevent_inl (E := E) (F := E) (G := F)).subevent R ev =
      inl1 ev := rfl

theorem subevent_right {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {R : Type e} (ev : F R) :
    (Subevent_inr (E := F) (F := F) (G := E)).subevent R ev =
      inr1 ev := rfl

end itreeS
