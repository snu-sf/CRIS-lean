module

public meta import Lean.PrettyPrinter.Delaborator
public import itreeS.Basics
public import itreeS.Internal.Utils

@[expose] public section

/-!
Core interaction-tree definitions.
-/

universe e ev r s t

namespace itreeS

inductive itreeF (E : iEvent.{e, ev}) (R : Type r) (T : Type t) :
    Type (max (e + 1) ev r t) where
  | RetF (x : R)
  | TauF (t : T)
  | VisF {X : Type e} (ev : E X) (k : X → T)

namespace ITreeCore

inductive Shape (E : iEvent.{e, ev}) (R : Type r) : Type (max (e + 1) ev r) where
  | ret (x : R)
  | tau
  | vis (X : Type e) (ev : E X)

def Children {E : iEvent.{e, ev}} {R : Type r} : Shape E R → Type e
  | .ret _ => PEmpty
  | .tau => PUnit
  | .vis X _ => X

def P (E : iEvent.{e, ev}) (R : Type r) : PFunctor :=
  ⟨Shape E R, Children⟩

def toObj {E : iEvent.{e, ev}} {R : Type r} {T : Type t}
    (ot : itreeF E R T) : P E R T :=
  match ot with
  | itreeF.RetF x => ⟨Shape.ret x, fun i => nomatch i⟩
  | itreeF.TauF t => ⟨Shape.tau, fun _ => t⟩
  | itreeF.VisF ev k => ⟨Shape.vis _ ev, k⟩

def fromObj {E : iEvent.{e, ev}} {R : Type r} {T : Type t}
    (ot : P E R T) : itreeF E R T :=
  match ot with
  | ⟨Shape.ret x, _⟩ => itreeF.RetF x
  | ⟨Shape.tau, k⟩ => itreeF.TauF (k PUnit.unit)
  | ⟨Shape.vis _ ev, k⟩ => itreeF.VisF ev k

@[simp]
theorem from_to {E : iEvent.{e, ev}} {R : Type r} {T : Type t}
    (ot : itreeF E R T) : fromObj (toObj ot) = ot := by
  cases ot <;> rfl

@[simp]
theorem to_from {E : iEvent.{e, ev}} {R : Type r} {T : Type t}
    (ot : P E R T) : toObj (fromObj ot) = ot := by
  obtain ⟨shape, k⟩ := ot
  cases shape with
  | ret x =>
      simp [toObj, fromObj]
      congr
      funext i
      nomatch i
  | tau =>
      simp [toObj, fromObj]
      congr
  | vis X ev =>
      rfl

end ITreeCore

/-- Interaction trees, implemented as the M-type of the Coq `itreeF` polynomial functor. -/
abbrev itree (E : iEvent.{e, ev}) (R : Type r) : Type (max (e + 1) ev r) :=
  (ITreeCore.P E R).M

abbrev itree' (E : iEvent.{e, ev}) (R : Type r) := itreeF E R (itree E R)

def observe {E : iEvent.{e, ev}} {R : Type r} (tr : itree E R) : itree' E R :=
  ITreeCore.fromObj (PFunctor.M.dest tr)

def go {E : iEvent.{e, ev}} {R : Type r} (ot : itree' E R) : itree E R :=
  PFunctor.M.mk (ITreeCore.toObj ot)

@[simp]
theorem observe_go {E : iEvent.{e, ev}} {R : Type r} (ot : itree' E R) :
    observe (go ot) = ot := by
  unfold observe go
  simp [ITreeCore.from_to]

def Ret {E : iEvent.{e, ev}} {R : Type r} (x : R) : itree E R :=
  go (itreeF.RetF x)

def Tau {E : iEvent.{e, ev}} {R : Type r} (tr : itree E R) : itree E R :=
  go (itreeF.TauF tr)

def Vis {E : iEvent.{e, ev}} {R : Type r} {X : Type e} (ev : E X)
    (k : X → itree E R) : itree E R :=
  go (itreeF.VisF ev k)

namespace ITree

def subst {E : iEvent.{e, ev}} {T : Type r} {U : Type s}
    (k : T → itree E U) : itree E T → itree E U :=
  fun tr =>
    PFunctor.M.corec'
      (fun rec tr =>
        match observe tr with
        | itreeF.RetF x => Sum.inl (k x)
        | itreeF.TauF t => Sum.inr (ITreeCore.toObj (itreeF.TauF (rec t)))
        | itreeF.VisF ev h => Sum.inr (ITreeCore.toObj (itreeF.VisF ev (fun x => rec (h x)))))
      tr

def bind {E : iEvent.{e, ev}} {T : Type r} {U : Type s}
    (tr : itree E T) (k : T → itree E U) : itree E U :=
  subst k tr

def on_left {E : iEvent.{e, ev}} {I : Type r} {R : Type s}
    (lr : I ⊕ R) (body : I → itree E R) : itree E R :=
  match lr with
  | Sum.inl l => body l
  | Sum.inr r => Ret r

def iter {E : iEvent.{e, ev}} {I : Type r} {R : Type s}
    (step : I → itree E (I ⊕ R)) : I → itree E R :=
  fun i =>
    PFunctor.M.corec'
      (fun rec tr =>
        match observe tr with
        | itreeF.RetF (Sum.inl i') =>
            Sum.inr <| ITreeCore.toObj <| itreeF.TauF (rec (step i'))
        | itreeF.RetF (Sum.inr r) =>
            Sum.inr <| ITreeCore.toObj <| itreeF.RetF r
        | itreeF.TauF t =>
            Sum.inr <| ITreeCore.toObj <| itreeF.TauF (rec t)
        | itreeF.VisF ev h =>
            Sum.inr <| ITreeCore.toObj <| itreeF.VisF ev (fun x => rec (h x)))
      (step i)

def map {E : iEvent.{e, ev}} {R : Type r} {S : Type s}
    (f : R → S) (tr : itree E R) : itree E S :=
  bind tr (fun x => Ret (f x))

@[instance_reducible] def trigger {E : iEvent.{e, ev}} : E ~> itree E :=
  fun _ ev => Vis ev (fun x => Ret x)

end ITree

abbrev ktree (E : iEvent.{e, ev}) (A : Type r) (B : Type s) :=
  A → itree E B

namespace ITreeNotations

scoped infixl:58 " >>= " => ITree.bind
scoped syntax:61 (name := itreeDoBind) ident " <- " term:60 " ;; " term:61 : term
scoped macro_rules
  | `($x:ident <- $t ;; $body) => `(ITree.bind $t (fun $x => $body))

scoped syntax:61 (name := itreeDoSeq) term:60 " ;;; " term:61 : term
scoped macro_rules
  | `($t ;;; $body) => `(ITree.bind $t (fun _ => $body))

open Lean Lean.PrettyPrinter.Delaborator
open Lean.PrettyPrinter.Delaborator.SubExpr

@[delab app.itreeS.ITree.bind]
meta def delabITreeBind : Delab := do
  let atom : String → Syntax := fun s => Syntax.atom SourceInfo.none s
  let mkDoBind : Syntax → TSyntax `term → TSyntax `term → TSyntax `term :=
    fun x t body =>
      ⟨Syntax.node SourceInfo.none ``itreeDoBind
        #[x, atom "<-", t.raw, atom ";;", body.raw]⟩
  let mkDoSeq : TSyntax `term → TSyntax `term → TSyntax `term := fun t body =>
    ⟨Syntax.node SourceInfo.none ``itreeDoSeq #[t.raw, atom ";;;", body.raw]⟩
  let parenthesizeDoSource : TSyntax `term → DelabM (TSyntax `term) :=
    fun stx => do
      if stx.raw.getKind == ``itreeDoBind || stx.raw.getKind == ``itreeDoSeq then
        `(($stx))
      else
        pure stx
  let e ← getExpr
  unless e.getAppFn.isConstOf ``ITree.bind do failure
  let args := e.getAppArgs
  unless 2 ≤ args.size do failure
  let trArg := args.size - 2
  let kArg := args.size - 1
  let tr ← parenthesizeDoSource (← withNaryArg trArg delab)
  match args[kArg]!.consumeMData with
  | .lam x _ body _ =>
      withNaryArg kArg <|
        withBindingBody' x (Lean.PrettyPrinter.Delaborator.mkAnnotatedIdent x) fun xStx => do
          let bodyStx ← delab
          if body.hasLooseBVar 0 then
            return mkDoBind xStx.raw tr bodyStx
          else
            return mkDoSeq tr bodyStx
  | _ =>
      let k ← withNaryArg kArg delab
      `($tr >>= $k)

end ITreeNotations

instance Functor_itree {E : iEvent.{e, ev}} : Functor (itree E) where
  map := ITree.map

instance Applicative_itree {E : iEvent.{e, ev}} : Applicative (itree E) where
  pure := Ret
  seq tf tx := ITree.bind tf (fun f => ITree.bind (tx ()) (fun x => Ret (f x)))
  map := ITree.map

instance Monad_itree {E : iEvent.{e, ev}} : Monad (itree E) where
  toApplicative := Applicative_itree
  bind := ITree.bind

instance MonadIter_itree {E : iEvent.{e, ev}} : MonadIter (itree E) where
  iter := ITree.iter

def hexploit_mp (P : Type r) (Q : Type s) : P → (P → Q) → Q :=
  fun hp hpq => hpq hp

end itreeS
