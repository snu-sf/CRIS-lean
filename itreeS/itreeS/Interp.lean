module

public import itreeS.EqitFacts

@[expose] public section

/-!
Monadic interpretations and event translation.
-/

universe e e' ev₁ ev₂ m

namespace itreeS

def translateF {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {R : Type r}
    (h : E ~> F) (rec : itree E R → itree F R)
    (ot : itreeF E R (itree E R)) : itree F R :=
  match ot with
  | itreeF.RetF x => Ret x
  | itreeF.TauF t => Tau (rec t)
  | itreeF.VisF ev k => Vis (h _ ev) (fun x => rec (k x))

def translate {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    (h : E ~> F) (R : Type r) : itree E R → itree F R :=
  fun tr =>
    PFunctor.M.corec'
      (fun rec tr =>
        match observe tr with
        | itreeF.RetF x => Sum.inr (ITreeCore.toObj (itreeF.RetF x))
        | itreeF.TauF t => Sum.inr (ITreeCore.toObj (itreeF.TauF (rec t)))
        | itreeF.VisF ev k =>
            Sum.inr (ITreeCore.toObj (itreeF.VisF (h _ ev)
              (fun x => rec (k x)))))
      tr

/-- Dependent event translation for universe lifts whose target result is not a uniform `ULift`. -/
def translateD {E : iEvent.{e, ev₁}} {F : Type e' → Type ev₂}
    (h : {X : Type e} → E X → Σ Y : Type e', F Y × (Y → X))
    {R : Type r} {S : Type s} (ret : R → S) : itree E R → itree F S :=
  fun tr =>
    PFunctor.M.corec'
      (fun rec tr =>
        match observe tr with
        | itreeF.RetF x => Sum.inr (ITreeCore.toObj (itreeF.RetF (ret x)))
        | itreeF.TauF t => Sum.inr (ITreeCore.toObj (itreeF.TauF (rec t)))
        | itreeF.VisF ev k =>
            let out := h ev;
            Sum.inr (ITreeCore.toObj (itreeF.VisF out.2.1
              (fun x => rec (k (out.2.2 x))))))
      tr

def interp {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    (h : E ~> itree F)
    (R : Type r) : itree E R → itree F R :=
  fun tr =>
    ITree.iter
      (fun tr =>
        match observe tr with
        | itreeF.RetF x => Ret (Sum.inr x)
        | itreeF.TauF t => Ret (Sum.inl t)
        | itreeF.VisF ev k => ITree.map (fun x => Sum.inl (k x)) (h _ ev))
      tr

end itreeS
