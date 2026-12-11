module

public import itreeS.Interp
public import itreeS.Subevent

@[expose] public section

universe e ev₁ ev₂ r

namespace itreeS

def interp_state {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {S : Type e}
    (h : E ~> Monads.stateT S (itree F)) :
    (R : Type r) → itree E R → S → itree F (S × R) :=
  fun _ tr s =>
    ITree.iter
      (fun st_tr =>
        match observe st_tr.2 with
        | itreeF.RetF x => Ret (Sum.inr (st_tr.1, x))
        | itreeF.TauF t => Ret (Sum.inl (st_tr.1, t))
        | itreeF.VisF ev k => ITree.map (fun sx => Sum.inl (sx.1, k sx.2)) (h _ ev st_tr.1))
      (s, tr)

end itreeS
