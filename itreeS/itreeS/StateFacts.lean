module

public import itreeS.State
public import itreeS.InterpFacts

@[expose] public section

set_option linter.style.nameCheck false

universe e ev₁ ev₂ r a b u

namespace itreeS

noncomputable def _interp_state {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {S : Type e} {R : Type r}
    (f : E ~> Monads.stateT S (itree F))
    (ot : itreeF E R (itree E R)) : S → itree F (S × R) :=
  fun s =>
    match ot with
    | itreeF.RetF x => Ret (s, x)
    | itreeF.TauF t => Tau (interp_state f _ t s)
    | itreeF.VisF ev k =>
        ITree.bind (f _ ev s) (fun sx => Tau (interp_state f _ (k sx.2) sx.1))

theorem interp_state_ret {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {S : Type e} {R : Type r}
    (f : E ~> Monads.stateT S (itree F)) (s : S) (x : R) :
    interp_state f _ (Ret x) s = Ret (s, x) := by
  unfold interp_state ITree.iter Ret go observe
  rw [PFunctor.M.unfold_corec']
  apply congrArg PFunctor.M.mk
  simp [ITreeCore.fromObj, ITreeCore.toObj]
  congr
  funext i
  nomatch i

theorem interp_state_vis {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {S : Type e} {R : Type r}
    (f : E ~> Monads.stateT S (itree F)) {T : Type e}
    (ev : E T) (k : T → itree E R) (s : S) :
    interp_state f _ (Vis ev k) s =
      ITree.bind (f T ev s) (fun sx => Tau (interp_state f _ (k sx.2) sx.1)) := by
  unfold interp_state
  rw [unfold_aloop]
  change ITree.bind (ITree.map (fun sx => Sum.inl (sx.1, k sx.2)) (f T ev s)) _ = _
  rw [bind_map]
  rfl

theorem interp_state_tau {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {S : Type e} {R : Type r}
    (f : E ~> Monads.stateT S (itree F)) (tr : itree E R) (s : S) :
    interp_state f _ (Tau tr) s = Tau (interp_state f _ tr s) := by
  unfold interp_state ITree.iter Tau go observe
  rw [PFunctor.M.unfold_corec']
  rfl

theorem unfold_interp_state {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {S : Type e} {R : Type r}
    (tr : itree E R) (s : S) (f : E ~> Monads.stateT S (itree F)) :
    interp_state f _ tr s = _interp_state f (observe tr) s := by
  cases hobs : observe tr with
  | RetF x =>
      have htr : tr = Ret x := by rw [itree_eta tr, hobs]; rfl
      rw [htr, interp_state_ret]
      rfl
  | TauF t =>
      have htr : tr = Tau t := by rw [itree_eta tr, hobs]; rfl
      rw [htr, interp_state_tau]
      rfl
  | VisF ev k =>
      have htr : tr = Vis ev k := by rw [itree_eta tr, hobs]; rfl
      rw [htr, interp_state_vis]
      rfl

theorem interp_state_trigger {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {S : Type e}
    (f : E ~> Monads.stateT S (itree F)) {T : Type e} (ev : E T) (s : S) :
    interp_state f _ (ITree.trigger T ev) s =
      ITree.bind (f _ ev s) (fun sx => Tau (Ret sx)) := by
  unfold ITree.trigger
  rw [interp_state_vis]
  simp [interp_state_ret]

private inductive interp_state_bind_rel {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {S : Type e} {A : Type a} {B : Type b} (f : E ~> Monads.stateT S (itree F)) :
    itree F (S × B) → itree F (S × B) → Prop where
  | refl (x : itree F (S × B)) : interp_state_bind_rel (A := A) f x x
  | main (tr : itree E A) (k : A → itree E B) (st : S) :
      interp_state_bind_rel (A := A) f
        (interp_state f _ (ITree.bind tr k) st)
        (ITree.bind (interp_state f _ tr st)
          (fun sx => interp_state f _ (k sx.2) sx.1))
  | tau (x y : itree F (S × B)) (rel : interp_state_bind_rel (A := A) f x y) :
      interp_state_bind_rel (A := A) f (Tau x) (Tau y)
  | bind_clo {U : Type u} (tr : itree F U) (k₁ k₂ : U → itree F (S × B))
      (rel : ∀ u, interp_state_bind_rel (A := A) f (k₁ u) (k₂ u)) :
      interp_state_bind_rel (A := A) f (ITree.bind tr k₁) (ITree.bind tr k₂)

theorem interp_state_bind {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {S : Type e}
    (f : E ~> Monads.stateT S (itree F)) {A : Type a} {B : Type b}
    (tr : itree E A) (k : A → itree E B) (st : S) :
    interp_state f _ (ITree.bind tr k) st =
      ITree.bind (interp_state f _ tr st)
        (fun sx => interp_state f _ (k sx.2) sx.1) := by
  refine PFunctor.M.bisim (interp_state_bind_rel (A := A) f) ?_ _ _
    (interp_state_bind_rel.main tr k st)
  intro x y hxy
  have same : ∀ z : itree F (S × B),
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧
          ∀ i, interp_state_bind_rel (A := A) f (fch i) (gch i) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun i => interp_state_bind_rel.refl (ch i)⟩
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
  | main tr₀ k₀ st₀ =>
      cases hobs : observe tr₀ with
      | RetF a =>
          have htr : tr₀ = Ret a := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, bind_ret_l, interp_state_ret, bind_ret_l]
          exact same (interp_state f _ (k₀ a) st₀)
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, bind_tau, interp_state_tau, interp_state_tau, bind_tau]
          refine ⟨ITreeCore.Shape.tau,
            (fun _ => interp_state f _ (ITree.bind tr' k₀) st₀),
            (fun _ => ITree.bind (interp_state f _ tr' st₀)
              (fun sx => interp_state f _ (k₀ sx.2) sx.1)), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact interp_state_bind_rel.main tr' k₀ st₀
      | VisF ev kvis =>
          have htr : tr₀ = Vis ev kvis := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, bind_vis, interp_state_vis, interp_state_vis, bind_bind]
          simp only [bind_tau]
          cases hbase : observe (f _ ev st₀) with
          | RetF sx =>
              have hbase' : f _ ev st₀ = Ret sx := by
                rw [itree_eta (f _ ev st₀), hbase]
                rfl
              rw [hbase', bind_ret_l, bind_ret_l]
              refine ⟨ITreeCore.Shape.tau,
                (fun _ => interp_state f _ (ITree.bind (kvis sx.2) k₀) sx.1),
                (fun _ => ITree.bind (interp_state f _ (kvis sx.2) sx.1)
                  (fun sx' => interp_state f _ (k₀ sx'.2) sx'.1)), ?_, ?_, ?_⟩
              · unfold Tau go
                rfl
              · unfold Tau go
                rfl
              · intro i
                cases i
                exact interp_state_bind_rel.main (kvis sx.2) k₀ sx.1
          | TauF base' =>
              have hbase' : f _ ev st₀ = Tau base' := by
                rw [itree_eta (f _ ev st₀), hbase]
                rfl
              rw [hbase', bind_tau, bind_tau]
              refine ⟨ITreeCore.Shape.tau,
                (fun _ => ITree.bind base'
                  (fun sx => Tau (interp_state f _ (ITree.bind (kvis sx.2) k₀) sx.1))),
                (fun _ => ITree.bind base'
                  (fun sx => Tau (ITree.bind (interp_state f _ (kvis sx.2) sx.1)
                    (fun sx' => interp_state f _ (k₀ sx'.2) sx'.1)))), ?_, ?_, ?_⟩
              · unfold Tau go
                rfl
              · unfold Tau go
                rfl
              · intro i
                cases i
                exact interp_state_bind_rel.bind_clo base'
                  (fun sx => Tau (interp_state f _ (ITree.bind (kvis sx.2) k₀) sx.1))
                  (fun sx => Tau (ITree.bind (interp_state f _ (kvis sx.2) sx.1)
                    (fun sx' => interp_state f _ (k₀ sx'.2) sx'.1)))
                  (fun sx => interp_state_bind_rel.tau _ _
                    (interp_state_bind_rel.main (kvis sx.2) k₀ sx.1))
          | VisF evF kbase =>
              have hbase' : f _ ev st₀ = Vis evF kbase := by
                rw [itree_eta (f _ ev st₀), hbase]
                rfl
              rw [hbase', bind_vis, bind_vis]
              refine ⟨ITreeCore.Shape.vis _ evF,
                  (fun i => ITree.bind (kbase i)
                  (fun sx => Tau (interp_state f _ (ITree.bind (kvis sx.2) k₀) sx.1))),
                (fun i => ITree.bind (kbase i)
                  (fun sx => Tau (ITree.bind (interp_state f _ (kvis sx.2) sx.1)
                    (fun sx' => interp_state f _ (k₀ sx'.2) sx'.1)))), ?_, ?_, ?_⟩
              · unfold Vis go
                rfl
              · unfold Vis go
                rfl
              · intro i
                exact interp_state_bind_rel.bind_clo (kbase i)
                  (fun sx => Tau (interp_state f _ (ITree.bind (kvis sx.2) k₀) sx.1))
                  (fun sx => Tau (ITree.bind (interp_state f _ (kvis sx.2) sx.1)
                    (fun sx' => interp_state f _ (k₀ sx'.2) sx'.1)))
                  (fun sx => interp_state_bind_rel.tau _ _
                    (interp_state_bind_rel.main (kvis sx.2) k₀ sx.1))
  | bind_clo tr₀ k₁ k₂ rel ih =>
      cases hobs : observe tr₀ with
      | RetF a =>
          have htr : tr₀ = Ret a := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, bind_ret_l, bind_ret_l]
          exact ih a
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, bind_tau, bind_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => ITree.bind tr' k₁),
            (fun _ => ITree.bind tr' k₂), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact interp_state_bind_rel.bind_clo tr' k₁ k₂ rel
      | VisF ev kvis =>
          have htr : tr₀ = Vis ev kvis := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, bind_vis, bind_vis]
          refine ⟨ITreeCore.Shape.vis _ ev, (fun i => ITree.bind (kvis i) k₁),
            (fun i => ITree.bind (kvis i) k₂), ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact interp_state_bind_rel.bind_clo (kvis i) k₁ k₂ rel

end itreeS
