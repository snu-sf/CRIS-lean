module

public import itreeS.Interp
public import itreeS.TranslateFacts

@[expose] public section

set_option linter.style.nameCheck false

universe e e' e'' ev₁ ev₂ ev₃ r s i

namespace itreeS

noncomputable def _interp {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r}
    (f : E ~> itree F)
    (ot : itreeF E R (itree E R)) : itree F R :=
  match ot with
  | itreeF.RetF x => Ret x
  | itreeF.TauF t => Tau (interp f _ t)
  | itreeF.VisF ev k => ITree.bind (f _ ev) (fun x => Tau (interp f _ (k x)))

theorem interp_ret {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {R : Type r}
    (f : E ~> itree F) (x : R) :
    interp f _ (Ret x) = Ret x := by
  unfold interp ITree.iter Ret go observe
  rw [PFunctor.M.unfold_corec']
  apply congrArg PFunctor.M.mk
  simp [ITreeCore.fromObj, ITreeCore.toObj]
  congr
  funext i
  nomatch i

theorem interp_tau {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {R : Type r}
    (f : E ~> itree F) (tr : itree E R) :
    interp f _ (Tau tr) = Tau (interp f _ tr) := by
  unfold interp ITree.iter Tau go observe
  rw [PFunctor.M.unfold_corec']
  apply congrArg PFunctor.M.mk
  simp [ITreeCore.fromObj, ITreeCore.toObj]
  congr

theorem interp_vis {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}} {R : Type r}
    (f : E ~> itree F)
    {U : Type e} (ev : E U) (k : U → itree E R) :
    interp f _ (Vis ev k) =
      ITree.bind (f _ ev) (fun x => Tau (interp f _ (k x))) := by
  unfold interp
  rw [unfold_aloop]
  change ITree.bind (ITree.map (fun x => Sum.inl (k x)) (f U ev)) _ = _
  rw [bind_map]
  rfl

theorem unfold_interp {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r}
    (f : E ~> itree F) (tr : itree E R) :
    interp f _ tr = _interp f (observe tr) := by
  cases hobs : observe tr with
  | RetF x =>
      have htr : tr = Ret x := by rw [itree_eta tr, hobs]; rfl
      rw [htr, interp_ret]
      rfl
  | TauF t =>
      have htr : tr = Tau t := by rw [itree_eta tr, hobs]; rfl
      rw [htr, interp_tau]
      rfl
  | VisF ev k =>
      have htr : tr = Vis ev k := by rw [itree_eta tr, hobs]; rfl
      rw [htr, interp_vis]
      rfl

private inductive interp_bind_rel {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} {S : Type s}
    (f : E ~> itree F) :
    itree F S → itree F S → Prop where
  | refl (x : itree F S) : interp_bind_rel (R := R) f x x
  | main (tr : itree E R) (k : R → itree E S) :
      interp_bind_rel (R := R) f
        (interp f _ (ITree.bind tr k))
        (ITree.bind (interp f _ tr) (fun r => interp f _ (k r)))
  | tau (x y : itree F S) (rel : interp_bind_rel (R := R) f x y) :
      interp_bind_rel (R := R) f (Tau x) (Tau y)
  | bind_clo {U : Type (max e e')} (tr : itree F U) (k₁ k₂ : U → itree F S)
      (rel : ∀ u, interp_bind_rel (R := R) f (k₁ u) (k₂ u)) :
      interp_bind_rel (R := R) f (ITree.bind tr k₁) (ITree.bind tr k₂)

theorem interp_bind {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} {S : Type s}
    (f : E ~> itree F)
    (tr : itree E R) (k : R → itree E S) :
    interp f _ (ITree.bind tr k) =
      ITree.bind (interp f _ tr) (fun r => interp f _ (k r)) := by
  refine PFunctor.M.bisim (interp_bind_rel (R := R) f) ?_ _ _
    (interp_bind_rel.main tr k)
  intro x y hxy
  have same : ∀ z : itree F S,
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧
          ∀ i, interp_bind_rel (R := R) f (fch i) (gch i) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun i => interp_bind_rel.refl (ch i)⟩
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
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_ret_l, interp_ret, bind_ret_l]
          exact same (interp f _ (k₀ a))
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_tau, interp_tau, interp_tau, bind_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => interp f _ (ITree.bind tr' k₀)),
            (fun _ => ITree.bind (interp f _ tr') (fun r => interp f _ (k₀ r))), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact interp_bind_rel.main tr' k₀
      | VisF ev kvis =>
          have htr : tr₀ = Vis ev kvis := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_vis, interp_vis, interp_vis, bind_bind]
          rw [show (fun x =>
                ITree.bind (Tau (interp f _ (kvis (x))))
                (fun r => interp f _ (k₀ r))) =
              (fun x =>
                Tau (ITree.bind (interp f _ (kvis (x)))
                (fun r => interp f _ (k₀ r)))) by
            funext x
            rw [bind_tau]]
          cases hbase : observe (f _ ev) with
          | RetF u =>
              have hbase' : f _ ev = Ret u := by
                rw [itree_eta (f _ ev), hbase]
                rfl
              rw [hbase', bind_ret_l, bind_ret_l]
              refine ⟨ITreeCore.Shape.tau,
                (fun _ => interp f _ (ITree.bind (kvis u) k₀)),
                (fun _ => ITree.bind (interp f _ (kvis u))
                  (fun r => interp f _ (k₀ r))),
                ?_, ?_, ?_⟩
              · unfold Tau go
                rfl
              · unfold Tau go
                rfl
              · intro i
                cases i
                exact interp_bind_rel.main (kvis u) k₀
          | TauF base' =>
              have hbase' : f _ ev = Tau base' := by
                rw [itree_eta (f _ ev), hbase]
                rfl
              rw [hbase', bind_tau, bind_tau]
              refine ⟨ITreeCore.Shape.tau,
                (fun _ => ITree.bind base'
                  (fun x => Tau (interp f _ (ITree.bind (kvis x) k₀)))),
                (fun _ => ITree.bind base'
                  (fun x => Tau (ITree.bind (interp f _ (kvis x))
                    (fun r => interp f _ (k₀ r))))), ?_, ?_, ?_⟩
              · unfold Tau go
                rfl
              · unfold Tau go
                rfl
              · intro i
                cases i
                exact interp_bind_rel.bind_clo base'
                  (fun x =>
                    Tau (interp f _ (ITree.bind (kvis x) k₀)))
                  (fun x =>
                    Tau (ITree.bind (interp f _ (kvis x))
                    (fun r => interp f _ (k₀ r))))
                  (fun x => interp_bind_rel.tau _ _
                    (interp_bind_rel.main (kvis x) k₀))
          | VisF evF kbase =>
              have hbase' : f _ ev = Vis evF kbase := by
                rw [itree_eta (f _ ev), hbase]
                rfl
              rw [hbase', bind_vis, bind_vis]
              refine ⟨ITreeCore.Shape.vis _ evF,
                (fun i => ITree.bind (kbase i)
                  (fun x => Tau (interp f _ (ITree.bind (kvis x) k₀)))),
                (fun i => ITree.bind (kbase i)
                  (fun x => Tau (ITree.bind (interp f _ (kvis x))
                    (fun r => interp f _ (k₀ r))))), ?_, ?_, ?_⟩
              · unfold Vis go
                rfl
              · unfold Vis go
                rfl
              · intro i
                exact interp_bind_rel.bind_clo (kbase i)
                  (fun x =>
                    Tau (interp f _ (ITree.bind (kvis x) k₀)))
                  (fun x =>
                    Tau (ITree.bind (interp f _ (kvis x))
                    (fun r => interp f _ (k₀ r))))
                  (fun x => interp_bind_rel.tau _ _
                    (interp_bind_rel.main (kvis x) k₀))
  | bind_clo tr₀ k₁ k₂ rel ih =>
      cases hobs : observe tr₀ with
      | RetF a =>
          have htr : tr₀ = Ret a := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_ret_l, bind_ret_l]
          exact ih a
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_tau, bind_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => ITree.bind tr' k₁),
            (fun _ => ITree.bind tr' k₂), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact interp_bind_rel.bind_clo tr' k₁ k₂ rel
      | VisF ev kvis =>
          have htr : tr₀ = Vis ev kvis := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_vis, bind_vis]
          refine ⟨ITreeCore.Shape.vis _ ev, (fun i => ITree.bind (kvis i) k₁),
            (fun i => ITree.bind (kvis i) k₂), ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact interp_bind_rel.bind_clo (kvis i) k₁ k₂ rel

private inductive interp_interp_rel {E : iEvent.{e, ev₁}}
    {F : iEvent.{e, ev₂}}
    {G : iEvent.{e, ev₃}}
    {R : Type r} (f : E ~> itree F)
    (g : F ~> itree G) :
    itree G R → itree G R → Prop where
  | refl (x : itree G R) : interp_interp_rel f g x x
  | main (tr : itree E R) :
      interp_interp_rel f g
        (interp g _ (interp f _ tr))
        (interp (fun _ ev => interp g _ (f _ ev)) _ tr)
  | tau (x y : itree G R) (rel : interp_interp_rel f g x y) :
      interp_interp_rel f g (Tau x) (Tau y)
  | bind_clo {U : Type (max e e')} (tr : itree G U) (k₁ k₂ : U → itree G R)
      (rel : ∀ u, interp_interp_rel f g (k₁ u) (k₂ u)) :
      interp_interp_rel f g (ITree.bind tr k₁) (ITree.bind tr k₂)

theorem interp_interp {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {G : iEvent.{e, ev₃}}
    (f : E ~> itree F)
    (g : F ~> itree G)
    {R : Type r} (tr : itree E R) :
    interp g _ (interp f _ tr) =
      interp (fun _ ev => interp g _ (f _ ev)) _ tr := by
  refine PFunctor.M.bisim (interp_interp_rel f g) ?_ _ _
    (interp_interp_rel.main tr)
  intro x y hxy
  have same : ∀ z : itree G R,
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧
          ∀ i, interp_interp_rel f g (fch i) (gch i) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun i => interp_interp_rel.refl (ch i)⟩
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
  | main tr₀ =>
      cases hobs : observe tr₀ with
      | RetF a =>
          have htr : tr₀ = Ret a := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, interp_ret, interp_ret, interp_ret]
          exact same (Ret a)
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, interp_tau, interp_tau, interp_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => interp g _ (interp f _ tr')),
            (fun _ => interp (fun _ ev => interp g _ (f _ ev)) _ tr'), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact interp_interp_rel.main tr'
      | VisF ev k =>
          have htr : tr₀ = Vis ev k := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, interp_vis, interp_bind, interp_vis]
          rw [show (fun x =>
                interp g _ (Tau (interp f _ (k (x)))) ) =
              (fun x =>
                Tau (interp g _ (interp f _ (k (x)))) ) by
            funext x
            rw [interp_tau]]
          cases hbase : observe (interp g _ (f _ ev)) with
          | RetF u =>
              have hbase' : interp g _ (f _ ev) = Ret u := by
                rw [itree_eta (interp g _ (f _ ev)), hbase]
                rfl
              rw [hbase', bind_ret_l, bind_ret_l]
              refine ⟨ITreeCore.Shape.tau,
                (fun _ => interp g _ (interp f _ (k u))),
                (fun _ => interp (fun _ ev => interp g _ (f _ ev)) _ (k u)),
                ?_, ?_, ?_⟩
              · unfold Tau go
                rfl
              · unfold Tau go
                rfl
              · intro i
                cases i
                exact interp_interp_rel.main (k u)
          | TauF base' =>
              have hbase' : interp g _ (f _ ev) = Tau base' := by
                rw [itree_eta (interp g _ (f _ ev)), hbase]
                rfl
              rw [hbase', bind_tau, bind_tau]
              refine ⟨ITreeCore.Shape.tau,
                (fun _ => ITree.bind base'
                  (fun x => Tau (interp g _ (interp f _ (k x))))),
                (fun _ => ITree.bind base'
                  (fun x => Tau (interp (fun _ ev => interp g _ (f _ ev)) _ (k x)))),
                ?_, ?_, ?_⟩
              · unfold Tau go
                rfl
              · unfold Tau go
                rfl
              · intro i
                cases i
                exact interp_interp_rel.bind_clo base'
                  (fun x => Tau (interp g _ (interp f _ (k x))))
                  (fun x => Tau (interp (fun _ ev => interp g _ (f _ ev)) _ (k x)))
                  (fun x => interp_interp_rel.tau _ _
                    (interp_interp_rel.main (k x)))
          | VisF evG kbase =>
              have hbase' : interp g _ (f _ ev) = Vis evG kbase := by
                rw [itree_eta (interp g _ (f _ ev)), hbase]
                rfl
              rw [hbase', bind_vis, bind_vis]
              refine ⟨ITreeCore.Shape.vis _ evG,
                (fun i => ITree.bind (kbase i)
                  (fun x => Tau (interp g _ (interp f _ (k x))))),
                (fun i => ITree.bind (kbase i)
                  (fun x => Tau (interp (fun _ ev => interp g _ (f _ ev)) _ (k x)))),
                ?_, ?_, ?_⟩
              · unfold Vis go
                rfl
              · unfold Vis go
                rfl
              · intro i
                exact interp_interp_rel.bind_clo (kbase i)
                  (fun x => Tau (interp g _ (interp f _ (k x))))
                  (fun x => Tau (interp (fun _ ev => interp g _ (f _ ev)) _ (k x)))
                  (fun x => interp_interp_rel.tau _ _
                    (interp_interp_rel.main (k x)))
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
            exact interp_interp_rel.bind_clo tr' k₁ k₂ rel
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
            exact interp_interp_rel.bind_clo (kvis i) k₁ k₂ rel

private inductive interp_translate_rel {E : iEvent.{e, ev₁}}
    {F : iEvent.{e, ev₂}}
    {G : iEvent.{e, ev₃}}
    {R : Type r} (f : E ~> F)
    (g : F ~> itree G) :
    itree G R → itree G R → Prop where
  | refl (x : itree G R) : interp_translate_rel f g x x
  | main (tr : itree E R) :
      interp_translate_rel f g
        (interp g _ (translate f _ tr))
        (interp (fun _ ev => g _ (f _ ev)) _ tr)
  | tau (x y : itree G R) (rel : interp_translate_rel f g x y) :
      interp_translate_rel f g (Tau x) (Tau y)
  | bind_clo {U : Type (max e e')} (tr : itree G U) (k₁ k₂ : U → itree G R)
      (rel : ∀ u, interp_translate_rel f g (k₁ u) (k₂ u)) :
      interp_translate_rel f g (ITree.bind tr k₁) (ITree.bind tr k₂)

theorem interp_translate {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {G : iEvent.{e, ev₃}} (f : E ~> F)
    (g : F ~> itree G)
    {R : Type r} (tr : itree E R) :
    interp g _ (translate f _ tr) =
      interp (fun _ ev => g _ (f _ ev)) _ tr := by
  refine PFunctor.M.bisim (interp_translate_rel f g) ?_ _ _
    (interp_translate_rel.main tr)
  intro x y hxy
  have same : ∀ z : itree G R,
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧
          ∀ i, interp_translate_rel f g (fch i) (gch i) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun i => interp_translate_rel.refl (ch i)⟩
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
  | main tr₀ =>
      cases hobs : observe tr₀ with
      | RetF a =>
          have htr : tr₀ = Ret a := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, translate_ret, interp_ret, interp_ret]
          exact same (Ret a)
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by rw [itree_eta tr₀, hobs]; rfl
          rw [htr, translate_tau, interp_tau, interp_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => interp g _ (translate f _ tr')),
            (fun _ => interp (fun _ ev => g _ (f _ ev)) _ tr'),
            ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact interp_translate_rel.main tr'
        | VisF ev k =>
            have htr : tr₀ = Vis ev k := by rw [itree_eta tr₀, hobs]; rfl
            rw [htr, translate_vis, interp_vis, interp_vis]
            cases hbase : observe (g _ (f _ ev)) with
          | RetF u =>
              have hbase' : g _ (f _ ev) = Ret u := by
                rw [itree_eta (g _ (f _ ev)), hbase]
                rfl
              rw [hbase', bind_ret_l, bind_ret_l]
              refine ⟨ITreeCore.Shape.tau,
                (fun _ => interp g _ (translate f _ (k u))),
                (fun _ => interp (fun _ ev => g _ (f _ ev)) _
                  (k u)), ?_, ?_, ?_⟩
              · unfold Tau go
                rfl
              · unfold Tau go
                rfl
              · intro i
                cases i
                exact interp_translate_rel.main (k u)
          | TauF base' =>
              have hbase' : g _ (f _ ev) = Tau base' := by
                rw [itree_eta (g _ (f _ ev)), hbase]
                rfl
              rw [hbase', bind_tau, bind_tau]
              refine ⟨ITreeCore.Shape.tau,
                (fun _ => ITree.bind base'
                  (fun x => Tau (interp g _ (translate f _ (k x))))),
                (fun _ => ITree.bind base'
                  (fun x => Tau (interp (fun _ ev => g _ (f _ ev)) _
                    (k x)))), ?_, ?_, ?_⟩
              · unfold Tau go
                rfl
              · unfold Tau go
                rfl
              · intro i
                cases i
                exact interp_translate_rel.bind_clo
                  base'
                  (fun x =>
                    Tau (interp g _ (translate f _ (k x))))
                  (fun x =>
                    Tau (interp (fun _ ev => g _ (f _ ev)) _
                    (k x)))
                  (fun x =>
                    interp_translate_rel.tau _ _
                    (interp_translate_rel.main (k x)))
          | VisF evG kbase =>
              have hbase' : g _ (f _ ev) = Vis evG kbase := by
                rw [itree_eta (g _ (f _ ev)), hbase]
                rfl
              rw [hbase', bind_vis, bind_vis]
              refine ⟨ITreeCore.Shape.vis _ evG,
                (fun i => ITree.bind (kbase i)
                  (fun x => Tau (interp g _ (translate f _ (k x))))),
                (fun i => ITree.bind (kbase i)
                  (fun x => Tau (interp
                    (fun _ ev => g _ (f _ ev)) _
                    (k x)))),
                ?_, ?_, ?_⟩
              · unfold Vis go
                rfl
              · unfold Vis go
                rfl
              · intro i
                exact interp_translate_rel.bind_clo
                  (kbase i)
                  (fun x =>
                    Tau (interp g _ (translate f _ (k x))))
                  (fun x =>
                    Tau (interp
                    (fun _ ev => g _ (f _ ev)) _
                    (k x)))
                  (fun x =>
                    interp_translate_rel.tau _ _
                    (interp_translate_rel.main (k x)))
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
            exact interp_translate_rel.bind_clo tr' k₁ k₂ rel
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
            exact interp_translate_rel.bind_clo (kvis i) k₁ k₂ rel

private inductive interp_iter_rel {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    (f : E ~> itree F) {I : Type i} {A : Type r}
    (t₁ : I → itree E (I ⊕ A)) (t₂ : I → itree F (I ⊕ A)) :
    itree F A → itree F A → Prop where
  | refl (x : itree F A) : interp_iter_rel f t₁ t₂ x x
  | main (idx : I) :
      interp_iter_rel f t₁ t₂
        (interp f _ (ITree.iter t₁ idx))
        (ITree.iter t₂ idx)
  | tau (x y : itree F A) (rel : interp_iter_rel f t₁ t₂ x y) :
      interp_iter_rel f t₁ t₂ (Tau x) (Tau y)
  | bind_clo {U : Type (max i r)} (tr : itree F U) (k₁ k₂ : U → itree F A)
      (rel : ∀ u, interp_iter_rel f t₁ t₂ (k₁ u) (k₂ u)) :
      interp_iter_rel f t₁ t₂ (ITree.bind tr k₁) (ITree.bind tr k₂)

theorem interp_iter' {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    (f : E ~> itree F)
    {I : Type i} {A : Type r}
    (t₁ : I → itree E (I ⊕ A)) (t₂ : I → itree F (I ⊕ A))
    (EQ_t : ∀ i, t₂ i = interp f _ (t₁ i)) :
    ∀ i, interp f _ (ITree.iter t₁ i) = ITree.iter t₂ i := by
  intro idx
  refine PFunctor.M.bisim (interp_iter_rel f t₁ t₂) ?_ _ _
    (interp_iter_rel.main idx)
  intro x y hxy
  have same : ∀ z : itree F A,
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧
          ∀ i, interp_iter_rel f t₁ t₂ (fch i) (gch i) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun i => interp_iter_rel.refl (ch i)⟩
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
  | main idx₀ =>
      rw [unfold_iter, unfold_iter, interp_bind, ← EQ_t idx₀]
      cases hbase : observe (t₂ idx₀) with
      | RetF lr =>
          have hbase' : t₂ idx₀ = Ret lr := by
            rw [itree_eta (t₂ idx₀), hbase]
            rfl
          rw [hbase', bind_ret_l, bind_ret_l]
          cases lr with
          | inl next =>
              change ∃ a fch gch,
                PFunctor.M.dest (interp f _ (Tau (ITree.iter t₁ next))) = ⟨a, fch⟩ ∧
                PFunctor.M.dest (Tau (ITree.iter t₂ next)) = ⟨a, gch⟩ ∧
                  ∀ i, interp_iter_rel f t₁ t₂ (fch i) (gch i)
              rw [interp_tau]
              refine ⟨ITreeCore.Shape.tau,
                (fun _ => interp f _ (ITree.iter t₁ next)),
                (fun _ => ITree.iter t₂ next), ?_, ?_, ?_⟩
              · unfold Tau go
                rfl
              · unfold Tau go
                rfl
              · intro i
                cases i
                exact interp_iter_rel.main next
          | inr a =>
              change ∃ a₁ fch gch,
                PFunctor.M.dest (interp f _ (Ret a)) = ⟨a₁, fch⟩ ∧
                PFunctor.M.dest (Ret a) = ⟨a₁, gch⟩ ∧
                  ∀ i, interp_iter_rel f t₁ t₂ (fch i) (gch i)
              rw [interp_ret]
              exact same (Ret a)
      | TauF base' =>
          have hbase' : t₂ idx₀ = Tau base' := by
            rw [itree_eta (t₂ idx₀), hbase]
            rfl
          rw [hbase', bind_tau, bind_tau]
          refine ⟨ITreeCore.Shape.tau,
            (fun _ => ITree.bind base'
              (fun lr => interp f _ (ITree.on_left lr (fun l => Tau (ITree.iter t₁ l))))),
            (fun _ => ITree.bind base'
              (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter t₂ l)))), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact interp_iter_rel.bind_clo base'
              (fun lr => interp f _ (ITree.on_left lr (fun l => Tau (ITree.iter t₁ l))))
              (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter t₂ l)))
              (fun lr => by
                cases lr with
                | inl next =>
                    simpa [ITree.on_left, interp_tau] using
                      interp_iter_rel.tau _ _ (interp_iter_rel.main next)
                | inr a =>
                    simpa [ITree.on_left, interp_ret] using interp_iter_rel.refl (Ret a))
      | VisF ev kbase =>
          have hbase' : t₂ idx₀ = Vis ev kbase := by
            rw [itree_eta (t₂ idx₀), hbase]
            rfl
          rw [hbase', bind_vis, bind_vis]
          refine ⟨ITreeCore.Shape.vis _ ev,
            (fun i => ITree.bind (kbase i)
              (fun lr => interp f _ (ITree.on_left lr (fun l => Tau (ITree.iter t₁ l))))),
            (fun i => ITree.bind (kbase i)
              (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter t₂ l)))), ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact interp_iter_rel.bind_clo (kbase i)
              (fun lr => interp f _ (ITree.on_left lr (fun l => Tau (ITree.iter t₁ l))))
              (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter t₂ l)))
              (fun lr => by
                cases lr with
                | inl next =>
                    simpa [ITree.on_left, interp_tau] using
                      interp_iter_rel.tau _ _ (interp_iter_rel.main next)
                | inr a =>
                    simpa [ITree.on_left, interp_ret] using interp_iter_rel.refl (Ret a))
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
            exact interp_iter_rel.bind_clo tr' k₁ k₂ rel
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
            exact interp_iter_rel.bind_clo (kvis i) k₁ k₂ rel

theorem interp_iter {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    (f : E ~> itree F)
    {A : Type i} {B : Type r} (t : A → itree E (A ⊕ B)) (a₀ : A) :
    interp f _ (ITree.iter t a₀) =
      ITree.iter (fun a => interp f _ (t a)) a₀ :=
  interp_iter' f t (fun a => interp f _ (t a)) (fun _ => rfl) a₀

end itreeS
