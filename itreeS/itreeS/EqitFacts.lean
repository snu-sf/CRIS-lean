module

public import itreeS.EqAxiom

@[expose] public section

set_option linter.style.nameCheck false
set_option linter.unusedVariables false

universe e ev r r₁ r₂ s t u₁ u₂

namespace itreeS

theorem eqitF_inv_VisF_r {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    (RR : R₁ → R₂ → Prop) {sim : itree E R₁ → itree E R₂ → Prop}
    (t₁ : itree' E R₁) {X : Type e} (ev : E X) (k₂ : X → itree E R₂) :
    eqitF RR sim t₁ (itreeF.VisF ev k₂) →
      ∃ k₁, t₁ = itreeF.VisF ev k₁ ∧ ∀ v, sim (k₁ v) (k₂ v) := by
  intro h
  cases h with
  | EqVis _ k₁ _ rel => exact ⟨k₁, rfl, rel⟩

theorem eqitF_inv_VisF {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    (RR : R₁ → R₂ → Prop) {sim : itree E R₁ → itree E R₂ → Prop}
    {X : Type e} (ev : E X) (k₁ : X → itree E R₁) (k₂ : X → itree E R₂) :
    eqitF RR sim (itreeF.VisF ev k₁) (itreeF.VisF ev k₂) →
      ∀ x, sim (k₁ x) (k₂ x) := by
  intro h
  cases h with
  | EqVis _ _ _ rel => exact rel

theorem Reflexive_eqitF {E : iEvent.{e, ev}} {R : Type r}
    (sim : itree E R → itree E R → Prop) (h : ∀ x, sim x x) :
    ∀ x, eqitF Eq sim x x := by
  intro x
  cases x with
  | RetF r => exact eqitF.EqRet r r rfl
  | TauF t => constructor; exact h t
  | VisF ev k => constructor; intro x; exact h (k x)

theorem eq_is_bisim {E : iEvent.{e, ev}} {R : Type r} {t₁ t₂ : itree E R} :
    t₁ = t₂ → t₁ ≅ t₂ := by
  intro h
  subst t₂
  refine Paco.paco2_acc (eqit_ (E := E) Eq) (fun x y : itree E R => x = y)
    Paco.Bot2 ?_ t₁ t₁ rfl
  intro rel _ cih tr₁ tr₂ htr
  subst htr
  apply Paco.paco2_fold
  unfold eqit_
  cases observe tr₁ with
  | RetF x =>
      exact eqitF.EqRet x x rfl
  | TauF tr =>
      exact eqitF.EqTau tr tr (Or.inr (cih _ _ rfl))
  | VisF ev k =>
      exact eqitF.EqVis ev k k (fun x => Or.inr (cih _ _ rfl))

theorem itree_eta_ {E : iEvent.{e, ev}} {R : Type r} (t : itree E R) :
    t = go (observe t) := by
  unfold go observe
  rw [ITreeCore.to_from]
  exact (PFunctor.M.mk_dest t).symm

theorem itree_eta {E : iEvent.{e, ev}} {R : Type r} (t : itree E R) :
    t = go (observe t) :=
  itree_eta_ t

theorem simpobs {E : iEvent.{e, ev}} {R : Type r} {ot : itree' E R} {tr : itree E R}
    (h : ot = observe tr) : tr ≅ go ot := by
  subst h
  exact eq_is_bisim (itree_eta tr)

theorem bind_ret_l {E : iEvent.{e, ev}} {R : Type r} {S : Type s}
    (x : R) (k : R → itree E S) :
    ITree.bind (Ret x) k = k x := by
  unfold ITree.bind ITree.subst Ret go
  rw [PFunctor.M.unfold_corec']
  rfl

theorem bind_tau {E : iEvent.{e, ev}} {R : Type r} {U : Type s}
    (tr : itree E U) (k : U → itree E R) :
    ITree.bind (Tau tr) k = Tau (ITree.bind tr k) := by
  unfold ITree.bind ITree.subst Tau go
  rw [PFunctor.M.unfold_corec']
  rfl

theorem bind_vis {E : iEvent.{e, ev}} {V : Type e} {R : Type r} {U : Type s}
    (ev : E V) (ek : V → itree E U) (k : U → itree E R) :
    ITree.bind (Vis ev ek) k = Vis ev (fun x => ITree.bind (ek x) k) := by
  unfold ITree.bind ITree.subst Vis go
  rw [PFunctor.M.unfold_corec']
  rfl

theorem unfold_aloop {E : iEvent.{e, ev}} {A : Type r} {B : Type s}
    (f : A → itree E (A ⊕ B)) (x : A) :
    ITree.iter f x =
      ITree.bind (f x) (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter f l))) := by
  let cont : A ⊕ B → itree E B :=
    fun lr => ITree.on_left lr (fun l => Tau (ITree.iter f l))
  let loop : itree E (A ⊕ B) → itree E B := fun tr =>
    PFunctor.M.corec'
      (fun rec tr =>
        match observe tr with
        | itreeF.RetF (Sum.inl i') =>
            Sum.inr <| ITreeCore.toObj <| itreeF.TauF (rec (f i'))
        | itreeF.RetF (Sum.inr r) =>
            Sum.inr <| ITreeCore.toObj <| itreeF.RetF r
        | itreeF.TauF t =>
            Sum.inr <| ITreeCore.toObj <| itreeF.TauF (rec t)
        | itreeF.VisF ev h =>
            Sum.inr <| ITreeCore.toObj <| itreeF.VisF ev (fun x => rec (h x))) tr
  have hloop_ret_l (a : A) : loop (Ret (Sum.inl a)) = Tau (ITree.iter f a) := by
    unfold loop ITree.iter
    rw [PFunctor.M.unfold_corec']
    rw [show observe (Ret (E := E) (Sum.inl a)) = itreeF.RetF (Sum.inl a) by
      unfold Ret
      rw [observe_go]]
    rfl
  have hloop_ret_r (b : B) : loop (Ret (Sum.inr b)) = Ret b := by
    unfold loop
    rw [PFunctor.M.unfold_corec']
    rw [show observe (Ret (E := E) (Sum.inr b)) = itreeF.RetF (Sum.inr b) by
      unfold Ret
      rw [observe_go]]
    simp [ITreeCore.toObj, Ret, go]
    congr
    funext i
    nomatch i
  have hloop_tau (tr : itree E (A ⊕ B)) : loop (Tau tr) = Tau (loop tr) := by
    unfold loop
    rw [PFunctor.M.unfold_corec']
    change PFunctor.M.mk (ITreeCore.toObj (itreeF.TauF (loop tr))) = Tau (loop tr)
    rfl
  have hloop_vis {X : Type e} (ev : E X) (k : X → itree E (A ⊕ B)) :
      loop (Vis ev k) = Vis ev (fun x => loop (k x)) := by
    unfold loop
    rw [PFunctor.M.unfold_corec']
    rw [show observe (Vis (E := E) ev k) = itreeF.VisF ev k by
      unfold Vis
      rw [observe_go]]
    rfl
  change loop (f x) = ITree.bind (f x) cont
  let Rel : itree E B → itree E B → Prop :=
    fun x y => x = y ∨ ∃ tr : itree E (A ⊕ B), x = loop tr ∧ y = ITree.bind tr cont
  refine PFunctor.M.bisim Rel ?_ _ _ (Or.inr ⟨f x, rfl, rfl⟩)
  intro x y hxy
  have same : ∀ z : itree E B,
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧ ∀ i, Rel (fch i) (gch i) := by
    intro z
    rcases hz : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun _ => Or.inl rfl⟩
  cases hxy with
  | inl h =>
      subst h
      exact same x
  | inr h =>
      rcases h with ⟨tr0, hx, hy⟩
      subst x
      subst y
      cases hobs : observe tr0 with
      | RetF lr =>
          cases lr with
          | inl a =>
              have htr : tr0 = Ret (Sum.inl a) := by
                rw [itree_eta tr0, hobs]
                rfl
              rw [htr, hloop_ret_l, bind_ret_l]
              exact same (Tau (ITree.iter f a))
          | inr b =>
              have htr : tr0 = Ret (Sum.inr b) := by
                rw [itree_eta tr0, hobs]
                rfl
              rw [htr, hloop_ret_r, bind_ret_l]
              exact same (Ret b)
      | TauF t0 =>
          have htr : tr0 = Tau t0 := by
            rw [itree_eta tr0, hobs]
            rfl
          rw [htr, hloop_tau, bind_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => loop t0),
            (fun _ => ITree.bind t0 cont), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact Or.inr ⟨t0, rfl, rfl⟩
      | VisF ev k =>
          have htr : tr0 = Vis ev k := by
            rw [itree_eta tr0, hobs]
            rfl
          rw [htr, hloop_vis, bind_vis]
          refine ⟨ITreeCore.Shape.vis _ ev, (fun i => loop (k i)),
            (fun i => ITree.bind (k i) cont), ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact Or.inr ⟨k i, rfl, rfl⟩

theorem unfold_bind {E : iEvent.{e, ev}} {R : Type r} {S : Type s}
    (tr : itree E R) (k : R → itree E S) :
    ITree.bind tr k =
      match observe tr with
      | itreeF.RetF x => k x
      | itreeF.VisF ev ek => Vis ev (fun x => ITree.bind (ek x) k)
      | itreeF.TauF t => Tau (ITree.bind t k) := by
  cases h : observe tr with
  | RetF x =>
      have ht : tr = Ret x := by rw [itree_eta tr, h]; rfl
      rw [ht, bind_ret_l]
  | TauF t =>
      have ht : tr = Tau t := by rw [itree_eta tr, h]; rfl
      rw [ht, bind_tau]
  | VisF ev ek =>
      have ht : tr = Vis ev ek := by rw [itree_eta tr, h]; rfl
      rw [ht, bind_vis]

theorem bind_trigger {E : iEvent.{e, ev}} {U : Type e} {R : Type r}
    (ev : E U) (k : U → itree E R) :
    ITree.bind (ITree.trigger _ ev) k = Vis ev k := by
  unfold ITree.trigger
  rw [bind_vis]
  simp [bind_ret_l]

theorem unfold_iter {E : iEvent.{e, ev}} {A : Type r} {B : Type s}
    (f : A → itree E (A ⊕ B)) (x : A) :
    ITree.iter f x =
      ITree.bind (f x) (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter f l))) :=
  unfold_aloop f x

theorem bind_ret_r {E : iEvent.{e, ev}} {R : Type r} :
  ∀ tr : itree E R, ITree.bind tr (fun x => Ret x) = tr := by
  intro tr
  let Rel : itree E R → itree E R → Prop :=
    fun x y => x = y ∨ ∃ s : itree E R, x = ITree.bind s (fun x => Ret x) ∧ y = s
  refine PFunctor.M.bisim Rel ?_ _ _ (Or.inr ⟨tr, rfl, rfl⟩)
  intro x y hxy
  have same : ∀ z : itree E R,
      ∃ a f f', PFunctor.M.dest z = ⟨a, f⟩ ∧ PFunctor.M.dest z = ⟨a, f'⟩ ∧
        ∀ i, Rel (f i) (f' i) := by
    intro z
    rcases hz : PFunctor.M.dest z with ⟨a, f⟩
    exact ⟨a, f, f, rfl, rfl, fun _ => Or.inl rfl⟩
  cases hxy with
  | inl h =>
      subst h
      exact same x
  | inr h =>
      rcases h with ⟨s0, hx, hy⟩
      subst x
      subst y
      cases hs : observe s0 with
      | RetF a =>
          have hs' : s0 = Ret a := by
            rw [itree_eta s0, hs]
            rfl
          rw [hs', bind_ret_l]
          exact same (Ret a)
      | TauF t =>
          have hs' : s0 = Tau t := by
            rw [itree_eta s0, hs]
            rfl
          rw [hs', bind_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => ITree.bind t (fun x => Ret x)),
            (fun _ => t), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact Or.inr ⟨t, rfl, rfl⟩
      | VisF ev k =>
          have hs' : s0 = Vis ev k := by
            rw [itree_eta s0, hs]
            rfl
          rw [hs', bind_vis]
          refine ⟨ITreeCore.Shape.vis _ ev, (fun i => ITree.bind (k i) (fun x => Ret x)),
            k, ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact Or.inr ⟨k i, rfl, rfl⟩

theorem bind_bind {E : iEvent.{e, ev}} {R : Type r} {S : Type s} {T : Type t} :
  ∀ (tr : itree E R) (k : R → itree E S) (h : S → itree E T),
    ITree.bind (ITree.bind tr k) h = ITree.bind tr (fun r => ITree.bind (k r) h) := by
  intro tr k h
  let Rel : itree E T → itree E T → Prop :=
    fun x y => x = y ∨
      ∃ (s0 : itree E R) (k0 : R → itree E S) (h0 : S → itree E T),
        x = ITree.bind (ITree.bind s0 k0) h0 ∧
        y = ITree.bind s0 (fun r => ITree.bind (k0 r) h0)
  refine PFunctor.M.bisim Rel ?_ _ _ (Or.inr ⟨tr, k, h, rfl, rfl⟩)
  intro x y hxy
  have same : ∀ z : itree E T,
      ∃ a f f', PFunctor.M.dest z = ⟨a, f⟩ ∧ PFunctor.M.dest z = ⟨a, f'⟩ ∧
        ∀ i, Rel (f i) (f' i) := by
    intro z
    rcases hz : PFunctor.M.dest z with ⟨a, f⟩
    exact ⟨a, f, f, rfl, rfl, fun _ => Or.inl rfl⟩
  cases hxy with
  | inl hxy =>
      subst hxy
      exact same x
  | inr hrel =>
      rcases hrel with ⟨s0, k0, h0, hx, hy⟩
      subst x
      subst y
      cases hs : observe s0 with
      | RetF a =>
          have hs' : s0 = Ret a := by
            rw [itree_eta s0, hs]
            rfl
          rw [hs', bind_ret_l, bind_ret_l]
          exact same (ITree.bind (k0 a) h0)
      | TauF t0 =>
          have hs' : s0 = Tau t0 := by
            rw [itree_eta s0, hs]
            rfl
          rw [hs', bind_tau, bind_tau]
          refine ⟨ITreeCore.Shape.tau, (fun _ => ITree.bind (ITree.bind t0 k0) h0),
            (fun _ => ITree.bind t0 (fun r => ITree.bind (k0 r) h0)), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact Or.inr ⟨t0, k0, h0, rfl, rfl⟩
      | VisF ev kvis =>
          have hs' : s0 = Vis ev kvis := by
            rw [itree_eta s0, hs]
            rfl
          rw [hs', bind_vis, bind_vis]
          refine ⟨ITreeCore.Shape.vis _ ev,
            (fun i => ITree.bind (ITree.bind (kvis i) k0) h0),
            (fun i => ITree.bind (kvis i) (fun r => ITree.bind (k0 r) h0)), ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact Or.inr ⟨kvis i, k0, h0, rfl, rfl⟩

theorem map_map {E : iEvent.{e, ev}} {R : Type r} {S : Type s} {T : Type t}
    (f : R → S) (g : S → T) (tr : itree E R) :
    ITree.map g (ITree.map f tr) = ITree.map (fun x => g (f x)) tr := by
  unfold ITree.map
  rw [bind_bind]
  congr
  funext x
  rw [bind_ret_l]

theorem bind_map {E : iEvent.{e, ev}} {R : Type r} {S : Type s} {T : Type t}
    (f : R → S) (k : S → itree E T) (tr : itree E R) :
    ITree.bind (ITree.map f tr) k = ITree.bind tr (fun x => k (f x)) := by
  unfold ITree.map
  rw [bind_bind]
  congr
  funext x
  rw [bind_ret_l]

theorem map_bind {E : iEvent.{e, ev}} {X : Type r} {Y : Type s} {Z : Type t}
    (tr : itree E X) (k : X → itree E Y) (f : Y → Z) :
    ITree.map f (ITree.bind tr k) = ITree.bind tr (fun x => ITree.map f (k x)) := by
  unfold ITree.map
  rw [bind_bind]

theorem map_ret {E : iEvent.{e, ev}} {A : Type r} {B : Type s} (f : A → B) (a : A) :
    ITree.map f (Ret (E := E) a) = Ret (f a) := by
  unfold ITree.map
  rw [bind_ret_l]

theorem map_tau {E : iEvent.{e, ev}} {A : Type r} {B : Type s} (f : A → B)
    (tr : itree E A) :
    ITree.map f (Tau tr) = Tau (ITree.map f tr) := by
  unfold ITree.map
  rw [bind_tau]

inductive eqit_bind_clo {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    (rel : itree E R₁ → itree E R₂ → Prop) :
    itree E R₁ → itree E R₂ → Prop where
  | pbc_intro_h {U₁ : Type u₁} {U₂ : Type u₂} (RU : U₁ → U₂ → Prop)
      (tr₁ : itree E U₁) (tr₂ : itree E U₂)
      (k₁ : U₁ → itree E R₁) (k₂ : U₂ → itree E R₂)
      (EQT : eqit RU tr₁ tr₂)
      (REL : ∀ u₁ u₂, RU u₁ u₂ → rel (k₁ u₁) (k₂ u₂)) :
      eqit_bind_clo rel (ITree.bind tr₁ k₁) (ITree.bind tr₂ k₂)

theorem eqit_clo_bind {E : iEvent.{e, ev}} {R₁ : Type r₁} {R₂ : Type r₂}
    (RR : R₁ → R₂ → Prop) :
    Paco.LeTrans2 (eqit_bind_clo (E := E) (R₁ := R₁) (R₂ := R₂))
      (Paco.gupaco2 (eqit_ (E := E) RR) id) := by
  intro rel
  apply Paco.gpaco2_cofix (eqit_ (E := E) RR) id (eqit__mono RR) rel rel
    (eqit_bind_clo (E := E) (R₁ := R₁) (R₂ := R₂) rel)
  intro rel' inc cih x y hxy
  cases hxy with
  | pbc_intro_h RU tr₁ tr₂ k₁ k₂ EQT REL =>
      have hstep := Paco.paco2_unfold (eqit_ (E := E) RU) (eqit__mono RU)
        Paco.Bot2 tr₁ tr₂ EQT
      unfold eqit_ at hstep
      generalize hobs₁ : observe tr₁ = ot₁ at hstep
      generalize hobs₂ : observe tr₂ = ot₂ at hstep
      cases hstep with
      | EqRet u₁ u₂ hRU =>
          have htr₁ : tr₁ = Ret u₁ := by
            rw [itree_eta tr₁, hobs₁]
            rfl
          have htr₂ : tr₂ = Ret u₂ := by
            rw [itree_eta tr₂, hobs₂]
            rfl
          rw [htr₁, htr₂, bind_ret_l, bind_ret_l]
          exact Paco.gpaco2_base (eqit_ (E := E) RR) id rel rel' _ _
            (REL u₁ u₂ hRU)
      | EqTau tr₁' tr₂' htr =>
          have hEQT : eqit RU tr₁' tr₂' := by
            cases htr with
            | inl hp => exact hp
            | inr hbot => exact False.elim hbot
          have heq₁ : tr₁ = Tau tr₁' := by
            rw [itree_eta tr₁, hobs₁]
            rfl
          have heq₂ : tr₂ = Tau tr₂' := by
            rw [itree_eta tr₂, hobs₂]
            rfl
          rw [heq₁, heq₂, bind_tau, bind_tau]
          apply Paco.gpaco2_step (eqit_ (E := E) RR) id (eqit__mono RR) rel rel'
          unfold eqit_
          simp [Tau, observe_go]
          exact eqitF.EqTau _ _ (Paco.gpaco2_base (eqit_ (E := E) RR) id
            rel' rel' _ _ (cih _ _
              (eqit_bind_clo.pbc_intro_h RU tr₁' tr₂' k₁ k₂ hEQT REL)))
      | EqVis ev ek₁ ek₂ hks =>
          have heq₁ : tr₁ = Vis ev ek₁ := by
            rw [itree_eta tr₁, hobs₁]
            rfl
          have heq₂ : tr₂ = Vis ev ek₂ := by
            rw [itree_eta tr₂, hobs₂]
            rfl
          rw [heq₁, heq₂, bind_vis, bind_vis]
          apply Paco.gpaco2_step (eqit_ (E := E) RR) id (eqit__mono RR) rel rel'
          unfold eqit_
          simp [Vis, observe_go]
          exact eqitF.EqVis ev _ _ (fun v =>
            Paco.gpaco2_base (eqit_ (E := E) RR) id rel' rel' _ _
              (cih _ _ (eqit_bind_clo.pbc_intro_h RU (ek₁ v) (ek₂ v) k₁ k₂
                (by
                  cases hks v with
                  | inl hp => exact hp
                  | inr hbot => exact False.elim hbot)
                REL)))

theorem eqit_inv_bind_ret {E : iEvent.{e, ev}} {X : Type r} {R : Type s}
  (ma : itree E X) (kb : X → itree E R) (b : R) :
  ITree.bind ma kb = Ret b → ∃ a, ma = Ret a ∧ kb a = Ret b := by
  intro h
  cases hma : observe ma with
  | RetF a =>
      refine ⟨a, ?_, ?_⟩
      · rw [itree_eta ma, hma]
        rfl
      · have hma' : ma = Ret a := by
          rw [itree_eta ma, hma]
          rfl
        rw [hma', bind_ret_l] at h
        exact h
  | TauF t =>
      have hma' : ma = Tau t := by
        rw [itree_eta ma, hma]
        rfl
      rw [hma', bind_tau] at h
      have hc := congrArg observe h
      unfold Tau Ret at hc
      rw [observe_go, observe_go] at hc
      cases hc
  | VisF ev k =>
      have hma' : ma = Vis ev k := by
        rw [itree_eta ma, hma]
        rfl
      rw [hma', bind_vis] at h
      have hc := congrArg observe h
      unfold Vis Ret at hc
      rw [observe_go, observe_go] at hc
      cases hc

theorem eqit_inv_bind_vis {E : iEvent.{e, ev}} {A : Type r} {B : Type s} {X : Type e}
  (ma : itree E A) (kab : A → itree E B) (ev : E X) (kxc : X → itree E B) :
  ITree.bind ma kab = Vis ev kxc →
    (∃ kxa : X → itree E A, ma = Vis ev kxa ∧
      ∀ x, ITree.bind (kxa x) kab = kxc x) ∨
    (∃ a : A, ma = Ret a ∧ kab a = Vis ev kxc) := by
  intro h
  cases hma : observe ma with
  | RetF a =>
      right
      refine ⟨a, ?_, ?_⟩
      · rw [itree_eta ma, hma]
        rfl
      · have hma' : ma = Ret a := by
          rw [itree_eta ma, hma]
          rfl
        rw [hma', bind_ret_l] at h
        exact h
  | TauF t =>
      have hma' : ma = Tau t := by
        rw [itree_eta ma, hma]
        rfl
      rw [hma', bind_tau] at h
      have hc := congrArg observe h
      unfold Tau Vis at hc
      rw [observe_go, observe_go] at hc
      cases hc
  | VisF ev' kxa =>
      have hma' : ma = Vis ev' kxa := by
        rw [itree_eta ma, hma]
        rfl
      rw [hma', bind_vis] at h
      have hc := congrArg observe h
      unfold Vis at hc
      rw [observe_go, observe_go] at hc
      cases hc
      left
      refine ⟨kxa, hma', ?_⟩
      intro x
      rfl

theorem eqit_inv_bind_tau {E : iEvent.{e, ev}} {A : Type r} {B : Type s}
  (ma : itree E A) (kab : A → itree E B) (tc : itree E B) :
  ITree.bind ma kab = Tau tc →
    (∃ ma' : itree E A, ma = Tau ma' ∧ ITree.bind ma' kab = tc) ∨
    (∃ a : A, ma = Ret a ∧ kab a = Tau tc) := by
  intro h
  cases hma : observe ma with
  | RetF a =>
      right
      refine ⟨a, ?_, ?_⟩
      · rw [itree_eta ma, hma]
        rfl
      · have hma' : ma = Ret a := by
          rw [itree_eta ma, hma]
          rfl
        rw [hma', bind_ret_l] at h
        exact h
  | TauF t =>
      left
      refine ⟨t, ?_, ?_⟩
      · rw [itree_eta ma, hma]
        rfl
      · have hma' : ma = Tau t := by
          rw [itree_eta ma, hma]
          rfl
        rw [hma', bind_tau] at h
        have hc := congrArg observe h
        unfold Tau at hc
        rw [observe_go, observe_go] at hc
        cases hc
        rfl
  | VisF ev k =>
      have hma' : ma = Vis ev k := by
        rw [itree_eta ma, hma]
        rfl
      rw [hma', bind_vis] at h
      have hc := congrArg observe h
      unfold Vis Tau at hc
      rw [observe_go, observe_go] at hc
      cases hc

end itreeS
