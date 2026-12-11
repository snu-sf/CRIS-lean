module

public import itreeS.Interp
public import itreeS.Subevent

@[expose] public section

set_option linter.style.nameCheck false

universe e e' ev₁ ev₂ r s

namespace itreeS

theorem translate_ret {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (h : E ~> F) (x : R) :
    translate h _ (Ret x) = Ret x := by
  unfold translate Ret go observe
  rw [PFunctor.M.unfold_corec']
  apply congrArg PFunctor.M.mk
  simp [ITreeCore.fromObj, ITreeCore.toObj]
  congr
  funext i
  nomatch i

theorem translate_tau {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (h : E ~> F) (tr : itree E R) :
    translate h _ (Tau tr) = Tau (translate h _ tr) := by
  unfold translate Tau go observe
  rw [PFunctor.M.unfold_corec']
  rw [PFunctor.M.dest_mk]
  rfl

theorem translateD_ret {E : iEvent.{e, ev₁}} {F : Type e' → Type ev₂}
    (h : {X : Type e} → E X → Σ Y : Type e', F Y × (Y → X))
    {R : Type r} {S : Type s} (ret : R → S) (x : R) :
    translateD h ret (Ret x) = Ret (ret x) := by
  unfold translateD Ret go observe
  rw [PFunctor.M.unfold_corec']
  apply congrArg PFunctor.M.mk
  simp [ITreeCore.fromObj, ITreeCore.toObj]
  congr
  funext i
  nomatch i

theorem translateD_tau {E : iEvent.{e, ev₁}} {F : Type e' → Type ev₂}
    (h : {X : Type e} → E X → Σ Y : Type e', F Y × (Y → X))
    {R : Type r} {S : Type s} (ret : R → S) (tr : itree E R) :
    translateD h ret (Tau tr) = Tau (translateD h ret tr) := by
  unfold translateD Tau go observe
  rw [PFunctor.M.unfold_corec']
  rw [PFunctor.M.dest_mk]
  rfl

theorem translate_vis {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (h : E ~> F) {X : Type e} (ev : E X)
    (k : X → itree E R) :
    translate h _ (Vis ev k) =
      Vis (h _ ev) (fun x => translate h _ (k x)) := by
  unfold translate Vis go observe
  rw [PFunctor.M.unfold_corec']
  rw [PFunctor.M.dest_mk]
  rfl

theorem translateD_vis {E : iEvent.{e, ev₁}} {F : Type e' → Type ev₂}
    (h : {X : Type e} → E X → Σ Y : Type e', F Y × (Y → X))
    {R : Type r} {S : Type s} (ret : R → S) {X : Type e} (ev : E X)
    (k : X → itree E R) :
    translateD h ret (Vis ev k) =
      let out := h ev
      Vis out.2.1 (fun x => translateD h ret (k (out.2.2 x))) := by
  unfold translateD Vis go observe
  rw [PFunctor.M.unfold_corec']
  rw [PFunctor.M.dest_mk]
  rfl

theorem translateD_bind {E : iEvent.{e, ev₁}} {F : Type e' → Type ev₂}
    (h : {X : Type e} → E X → Σ Y : Type e', F Y × (Y → X))
    {S : Type s} {R : Type r} {T : Type t}
    (ret : R → T) (tr : itree E S) (k : S → itree E R) :
    translateD h ret (ITree.bind tr k) =
      ITree.bind (translateD h (fun x : S => x) tr)
        (fun x => translateD h ret (k x)) := by
  let Rel : itree F T → itree F T → Prop :=
    fun x y => x = y ∨
      ∃ (tr₀ : itree E S) (k₀ : S → itree E R),
        x = translateD h ret (ITree.bind tr₀ k₀) ∧
        y = ITree.bind (translateD h (fun x : S => x) tr₀)
          (fun x => translateD h ret (k₀ x))
  refine PFunctor.M.bisim Rel ?_ _ _ (Or.inr ⟨tr, k, rfl, rfl⟩)
  intro x y hxy
  have same : ∀ z : itree F T,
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
      rcases hrel with ⟨tr₀, k₀, hx, hy⟩
      subst x
      subst y
      cases hobs : observe tr₀ with
      | RetF a =>
          have htr : tr₀ = Ret a := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_ret_l, translateD_ret, bind_ret_l]
          exact same (translateD h ret (k₀ a))
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_tau, translateD_tau, translateD_tau, bind_tau]
          refine ⟨ITreeCore.Shape.tau,
            (fun _ => translateD h ret (ITree.bind tr' k₀)),
            (fun _ => ITree.bind (translateD h (fun x : S => x) tr')
              (fun x => translateD h ret (k₀ x))), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact Or.inr ⟨tr', k₀, rfl, rfl⟩
      | VisF ev kvis =>
          have htr : tr₀ = Vis ev kvis := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_vis, translateD_vis, translateD_vis, bind_vis]
          let out := h ev
          refine ⟨ITreeCore.Shape.vis out.1 out.2.1,
            (fun i => translateD h ret (ITree.bind (kvis (out.2.2 i)) k₀)),
            (fun i => ITree.bind (translateD h (fun x : S => x) (kvis (out.2.2 i)))
              (fun x => translateD h ret (k₀ x))), ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact Or.inr ⟨kvis (out.2.2 i), k₀, rfl, rfl⟩

theorem translateD_map_ret {E : iEvent.{e, ev₁}} {F : Type e' → Type ev₂}
    (h : {X : Type e} → E X → Σ Y : Type e', F Y × (Y → X))
    {A : Type a} {B : Type b} (f : A → B) (tr : itree E A) :
    ITree.bind (translateD h (fun x : A => x) tr) (fun x => Ret (f x)) =
      translateD h f tr := by
  conv_rhs => rw [← itreeS.bind_ret_r tr]
  rw [translateD_bind]
  simp [itreeS.translateD_ret]

theorem translateD_map_source {E : iEvent.{e, ev₁}} {F : Type e' → Type ev₂}
    (h : {X : Type e} → E X → Σ Y : Type e', F Y × (Y → X))
    {A : Type a} {B : Type b} {C : Type c} (ret : B → C) (f : A → B)
    (tr : itree E A) :
    translateD h ret (ITree.map f tr) = translateD h (fun x => ret (f x)) tr := by
  unfold ITree.map
  rw [translateD_bind]
  simp only [translateD_ret]
  exact translateD_map_ret h (fun x => ret (f x)) tr

theorem unfold_translate {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (h : E ~> F) (tr : itree E R) :
    translate h _ tr =
      translateF h (fun t => translate h _ t) (observe tr) := by
  cases hobs : observe tr with
  | RetF x =>
      have htr : tr = Ret x := by rw [itree_eta tr, hobs]; rfl
      rw [htr, translate_ret]
      rfl
  | TauF t =>
      have htr : tr = Tau t := by rw [itree_eta tr, hobs]; rfl
      rw [htr, translate_tau]
      rfl
  | VisF ev k =>
      have htr : tr = Vis ev k := by rw [itree_eta tr, hobs]; rfl
      rw [htr, translate_vis]
      rfl

theorem translate_bind {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (h : E ~> F) {S : Type s} (tr : itree E S)
    (k : S → itree E R) :
    translate h _ (ITree.bind tr k) =
      ITree.bind (translate h _ tr) (fun x => translate h _ (k x)) := by
  let Rel : itree F R → itree F R → Prop :=
    fun x y => x = y ∨
      ∃ (tr₀ : itree E S) (k₀ : S → itree E R),
        x = translate h _ (ITree.bind tr₀ k₀) ∧
        y = ITree.bind (translate h _ tr₀) (fun x => translate h _ (k₀ x))
  refine PFunctor.M.bisim Rel ?_ _ _ (Or.inr ⟨tr, k, rfl, rfl⟩)
  intro x y hxy
  have same : ∀ z : itree F R,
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
      rcases hrel with ⟨tr₀, k₀, hx, hy⟩
      subst x
      subst y
      cases hobs : observe tr₀ with
      | RetF a =>
          have htr : tr₀ = Ret a := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_ret_l, translate_ret, bind_ret_l]
          exact same (translate h _ (k₀ a))
      | TauF tr' =>
          have htr : tr₀ = Tau tr' := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_tau, translate_tau, translate_tau, bind_tau]
          refine ⟨ITreeCore.Shape.tau,
            (fun _ => translate h _ (ITree.bind tr' k₀)),
            (fun _ => ITree.bind (translate h _ tr')
              (fun x => translate h _ (k₀ x))), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro i
            cases i
            exact Or.inr ⟨tr', k₀, rfl, rfl⟩
      | VisF ev kvis =>
          have htr : tr₀ = Vis ev kvis := by
            rw [itree_eta tr₀, hobs]
            rfl
          rw [htr, bind_vis, translate_vis, translate_vis, bind_vis]
          refine ⟨ITreeCore.Shape.vis _ (h _ ev),
            (fun i => translate h _ (ITree.bind (kvis i) k₀)),
            (fun i => ITree.bind (translate h _ (kvis i))
              (fun x => translate h _ (k₀ x))), ?_, ?_, ?_⟩
          · unfold Vis go
            rfl
          · unfold Vis go
            rfl
          · intro i
            exact Or.inr ⟨kvis i, k₀, rfl, rfl⟩

theorem translate_Vis_inv {E : iEvent.{e, ev₁}} {F : iEvent.{e, ev₂}}
    {R : Type r} (h : E ~> F) {X : Type e} (tr : itree E R)
    (ev' : F X) (k' : X → itree F R) :
    translate h _ tr = Vis ev' k' →
      ∃ (ev : E X) (k : X → itree E R),
        tr = Vis ev k ∧ ev' = h _ ev ∧ ∀ x, k' x = translate h _ (k x) := by
  intro hEq
  cases hobs : observe tr with
  | RetF x =>
      have htr : tr = Ret x := by
        rw [itree_eta tr, hobs]
        rfl
      rw [htr, translate_ret] at hEq
      have hobsEq := congrArg observe hEq
      simp [Ret, Vis, observe_go] at hobsEq
  | TauF tr' =>
      have htr : tr = Tau tr' := by
        rw [itree_eta tr, hobs]
        rfl
      rw [htr, translate_tau] at hEq
      have hobsEq := congrArg observe hEq
      simp [Tau, Vis, observe_go] at hobsEq
  | VisF ev k =>
      have htr : tr = Vis ev k := by
        rw [itree_eta tr, hobs]
        rfl
      rw [htr, translate_vis] at hEq
      have hobsEq := congrArg observe hEq
      simp [Vis, observe_go] at hobsEq
      rcases hobsEq with ⟨rfl, hev, hk⟩
      have hev' : h _ ev = ev' := eq_of_heq hev
      have hk' : (fun x => translate h _ (k x)) = k' := eq_of_heq hk
      subst ev'
      subst k'
      exact ⟨ev, k, htr, rfl, fun _ => rfl⟩

theorem translate_trigger {E F : iEvent.{e, ev₁}} {G : iEvent.{e, ev₂}}
    [E -< F] (X : Type e) (ev : E X) (h : F ~> G) :
    translate h _ (trigger (E := E) (F := F) X ev) =
      Vis (h X (subevent X ev)) (fun x => Ret x) := by
  unfold trigger ITree.trigger
  rw [translate_vis]
  congr
  funext x
  rw [translate_ret]

end itreeS
