module

public import Mathlib.Data.PFunctor.Univariate.M

@[expose] public section

universe uA uB u

namespace PFunctor.M

theorem unfold_corec'_left {P : PFunctor.{uA, uB}} {α : Type u}
    (F : P.M ⊕ α → P (P.M ⊕ α))
    (h_eq : ∀ l, F (.inl l) = ⟨l.dest.1, Sum.inl ∘ l.dest.2⟩) :
    ∀ l, PFunctor.M.corec F (.inl l) = l := by
  intro l
  apply PFunctor.M.bisim (fun t1 t2 => t1 = PFunctor.M.corec _ (Sum.inl t2)) _ _ _ rfl
  intro t1 t2 h
  subst h
  simp only [PFunctor.M.dest_corec, PFunctor.map]
  rw [h_eq]
  obtain ⟨a, g⟩ := t2.dest
  exact ⟨_, _, _, rfl, rfl, fun _ => rfl⟩

theorem unfold_corec' {P : PFunctor.{uA, uB}} {α : Type u}
    (F : ∀ {X : Type (max u uA uB)}, (α → X) → α → P.M ⊕ P X) (x : α) :
    .corec' F x =
      match F (@Sum.inr P.M α) x with
      | .inl l => l
      | .inr ⟨a, g⟩ =>
          .mk ⟨a, fun i =>
            match g i with
            | .inl l => l
            | .inr r => .corec' F r⟩ := by
  conv =>
    lhs
    simp only [PFunctor.M.corec', PFunctor.M.corec₁, PFunctor.M.corec_def,
      PFunctor.map, Sum.bind, Function.id_comp]
  match F (@Sum.inr P.M α) x with
  | .inl v =>
      simp only
      conv =>
        rhs
        rw [← (PFunctor.M.mk_dest v)]
      congr 1
      obtain ⟨a, g⟩ := v.dest
      congr
      funext i
      apply unfold_corec'_left _ (fun _ => rfl)
  | .inr ⟨a, g⟩ =>
      simp only
      congr
      funext i
      simp only [Function.comp, Obj.snd]
      match g i with
      | .inl l =>
          simp only
          apply unfold_corec'_left _ (fun _ => rfl)
      | .inr r =>
          simp only [PFunctor.M.corec', PFunctor.M.corec₁, PFunctor.map, Sum.bind,
            Function.id_comp]
          rfl

end PFunctor.M
