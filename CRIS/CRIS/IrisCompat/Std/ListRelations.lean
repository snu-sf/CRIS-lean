module

public import CRIS.IrisCompat.Std.ListBasics

/-! Compatibility module for stdpp's `list_relations.v`. -/

@[expose] public section

namespace Iris.Std
namespace List

inductive Forall2 (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {x y xs ys} : R x y → Forall2 R xs ys → Forall2 R (x :: xs) (y :: ys)

theorem Forall2_refl {R : α → α → Prop} (hR : ∀ x, R x x) :
    ∀ xs : List α, Forall2 R xs xs
  | [] => .nil
  | x :: xs => .cons (hR x) (Forall2_refl hR xs)

end List
end Iris.Std
