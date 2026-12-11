module

public import CRIS.IrisCompat.Std.ListRelations

/-! Compatibility module for stdpp's `list_monad.v`. -/

@[expose] public section

namespace Iris.Std
namespace List

def guard (P : Prop) [Decidable P] : List Unit :=
  if P then [()] else []

theorem bind_nil (f : α → List β) : ([] : List α).flatMap f = [] := rfl

theorem bind_cons (x : α) (xs : List α) (f : α → List β) :
    (x :: xs).flatMap f = f x ++ xs.flatMap f := rfl

end List
end Iris.Std
