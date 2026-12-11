module

public import CRIS.IrisCompat.Std.ListTactics

/-! Compatibility module for stdpp's `list_numbers.v`. -/

@[expose] public section

namespace Iris.Std
namespace List

def seqZ (start : Int) : Nat → List Int
  | 0 => []
  | n + 1 => start :: seqZ (start + 1) n

theorem length_seqZ (start : Int) (n : Nat) : (seqZ start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [seqZ, ih]

end List
end Iris.Std
