module

public import CRIS.IrisCompat.Std.Numbers

/-! stdpp `fin.v` compatibility using Lean's `Fin`. -/

@[expose] public section

namespace Iris.Std

abbrev fin (n : Nat) := Fin n

def fin_to_nat {n : Nat} (i : fin n) : Nat := i.val

abbrev nat_to_fin {n m : Nat} (H : n < m) : fin m := ⟨n, H⟩

namespace fin

def toNat {n : Nat} (i : fin n) : Nat := fin_to_nat i

theorem toNat_lt {n : Nat} (i : fin n) : i.toNat < n := i.isLt

end fin

instance fin_dec {n : Nat} : DecidableEq (fin n) := inferInstance

instance FS_inj {n : Nat} : Inj (@Eq (fin n)) (@Eq (fin (n + 1))) Fin.succ where
  inj := by
    intro i j h
    apply Fin.ext
    exact Nat.succ.inj (by simpa using congrArg Fin.val h)

instance fin_to_nat_inj {n : Nat} : Inj (@Eq (fin n)) (@Eq Nat) fin_to_nat where
  inj := by
    intro i j h
    exact Fin.ext h

theorem fin_to_nat_lt {n : Nat} (i : fin n) : fin_to_nat i < n := i.isLt

theorem fin_to_nat_to_fin (n m : Nat) (H : n < m) : fin_to_nat (nat_to_fin H) = n :=
  rfl

theorem nat_to_fin_to_nat {n : Nat} (i : fin n) (H : fin_to_nat i < n) :
    nat_to_fin H = i := by
  exact Fin.ext rfl

def fin_S_inv {n : Nat} (P : fin (Nat.succ n) → Sort u)
    (H0 : P ⟨0, Nat.succ_pos n⟩) (HS : ∀ i : fin n, P i.succ)
    (i : fin (Nat.succ n)) : P i := by
  refine Fin.cases ?_ ?_ i
  · exact H0
  · intro i
    exact HS i

/-! ## Additional `fin` helpers ported from `stdpp/fin.v` -/

abbrev fin_0_inv {P : fin 0 → Sort u} (i : fin 0) : P i := i.elim0

end Iris.Std
