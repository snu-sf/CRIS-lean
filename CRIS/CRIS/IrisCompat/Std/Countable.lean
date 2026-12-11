module

public import Iris.Std.Positives
public import CRIS.IrisCompat.Std.Fin
public import CRIS.IrisCompat.Std.ListNumbers

/-! stdpp countability compatibility.

The existing port defines positive binary numbers and the core countability
class in `Iris.Std.Positives`.  This file exposes stdpp-style top-level names.
-/

@[expose] public section

namespace Iris.Std

abbrev Countable (α : Type) := Pos.Countable α

namespace Countable

def encode {α : Type} [Countable α] : α → Pos :=
  Pos.Countable.encode

def decode {α : Type} [Countable α] : Pos → Option α :=
  Pos.Countable.decode

theorem decode_encode {α : Type} [Countable α] (x : α) :
    decode (encode x) = some x :=
  Pos.Countable.decode_encode x

theorem encode_inj {α : Type} [Countable α] : Function.Injective (encode (α := α)) :=
  Pos.encode_inj

end Countable

private theorem pos_succ_toNat (p : Pos) : (Pos.succ p).toNat = p.toNat + 1 := by
  induction p with
  | xH => rfl
  | xO p ih => simp [Pos.succ, Pos.toNat]
  | xI p ih => simp [Pos.succ, Pos.toNat, ih]; omega

private theorem pos_ofNat_toNat (n : Nat) : (Pos.ofNat n).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Pos.ofNat, pos_succ_toNat, ih]

instance : Countable Nat where
  encode := Pos.ofNat
  decode p := some (p.toNat - 1)
  decode_encode n := by
    simp [pos_ofNat_toNat]

instance : Countable Unit where
  encode _ := Pos.P1
  decode _ := some ()
  decode_encode _ := rfl

instance : Countable Bool where
  encode
    | true => Pos.P1
    | false => Pos.P1~0
  decode
    | Pos.xH => some true
    | Pos.xO Pos.xH => some false
    | _ => none
  decode_encode
    | true => rfl
    | false => rfl

instance [Countable α] : Countable (Option α) where
  encode
    | none => Pos.P1
    | some x => (Countable.encode x)~0
  decode
    | Pos.xH => some none
    | Pos.xO p => some <$> Countable.decode p
    | _ => none
  decode_encode
    | none => rfl
    | some x => by simp [Countable.decode_encode]

instance [Countable α] [Countable β] : Countable (Sum α β) where
  encode
    | .inl x => (Countable.encode x)~0
    | .inr y => (Countable.encode y)~1
  decode
    | Pos.xH => none
    | Pos.xO p => Sum.inl <$> Countable.decode p
    | Pos.xI p => Sum.inr <$> Countable.decode p
  decode_encode
    | .inl x => by simp [Countable.decode_encode]
    | .inr y => by simp [Countable.decode_encode]

/-! ## stdpp's `inj_countable` constructors

These let you derive a `Countable` instance for `B` from a `Countable A`
together with an injection-like pair `f : B → A`, `g : A → Option B`. -/

/-- stdpp's `inj_countable`: build a `Countable` instance from a partial
inverse pair. -/
@[reducible] def inj_countable {α β : Type} [Countable α] (f : β → α) (g : α → Option β)
    (fg : ∀ x, g (f x) = some x) : Countable β where
  encode y := Countable.encode (f y)
  decode p := Countable.decode p >>= g
  decode_encode y := by
    simp [Countable.decode_encode, fg]

/-- stdpp's `inj_countable'`: convenience version when `g : α → β` is total. -/
@[reducible] def inj_countable' {α β : Type} [Countable α] (f : β → α) (g : α → β)
    (fg : ∀ x, g (f x) = x) : Countable β :=
  inj_countable f (fun a => some (g a)) (fun x => by simp [fg])

instance [Countable α] [Countable β] : Countable (α × β) :=
  inj_countable
    (fun x => [Sum.inl x.1, Sum.inr x.2])
    (fun xs =>
      match xs with
      | [Sum.inl x, Sum.inr y] => some (x, y)
      | _ => none)
    (by intro x; rfl)

/-! ## Encoding helpers in `Nat` and `Int` -/

/-- stdpp's `encode_nat`: encoding into natural numbers. -/
def encode_nat {α : Type} [Countable α] (x : α) : Nat :=
  (Countable.encode x).toNat - 1

/-- stdpp's `decode_nat`: decoding from natural numbers. -/
def decode_nat {α : Type} [Countable α] (i : Nat) : Option α :=
  Countable.decode (Pos.ofNat i)

/-! ## Empty type -/

instance : Countable Empty where
  encode x := x.elim
  decode _ := none
  decode_encode x := x.elim

end Iris.Std
