module

public import CRIS.IrisCompat.Std.Countable
public import CRIS.IrisCompat.Std.Orders

/-! String helpers. -/

@[expose] public section

namespace Iris.Std

private theorem char_ofNat_toNat (c : Char) : Char.ofNat c.toNat = c := by
  exact Char.ofNat_toNat c

instance : Countable Char where
  encode c := Countable.encode c.toNat
  decode p := Char.ofNat <$> Countable.decode p
  decode_encode c := by
    rw [Countable.decode_encode]
    change some (Char.ofNat c.toNat) = some c
    rw [char_ofNat_toNat]

namespace Ascii

def is_nat (x : Char) : Option Nat :=
  if x = '0' then some 0
  else if x = '1' then some 1
  else if x = '2' then some 2
  else if x = '3' then some 3
  else if x = '4' then some 4
  else if x = '5' then some 5
  else if x = '6' then some 6
  else if x = '7' then some 7
  else if x = '8' then some 8
  else if x = '9' then some 9
  else none

def is_space (x : Char) : Bool :=
  x == Char.ofNat 9 || x == Char.ofNat 10 || x == Char.ofNat 11 ||
    x == Char.ofNat 12 || x == Char.ofNat 13 || x == ' '

end Ascii

namespace String

abbrev app := _root_.String.append

instance inhabited : Inhabited String := ⟨""⟩

instance : Countable String where
  encode s := Countable.encode s.toList
  decode p := _root_.String.ofList <$> Countable.decode (α := List Char) p
  decode_encode s := by
    simp [Countable.decode_encode, _root_.String.ofList_toList]

abbrev le (s₁ s₂ : String) : Prop := _root_.String.le s₁ s₂

instance le_dec : RelDecision le where
  decide_rel s₁ s₂ := inferInstanceAs (Decidable (_root_.String.le s₁ s₂))

instance le_po : PartialOrder le where
  refl := by
    intro s
    exact Std.le_refl s
  trans := by
    intro s₁ s₂ s₃
    exact _root_.String.le_trans
  antisymm := by
    intro s₁ s₂
    exact _root_.String.le_antisymm

instance le_total : Total le where
  total := _root_.String.le_total

def rev_app (s₁ s₂ : String) : String :=
  _root_.String.ofList (s₁.toList.reverse ++ s₂.toList)

def rev (s : String) : String := rev_app s ""

def option_list {α : Type u} : Option α → List α
  | none => []
  | some x => [x]

def words_go_list : Option String → List Char → List String
  | cur, [] => option_list (rev <$> cur)
  | cur, c :: cs =>
      if Ascii.is_space c then
        option_list (rev <$> cur) ++ words_go_list none cs
      else
        let cur' := some (_root_.String.singleton c ++ cur.getD "")
        words_go_list cur' cs

def words_go (cur : Option String) (s : String) : List String :=
  words_go_list cur s.toList

def words : String → List String :=
  words_go none

/-! ## stdpp-style string lemmas

These mirror the names used in stdpp (which in turn rely on the Coq stdlib).
Internally they delegate to the equivalent Lean 4 stdlib lemmas. -/

theorem app_assoc (s₁ s₂ s₃ : String) : (s₁ ++ s₂) ++ s₃ = s₁ ++ (s₂ ++ s₃) :=
  _root_.String.append_assoc

theorem app_empty_r (s : String) : s ++ "" = s :=
  _root_.String.append_empty

theorem app_empty_l (s : String) : "" ++ s = s :=
  _root_.String.empty_append

theorem length_app (s t : String) : (s ++ t).length = s.length + t.length :=
  _root_.String.length_append s t

instance app_assoc_inst : Assoc (@Eq String) (· ++ ·) where
  assoc x y z := (app_assoc x y z).symm

instance app_left_id : LeftId (@Eq String) "" (· ++ ·) where
  left_id {x} := app_empty_l x

instance app_right_id : RightId (@Eq String) "" (· ++ ·) where
  right_id {x} := app_empty_r x

end String

end Iris.Std

infixr:60 " +:+ " => Iris.Std.String.app
