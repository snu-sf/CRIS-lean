module

public import CRIS.IrisCompat.Std.Base

/-! Function helper compatibility. -/

@[expose] public section

namespace Iris.Std

def fn_insert [DecidableEq A] (a : A) (t : T) (f : A → T) : A → T :=
  fun b => if a = b then t else f b

def fn_alter [DecidableEq A] (g : T → T) (a : A) (f : A → T) : A → T :=
  fun b => if a = b then g (f a) else f b

@[simp]
theorem fn_lookup_insert [DecidableEq A] (f : A → T) (a : A) (t : T) :
    fn_insert a t f a = t := by
  simp [fn_insert]

theorem fn_lookup_insert_rev [DecidableEq A] (f : A → T) (a : A) (t₁ t₂ : T) :
    fn_insert a t₁ f a = t₂ → t₁ = t₂ := by
  intro h
  simp [fn_insert] at h
  exact h

theorem fn_lookup_insert_ne [DecidableEq A] (f : A → T) {a b : A} (t : T) :
    a ≠ b → fn_insert a t f b = f b := by
  intro h
  simp [fn_insert, h]

@[simp]
theorem fn_lookup_alter [DecidableEq A] (g : T → T) (f : A → T) (a : A) :
    fn_alter g a f a = g (f a) := by
  simp [fn_alter]

theorem fn_lookup_alter_ne [DecidableEq A] (g : T → T) (f : A → T) {a b : A} :
    a ≠ b → fn_alter g a f b = f b := by
  intro h
  simp [fn_alter, h]

theorem f_equal {α β : Sort u} {f : α → β} {x y : α} : x = y → f x = f y :=
  congrArg f

theorem f_equal2 {α β γ : Sort u} {f : α → β → γ} {x₁ x₂ : α} {y₁ y₂ : β} :
    x₁ = x₂ → y₁ = y₂ → f x₁ y₁ = f x₂ y₂ := by
  rintro rfl rfl
  rfl

end Iris.Std
