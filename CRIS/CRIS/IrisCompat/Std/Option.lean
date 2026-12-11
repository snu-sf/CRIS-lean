module

public import CRIS.IrisCompat.Std.Base

/-!
stdpp option lemmas and compatibility definitions.
-/

@[expose] public section

namespace Iris.Std

inductive OptionReflect {α : Type u} (P : α → Prop) (Q : Prop) : Option α → Type u
  | some (x : α) : P x → OptionReflect P Q (some x)
  | none : Q → OptionReflect P Q none

theorem None_ne_Some {α : Type u} (x : α) : (none : Option α) ≠ some x := by
  intro h
  cases h

theorem Some_ne_None {α : Type u} (x : α) : some x ≠ (none : Option α) := by
  intro h
  cases h

theorem eq_None_ne_Some {α : Type u} (mx : Option α) :
    (∀ x, mx ≠ some x) ↔ mx = none := by
  cases mx <;> simp [Some_ne_None]

theorem eq_None_ne_Some_1 {α : Type u} (mx : Option α) (x : α) :
    mx = none → mx ≠ some x := by
  intro h
  exact (eq_None_ne_Some mx).mpr h x

theorem eq_None_ne_Some_2 {α : Type u} (mx : Option α) :
    (∀ x, mx ≠ some x) → mx = none :=
  (eq_None_ne_Some mx).mp

instance Some_inj {α : Type u} : Inj (@Eq α) (@Eq (Option α)) (some : α → Option α) where
  inj h := Option.some.inj h

def from_option {α β : Type u} (f : α → β) (default : β) : Option α → β
  | none => default
  | some x => f x

def default {α : Type u} (x : α) : Option α → α :=
  from_option id x

theorem option_eq {α : Type u} (mx my : Option α) :
    mx = my ↔ ∀ x, mx = some x ↔ my = some x := by
  constructor
  · intro h x; cases h; rfl
  · intro h
    cases mx <;> cases my
    · rfl
    · have := (h _).2 rfl; cases this
    · have := (h _).1 rfl; cases this
    · have hs := (h _).1 rfl
      cases hs
      rfl

theorem option_eq_1 {α : Type u} (mx my : Option α) (x : α) :
    mx = my → mx = some x → my = some x := by
  intro h
  cases h
  exact id

theorem option_eq_1_alt {α : Type u} (mx my : Option α) (x : α) :
    mx = my → my = some x → mx = some x := by
  intro h
  cases h
  exact id

def is_Some {α : Type u} (mx : Option α) : Prop := ∃ x, mx = some x

theorem is_Some_alt {α : Type u} (mx : Option α) :
    is_Some mx ↔ match mx with | some _ => True | none => False := by
  cases mx <;> simp [is_Some]

theorem mk_is_Some {α : Type u} {mx : Option α} {x : α} : mx = some x → is_Some mx :=
  fun h => ⟨x, h⟩

theorem is_Some_None {α : Type u} : ¬is_Some (none : Option α) := by
  rintro ⟨_, h⟩
  cases h

instance is_Some_pi {α : Type u} (mx : Option α) : ProofIrrel (is_Some mx) :=
  inferInstance

instance is_Some_dec {α : Type u} (mx : Option α) : Decision (is_Some mx) :=
  match mx with
  | some x => isTrue ⟨x, rfl⟩
  | none => isFalse is_Some_None

theorem eq_None_not_Some {α : Type u} (mx : Option α) : mx = none ↔ ¬is_Some mx := by
  cases mx <;> simp [is_Some]

theorem not_eq_None_Some {α : Type u} (mx : Option α) : mx ≠ none ↔ is_Some mx := by
  cases mx <;> simp [is_Some]

def is_Some_proj {α : Type u} {mx : Option α} : is_Some mx → α :=
  match mx with
  | some x => fun _ => x
  | none => fun h => False.elim (is_Some_None h)

def Some_dec {α : Type u} (mx : Option α) : PSum ({x // mx = some x}) (mx = none) :=
  match mx with
  | some x => PSum.inl ⟨x, rfl⟩
  | none => PSum.inr rfl

inductive OptionForall2 {α β : Type u} (R : α → β → Prop) :
    Option α → Option β → Prop
  | some {x y} : R x y → OptionForall2 R (some x) (some y)
  | none : OptionForall2 R none none

instance option_Forall2_refl {α : Type u} {R : α → α → Prop} [Reflexive R] :
    Reflexive (OptionForall2 R) where
  refl {x} := by
    cases x with
    | none => exact OptionForall2.none
    | some x => exact OptionForall2.some refl

theorem option_Forall2_sym {α : Type u} {R : α → α → Prop}
    (hR : ∀ {x y}, R x y → R y x) {mx my : Option α} :
    OptionForall2 R mx my → OptionForall2 R my mx := by
  intro h
  cases h with
  | some hxy => exact OptionForall2.some (hR hxy)
  | none => exact OptionForall2.none

theorem option_Forall2_trans {α : Type u} {R : α → α → Prop}
    (hR : ∀ {x y z}, R x y → R y z → R x z) {mx my mz : Option α} :
    OptionForall2 R mx my → OptionForall2 R my mz → OptionForall2 R mx mz := by
  intro hxy hyz
  cases hxy with
  | none =>
      cases hyz
      exact OptionForall2.none
  | some hxy' =>
      cases hyz with
      | some hyz' => exact OptionForall2.some (hR hxy' hyz')

theorem option_Forall2_equiv {α : Type u} {R : α → α → Prop} (hR : Equivalence R) :
    Equivalence (OptionForall2 R) := by
  rcases hR with ⟨hrefl, hsymm, htrans⟩
  constructor
  · intro mx
    cases mx with
    | none => exact OptionForall2.none
    | some x => exact OptionForall2.some (hrefl x)
  · intro mx my h
    exact option_Forall2_sym (fun hxy => hsymm hxy) h
  · intro mx my mz hxy hyz
    exact @option_Forall2_trans α R (fun h₁ h₂ => htrans h₁ h₂) mx my mz hxy hyz

def option_relation {α β : Type u} (R : α → β → Prop) (P : α → Prop) (Q : β → Prop) :
    Option α → Option β → Prop
  | some x, some y => R x y
  | some x, none => P x
  | none, some y => Q y
  | none, none => True

theorem option_eq_Forall2 {α : Type u} (mx my : Option α) :
    mx = my ↔ OptionForall2 Eq mx my := by
  constructor
  · intro h; cases h; cases mx <;> constructor <;> rfl
  · intro h
    cases h with
    | some hxy =>
        cases hxy
        rfl
    | none => rfl

theorem option_equiv_Forall2 {α : Type u} (mx my : Option α) :
    mx ≡ my ↔ OptionForall2 Eq mx my :=
  option_eq_Forall2 mx my

theorem None_equiv_eq {α : Type u} (mx : Option α) : mx ≡ none ↔ mx = none :=
  Iff.rfl

theorem Some_equiv_eq {α : Type u} (mx : Option α) (y : α) :
    mx ≡ some y ↔ ∃ y', mx = some y' ∧ y' = y := by
  constructor
  · intro h; exact ⟨y, h, rfl⟩
  · rintro ⟨_, h, rfl⟩; exact h

theorem option_fmap_inj {α β : Type u} (R₁ : α → α → Prop) (R₂ : β → β → Prop)
    (f : α → β) : Inj R₁ R₂ f →
    Inj (OptionForall2 R₁) (OptionForall2 R₂) (Option.map f) := by
  intro hf
  refine ⟨fun {mx my} hmap => ?_⟩
  cases mx with
  | none =>
      cases my with
      | none => exact OptionForall2.none
      | some y => cases hmap
  | some x =>
      cases my with
      | none => cases hmap
      | some y =>
          cases hmap with
          | some hxy => exact OptionForall2.some (hf.inj hxy)

instance option_fmap_eq_inj {α β : Type u} (f : α → β) [hf : Inj (@Eq α) (@Eq β) f] :
    Inj (@Eq (Option α)) (@Eq (Option β)) (Option.map f) where
  inj := by
    intro mx my hmap
    cases mx with
    | none =>
        cases my with
        | none => rfl
        | some y => cases hmap
    | some x =>
        cases my with
        | none => cases hmap
        | some y =>
            simp only [Option.map_some, Option.some.injEq] at hmap
            rw [hf.inj hmap]

instance option_fmap_equiv_inj {α β : Type u} (f : α → β) [Inj (@Eq α) (@Eq β) f] :
    Inj (@Eq (Option α)) (@Eq (Option β)) (Option.map f) :=
  option_fmap_eq_inj f

theorem fmap_is_Some {α β : Type u} (f : α → β) (mx : Option α) :
    is_Some (mx.map f) ↔ is_Some mx := by
  cases mx <;> simp [is_Some]

theorem fmap_Some {α β : Type u} (f : α → β) (mx : Option α) (y : β) :
    mx.map f = some y ↔ ∃ x, mx = some x ∧ y = f x := by
  cases mx with
  | none => simp
  | some x =>
      constructor
      · intro h
        simp at h
        exact ⟨x, rfl, h.symm⟩
      · rintro ⟨x', hx, hy⟩
        cases hx
        simp [hy]

theorem fmap_Some_1 {α β : Type u} (f : α → β) (mx : Option α) (y : β) :
    mx.map f = some y → ∃ x, mx = some x ∧ y = f x :=
  (fmap_Some f mx y).mp

theorem fmap_Some_2 {α β : Type u} (f : α → β) (mx : Option α) (x : α) :
    mx = some x → mx.map f = some (f x) := by
  intro h
  cases h
  rfl

theorem fmap_Some_equiv {α β : Type u} (f : α → β) (mx : Option α) (y : β) :
    mx.map f = some y ↔ ∃ x, mx = some x ∧ y = f x :=
  fmap_Some f mx y

theorem fmap_Some_equiv_1 {α β : Type u} (f : α → β) (mx : Option α) (y : β) :
    mx.map f = some y → ∃ x, mx = some x ∧ y = f x :=
  fmap_Some_1 f mx y

theorem fmap_None {α β : Type u} (f : α → β) (mx : Option α) :
    mx.map f = none ↔ mx = none := by
  cases mx <;> simp

theorem option_fmap_id {α : Type u} (mx : Option α) : mx.map id = mx := by
  cases mx <;> rfl

theorem option_fmap_compose {α β γ : Type u} (f : α → β) (g : β → γ) (mx : Option α) :
    mx.map (g ∘ f) = (mx.map f).map g := by
  cases mx <;> rfl

theorem option_fmap_ext {α β : Type u} (f g : α → β) (mx : Option α)
    (h : ∀ x, f x = g x) : mx.map f = mx.map g := by
  cases mx <;> simp [h]

theorem option_fmap_equiv_ext {α β : Type u} (f g : α → β) (mx : Option α)
    (h : ∀ x, f x = g x) : mx.map f = mx.map g :=
  option_fmap_ext f g mx h

theorem option_fmap_bind {α β γ : Type u} (f : α → β) (g : β → Option γ)
    (mx : Option α) : (mx.map f).bind g = mx.bind (g ∘ f) := by
  cases mx <;> rfl

theorem option_bind_assoc {α β γ : Type u} (f : α → Option β) (g : β → Option γ)
    (mx : Option α) : (mx.bind f).bind g = mx.bind (fun x => (f x).bind g) := by
  cases mx <;> rfl

theorem option_bind_ext {α β : Type u} (f g : α → Option β) (mx my : Option α) :
    (∀ x, f x = g x) → mx = my → mx.bind f = my.bind g := by
  intro hfg hmx
  cases hmx
  cases mx <;> simp [hfg]

theorem option_bind_ext_fun {α β : Type u} (f g : α → Option β) (mx : Option α) :
    (∀ x, f x = g x) → mx.bind f = mx.bind g := by
  intro hfg
  exact option_bind_ext f g mx mx hfg rfl

theorem bind_Some {α β : Type u} (f : α → Option β) (mx : Option α) (y : β) :
    mx.bind f = some y ↔ ∃ x, mx = some x ∧ f x = some y := by
  cases mx <;> simp

theorem bind_Some_equiv {α β : Type u} (f : α → Option β) (mx : Option α) (y : β) :
    mx.bind f = some y ↔ ∃ x, mx = some x ∧ f x = some y :=
  bind_Some f mx y

theorem bind_None {α β : Type u} (f : α → Option β) (mx : Option α) :
    mx.bind f = none ↔ mx = none ∨ ∃ x, mx = some x ∧ f x = none := by
  cases mx <;> simp

theorem bind_with_Some {α : Type u} (mx : Option α) : mx.bind some = mx := by
  cases mx <;> rfl

class Maybe {α β : Type u} (c : α → β) where
  maybe : β → Option α

export Maybe (maybe)

class Maybe2 {α β γ : Type u} (c : α → β → γ) where
  maybe2 : γ → Option (α × β)

export Maybe2 (maybe2)

class Maybe3 {α β γ δ : Type u} (c : α → β → γ → δ) where
  maybe3 : δ → Option (α × β × γ)

export Maybe3 (maybe3)

class Maybe4 {α β γ δ ε : Type u} (c : α → β → γ → δ → ε) where
  maybe4 : ε → Option (α × β × γ × δ)

export Maybe4 (maybe4)

instance maybe_comp {α β γ : Type u} (c₁ : β → γ) (c₂ : α → β)
    [Maybe c₁] [Maybe c₂] : Maybe (c₁ ∘ c₂) where
  maybe x := (maybe c₁ x).bind (maybe c₂)

instance maybe_inl {α β : Type u} : Maybe (@Sum.inl α β) where
  maybe
    | Sum.inl x => some x
    | Sum.inr _ => none

instance maybe_inr {α β : Type u} : Maybe (@Sum.inr α β) where
  maybe
    | Sum.inl _ => none
    | Sum.inr y => some y

instance maybe_Some {α : Type u} : Maybe (@some α) where
  maybe := id

def union_with {α : Type u} (f : α → α → Option α) :
    Option α → Option α → Option α
  | some x, some y => f x y
  | some x, none => some x
  | none, some y => some y
  | none, none => none

def intersection_with {α : Type u} (f : α → α → Option α) :
    Option α → Option α → Option α
  | some x, some y => f x y
  | _, _ => none

def difference_with {α : Type u} (f : α → α → Option α) :
    Option α → Option α → Option α
  | some x, some y => f x y
  | some x, none => some x
  | none, _ => none

instance option_union {α : Type u} : Union (Option α) where
  union := union_with (fun x _ => some x)

instance option_intersection {α : Type u} : Inter (Option α) where
  inter := intersection_with (fun x _ => some x)

instance option_difference {α : Type u} : SDiff (Option α) where
  sdiff := difference_with (fun _ _ => none)

theorem union_Some {α : Type u} (mx my : Option α) (z : α) :
    mx ∪ my = some z ↔ mx = some z ∨ (mx = none ∧ my = some z) := by
  cases mx <;> cases my <;> simp [Union.union, union_with]

@[simp]
theorem union_Some_l {α : Type u} (x : α) (my : Option α) :
    some x ∪ my = some x := by
  cases my <;> rfl

theorem union_Some_r {α : Type u} (mx : Option α) (y : α) :
    mx ∪ some y = some (default y mx) := by
  cases mx <;> rfl

theorem union_None {α : Type u} (mx my : Option α) :
    mx ∪ my = none ↔ mx = none ∧ my = none := by
  cases mx <;> cases my <;> simp [Union.union, union_with]

theorem union_is_Some {α : Type u} (mx my : Option α) :
    is_Some (mx ∪ my) ↔ is_Some mx ∨ is_Some my := by
  cases mx <;> cases my <;> simp [Union.union, union_with, is_Some]

instance option_union_left_id {α : Type u} : LeftId (@Eq (Option α)) none Union.union where
  left_id := by
    intro x
    cases x <;> rfl

instance option_union_right_id {α : Type u} : RightId (@Eq (Option α)) none Union.union where
  right_id := by
    intro x
    cases x <;> rfl

@[simp]
theorem intersection_Some {α : Type u} (mx my : Option α) (x : α) :
    mx ∩ my = some x ↔ mx = some x ∧ is_Some my := by
  cases mx <;> cases my <;> simp [Inter.inter, intersection_with, is_Some]

theorem intersection_is_Some {α : Type u} (mx my : Option α) :
    is_Some (mx ∩ my) ↔ is_Some mx ∧ is_Some my := by
  cases mx <;> cases my <;> simp [Inter.inter, intersection_with, is_Some]

@[simp]
theorem intersection_Some_r {α : Type u} (mx : Option α) (y : α) :
    mx ∩ some y = mx := by
  cases mx <;> rfl

theorem intersection_None {α : Type u} (mx my : Option α) :
    mx ∩ my = none ↔ mx = none ∨ my = none := by
  cases mx <;> cases my <;> simp [Inter.inter, intersection_with]

@[simp]
theorem intersection_None_l {α : Type u} (my : Option α) :
    (none : Option α) ∩ my = none := by
  cases my <;> rfl

@[simp]
theorem intersection_None_r {α : Type u} (mx : Option α) :
    mx ∩ none = none := by
  cases mx <;> rfl

instance option_intersection_right_absorb {α : Type u} :
    RightAbsorb (@Eq (Option α)) none Inter.inter where
  right_absorb := by
    intro x
    cases x <;> rfl

instance option_intersection_left_absorb {α : Type u} :
    LeftAbsorb (@Eq (Option α)) none Inter.inter where
  left_absorb := by
    intro x
    cases x <;> rfl

theorem union_with_None_l {α : Type u} (f : α → α → Option α) (my : Option α) :
    union_with f none my = my := by
  cases my <;> rfl

theorem union_with_None_r {α : Type u} (f : α → α → Option α) (mx : Option α) :
    union_with f mx none = mx := by
  cases mx <;> rfl

instance union_with_left_id {α : Type u} (f : α → α → Option α) :
    LeftId (@Eq (Option α)) none (union_with f) where
  left_id := by
    intro x
    exact union_with_None_l f x

instance union_with_right_id {α : Type u} (f : α → α → Option α) :
    RightId (@Eq (Option α)) none (union_with f) where
  right_id := by
    intro x
    exact union_with_None_r f x

theorem union_with_comm {α : Type u} (f : α → α → Option α)
    [Commutative (@Eq (Option α)) f] :
    Commutative (@Eq (Option α)) (union_with f) where
  comm := by
    intro x y
    cases x <;> cases y <;> simp [union_with, Commutative.comm]

theorem intersection_with_None_l {α : Type u} (f : α → α → Option α) (my : Option α) :
    intersection_with f none my = none := by
  cases my <;> rfl

theorem intersection_with_None_r {α : Type u} (f : α → α → Option α) (mx : Option α) :
    intersection_with f mx none = none := by
  cases mx <;> rfl

instance intersection_with_left_ab {α : Type u} (f : α → α → Option α) :
    LeftAbsorb (@Eq (Option α)) none (intersection_with f) where
  left_absorb := by
    intro x
    exact intersection_with_None_l f x

instance intersection_with_right_ab {α : Type u} (f : α → α → Option α) :
    RightAbsorb (@Eq (Option α)) none (intersection_with f) where
  right_absorb := by
    intro x
    exact intersection_with_None_r f x

theorem intersection_with_comm {α : Type u} (f : α → α → Option α)
    [Commutative (@Eq (Option α)) f] :
    Commutative (@Eq (Option α)) (intersection_with f) where
  comm := by
    intro x y
    cases x <;> cases y <;> simp [intersection_with, Commutative.comm]

theorem difference_with_comm {α : Type u} (f : α → α → Option α)
    [Commutative (@Eq (Option α)) f] :
    Commutative (@Eq (Option α)) (intersection_with f) :=
  intersection_with_comm f

instance difference_with_right_id {α : Type u} (f : α → α → Option α) :
    RightId (@Eq (Option α)) none (difference_with f) where
  right_id := by
    intro x
    cases x <;> rfl

def guard (P : Prop) [Decidable P] : Option (PLift P) :=
  if h : P then some (PLift.up h) else none

theorem option_guard_True {α : Type u} (P : Prop) [Decidable P] (mx : Option α) :
    P → (guard P).bind (fun _ => mx) = mx := by
  intro hP
  simp [guard, hP]

theorem option_guard_True_pi (P : Prop) [Decidable P] [ProofIrrel P] (HP : P) :
    guard P = some (PLift.up HP) := by
  unfold guard
  exact dite_eq_left HP

theorem option_guard_False (P : Prop) [Decidable P] :
    ¬P → guard P = none := by
  intro hP
  simp [guard, hP]

theorem option_guard_iff {α : Type u} (P Q : Prop) [Decidable P] [Decidable Q]
    (mx : Option α) : (P ↔ Q) → (guard P).bind (fun _ => mx) =
      (guard Q).bind (fun _ => mx) := by
  intro h
  by_cases hP : P
  · have hQ : Q := h.mp hP
    simp [guard, hP, hQ]
  · have hQ : ¬Q := fun hQ => hP (h.mpr hQ)
    simp [guard, hP, hQ]

theorem option_guard_decide {α : Type u} (P : Prop) [Decidable P] (mx : Option α) :
    (guard P).bind (fun _ => mx) = if decide P then mx else none := by
  by_cases hP : P <;> simp [guard, hP]

theorem option_guard_bool_decide {α : Type u} (P : Prop) [Decidable P] (mx : Option α) :
    (guard P).bind (fun _ => mx) = if bool_decide P then mx else none :=
  (option_guard_decide P mx).trans (decide_bool_decide P mx none)

/-! ## Decidable equality on `Option` -/

instance option_eq_None_dec {α : Type u} (mx : Option α) : Decision (mx = none) :=
  match mx with
  | some _ => isFalse (Some_ne_None _)
  | none => isTrue rfl

instance option_None_eq_dec {α : Type u} (mx : Option α) : Decision (none = mx) :=
  match mx with
  | some _ => isFalse (None_ne_Some _)
  | none => isTrue rfl

instance option_eq_dec {α : Type u} [dec : EqDecision α] : EqDecision (Option α) := by
  intro mx my
  cases mx with
  | none =>
      cases my with
      | none => exact isTrue rfl
      | some y => exact isFalse (None_ne_Some y)
  | some x =>
      cases my with
      | none => exact isFalse (Some_ne_None x)
      | some y =>
          cases dec x y with
          | isFalse h => exact isFalse (fun heq => h (Option.some.inj heq))
          | isTrue h => exact isTrue (h ▸ rfl)

/-! ## Monadic instances -/

instance option_ret : MRet Option where
  mret := @some

instance option_bind : MBind Option where
  mbind f mx :=
    match mx with
    | some x => f x
    | none => none

instance option_join : MJoin Option where
  mjoin mmx :=
    match mmx with
    | some mx => mx
    | none => none

instance option_fmap : FMapOp Option where
  fmap := @Option.map

instance option_mfail : MThrow Unit Option where
  mthrow _ := none

end Iris.Std

namespace Option

theorem equiv_of_some_equiv_some {α : Type u} {x y : α} (h : some x = some y) : x = y := by
  cases h
  rfl

theorem Forall₂_eq {α : Type u} {mx my : Option α} :
    Iris.Std.OptionForall2 Eq mx my ↔ mx = my := by
  constructor
  · intro h
    cases h with
    | some hxy =>
        cases hxy
        rfl
    | none => rfl
  · intro h; cases h; cases mx <;> constructor <;> rfl

end Option
