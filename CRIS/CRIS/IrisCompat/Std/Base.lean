module

public import CRIS.IrisCompat.Std.Classes
public import CRIS.IrisCompat.Std.Decidable
public meta import CRIS.IrisCompat.Std.Decidable
public import CRIS.IrisCompat.Std.TC
public import Iris.Std.Try

/-!
Core stdpp compatibility definitions.

This file collects the small algebraic/typeclass interfaces that are used
throughout stdpp and Iris.  The setoid-free port interprets stdpp equivalence
as Leibniz equality by default.
-/

@[expose] public section

namespace Iris.Std

set_option checkBinderAnnotations false

/-- A sealed value, matching stdpp's `seal` record. -/
structure Seal {α : Sort u} (value : α) where
  val : α
  property : val = value

def «unseal» {α : Sort u} {value : α} (s : Seal value) : α := s.val

theorem seal_eq {α : Sort u} {value : α} (s : Seal value) : «unseal» s = value :=
  s.property

/-- Typeclass-level non-backtracking wrapper.  In Lean this is just a thin
wrapper around the proposition. -/
class TCNoBackTrack (P : Prop) : Prop where
  tc_no_backtrack : P

export TCNoBackTrack (tc_no_backtrack)

instance [h : P] : TCNoBackTrack P where
  tc_no_backtrack := h

/-- Typeclass conditional. -/
class inductive TCIf (P Q R : Prop) : Prop
  | true_intro : P → Q → TCIf P Q R
  | false_intro : R → TCIf P Q R

/-- Typeclass-level conjunction. -/
class inductive TCAnd (P Q : Prop) : Prop
  | intro : P → Q → TCAnd P Q

instance [P] [Q] : TCAnd P Q := TCAnd.intro ‹P› ‹Q›

instance {α : Type u} {P : α → Prop} : TCForall P [] := TCForall.nil
instance {α : Type u} {P : α → Prop} {x : α} {xs : List α} [P x] [TCForall P xs] :
    TCForall P (x :: xs) :=
  TCForall.cons ‹P x› ‹TCForall P xs›

/-- Typeclass-level binary relation over two lists. -/
class inductive TCForall2 {α β : Type u} (P : α → β → Prop) :
    List α → List β → Prop
  | nil : TCForall2 P [] []
  | cons {x y xs ys} : P x y → TCForall2 P xs ys → TCForall2 P (x :: xs) (y :: ys)

instance {α β : Type u} {P : α → β → Prop} : TCForall2 P [] [] := TCForall2.nil
instance {α β : Type u} {P : α → β → Prop} {x : α} {y : β} {xs ys}
    [P x y] [TCForall2 P xs ys] : TCForall2 P (x :: xs) (y :: ys) :=
  TCForall2.cons ‹P x y› ‹TCForall2 P xs ys›

/-- Typeclass-level existential over a list. -/
class inductive TCExists {α : Type u} (P : α → Prop) : List α → Prop
  | cons_hd {x xs} : P x → TCExists P (x :: xs)
  | cons_tl {x xs} : TCExists P xs → TCExists P (x :: xs)

instance (priority := 100) {α : Type u} {P : α → Prop} {x : α} {xs} [P x] :
    TCExists P (x :: xs) :=
  TCExists.cons_hd ‹P x›
instance (priority := 10) {α : Type u} {P : α → Prop} {x : α} {xs} [TCExists P xs] :
    TCExists P (x :: xs) :=
  TCExists.cons_tl ‹TCExists P xs›

/-- Typeclass-level list membership by definitional search. -/
class inductive TCElemOf {α : Type u} (x : α) : List α → Prop
  | here {xs} : TCElemOf x (x :: xs)
  | further {y xs} : TCElemOf x xs → TCElemOf x (y :: xs)

instance {α : Type u} {x : α} {xs} : TCElemOf x (x :: xs) := TCElemOf.here
instance {α : Type u} {x y : α} {xs} [TCElemOf x xs] : TCElemOf x (y :: xs) :=
  TCElemOf.further ‹TCElemOf x xs›

theorem TCEq_eq {α : Sort u} (x y : α) : TCEq x y ↔ x = y := by
  constructor
  · intro h; cases h; rfl
  · intro h; cases h; infer_instance

/-- `TCSimpl x y` records that `y` is the simplification result of `x`.
Lean's simplifier is tactic-driven, so this compatibility layer treats it as
typeclass equality. -/
class TCSimpl {α : Sort u} (x y : α) : Prop where
  out : TCEq x y

instance {α : Sort u} {x : α} : TCSimpl x x where
  out := inferInstance

theorem TCSimpl_eq {α : Sort u} (x y : α) : TCSimpl x y ↔ x = y := by
  constructor
  · intro h; exact (TCEq_eq x y).mp h.out
  · intro h; cases h; infer_instance

/-- Setoid-free stdpp equivalence. -/
class Equiv (α : Sort u) where
  equiv : α → α → Prop

export Equiv (equiv)

infix:50 " ≡ " => Equiv.equiv
infix:50 " ≢ " => fun x y => ¬ Equiv.equiv x y

instance (α : Sort u) : Equiv α where
  equiv := Eq

/-- Marker that an equivalence is Leibniz equality. -/
class LeibnizEquiv (α : Sort u) [Equiv α] : Prop where
  leibniz : ∀ {x y : α}, x ≡ y → x = y

instance (α : Sort u) : LeibnizEquiv α where
  leibniz := id

theorem leibniz_equiv_iff [Equiv α] [LeibnizEquiv α] [Reflexive (equiv (α := α))]
    {x y : α} : x ≡ y ↔ x = y :=
  ⟨LeibnizEquiv.leibniz, fun h => h ▸ refl⟩

class Inj {α β : Sort u} (R : α → α → Prop) (S : β → β → Prop) (f : α → β) :
    Prop where
  inj : ∀ {x y}, S (f x) (f y) → R x y

export Inj (inj)

instance proj1_sig_inj {A : Type u} {P : A → Prop} [∀ x, ProofIrrel (P x)] :
    Inj (@Eq (Subtype P)) (@Eq A) (fun x : Subtype P => x.1) where
  inj h := (sig_eq_pi _ _).mpr h

class Inj2 {α β γ : Sort u} (Rα : α → α → Prop) (Rβ : β → β → Prop)
    (Rγ : γ → γ → Prop) (f : α → β → γ) : Prop where
  inj2 : ∀ {x₁ x₂ y₁ y₂}, Rγ (f x₁ y₁) (f x₂ y₂) → Rα x₁ x₂ ∧ Rβ y₁ y₂

class Cancel {α β : Sort u} (R : β → β → Prop) (f : α → β) (g : β → α) : Prop where
  cancel : ∀ x, R (f (g x)) x

class Surj {α β : Sort u} (R : β → β → Prop) (f : α → β) : Prop where
  surj : ∀ y, ∃ x, R (f x) y

export Surj (surj)

class IdemP {α : Sort u} (R : α → α → Prop) (f : α → α → α) : Prop where
  idemp : ∀ x, R (f x x) x

class Total {α : Sort u} (R : α → α → Prop) : Prop where
  total : ∀ x y, R x y ∨ R y x

def strict {α : Sort u} (R : α → α → Prop) : α → α → Prop :=
  fun x y => R x y ∧ ¬R y x

def fun_map {α α' β β'} (f : α' → α) (g : β → β') (h : α → β) : α' → β' :=
  fun x => g (h (f x))

def zip_with (f : α → β → γ) : List α → List β → List γ
  | x :: xs, y :: ys => f x y :: zip_with f xs ys
  | _, _ => []

def prod_map (f : α → α') (g : β → β') (p : α × β) : α' × β' :=
  (f p.1, g p.2)

def prod_zip (f : α → α' → α'') (g : β → β' → β'') (p : α × β)
    (q : α' × β') : α'' × β'' :=
  (f p.1 q.1, g p.2 q.2)

def prod_swap (p : α × β) : β × α := (p.2, p.1)

def sum_map (f : α → α') (g : β → β') : α ⊕ β → α' ⊕ β'
  | Sum.inl x => Sum.inl (f x)
  | Sum.inr y => Sum.inr (g y)

theorem pair_eq {α β} (a₁ a₂ : α) (b₁ b₂ : β) :
    (a₁, b₁) = (a₂, b₂) ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

instance : Inj2 (@Eq α) (@Eq β) (@Eq (α × β)) (fun a b => (a, b)) where
  inj2 h := pair_eq _ _ _ _ |>.mp h

instance : Inj (@Eq (α × β)) (@Eq (β × α)) (@prod_swap α β) where
  inj {x y} h := by
    rcases x with ⟨a, b⟩
    rcases y with ⟨a', b'⟩
    simp [prod_swap] at h
    exact Prod.ext h.2 h.1

theorem and_wlog_l (P Q : Prop) : (Q → P) → Q → P ∧ Q :=
  fun hpq hq => ⟨hpq hq, hq⟩

theorem and_wlog_r (P Q : Prop) : P → (P → Q) → P ∧ Q :=
  fun hp hpq => ⟨hp, hpq hp⟩

theorem impl_transitive (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) :=
  fun hpq hqr hp => hqr (hpq hp)

theorem or_l (P Q : Prop) : ¬Q → (P ∨ Q ↔ P) :=
  fun hnq => ⟨fun h => h.elim id (fun hq => absurd hq hnq), Or.inl⟩

theorem or_r (P Q : Prop) : ¬P → (P ∨ Q ↔ Q) :=
  fun hnp => ⟨fun h => h.elim (fun hp => absurd hp hnp) id, Or.inr⟩

theorem forall_proper {α : Sort u} (P Q : α → Prop) :
    (∀ x, P x ↔ Q x) → ((∀ x, P x) ↔ (∀ x, Q x)) :=
  fun h => ⟨fun hp x => (h x).mp (hp x), fun hq x => (h x).mpr (hq x)⟩

theorem exist_proper {α : Sort u} (P Q : α → Prop) :
    (∀ x, P x ↔ Q x) → ((∃ x, P x) ↔ (∃ x, Q x)) :=
  fun h => ⟨fun ⟨x, hp⟩ => ⟨x, (h x).mp hp⟩,
            fun ⟨x, hq⟩ => ⟨x, (h x).mpr hq⟩⟩

/-! ## Common properties (typeclasses with stdpp names)

The base Lean infrastructure already supplies `Idempotent`, `Commutative`,
`LeftId`, `RightId`, `Associative`, `Antisymmetric` (in `Classes.lean`).
We add stdpp-style aliases / additional classes here. -/

/-- Commutativity (stdpp name). -/
class Comm {α : Type u} {β : Type v} (R : α → α → Prop) (f : β → β → α) : Prop where
  comm : ∀ x y, R (f x y) (f y x)

/-- Associativity (stdpp name). -/
class Assoc {α : Type u} (R : α → α → Prop) (f : α → α → α) : Prop where
  assoc : ∀ x y z, R (f x (f y z)) (f (f x y) z)

/-- Antisymmetry (stdpp name). -/
class AntiSymm {α : Type u} (R S : α → α → Prop) : Prop where
  anti_symm : ∀ {x y}, S x y → S y x → R x y

/-! ## Leibniz-equality specialised lemmas -/

theorem idemp_L {α : Type u} (f : α → α → α) [IdemP (@Eq α) f] (x : α) : f x x = x :=
  IdemP.idemp x

theorem comm_L {α β : Type u} (f : β → β → α) [Comm (@Eq α) f] (x y : β) : f x y = f y x :=
  Comm.comm x y

theorem assoc_L {α : Type u} (f : α → α → α) [Assoc (@Eq α) f] (x y z : α) :
    f x (f y z) = f (f x y) z := Assoc.assoc x y z

theorem left_absorb_L {α : Type u} (i : α) (f : α → α → α) [LeftAbsorb (@Eq α) i f] (x : α) :
    f i x = i := LeftAbsorb.left_absorb

theorem right_absorb_L {α : Type u} (i : α) (f : α → α → α) [RightAbsorb (@Eq α) i f] (x : α) :
    f x i = i := RightAbsorb.right_absorb

/-! Order classes (`PartialOrder`, `TotalOrder`, `Trichotomy`, etc.) are
provided in `Iris.Std.Orders`. -/

/-! ## Inhabited types -/

/-- stdpp's `Inhabited` is provided via Lean's `Inhabited` class.  This is just
a re-export so the stdpp idiom `populate x` is available. -/
abbrev populate {α : Sort u} (x : α) : Inhabited α := ⟨x⟩

/-! ## Operational typeclasses for sets -/

class EmptyOp (α : Type u) where
  empty : α

instance (priority := low) {α : Type u} [EmptyOp α] : Inhabited α := ⟨EmptyOp.empty⟩

class UnionOp (α : Type u) where
  union : α → α → α

class IntersectionOp (α : Type u) where
  intersection : α → α → α

class DifferenceOp (α : Type u) where
  difference : α → α → α

class SingletonOp (α : Type u) (β : Type v) where
  singleton : α → β

class SubsetEqOp (α : Type u) where
  subseteq : α → α → Prop

class ElemOfOp (α : Type u) (β : Type v) where
  elem_of : α → β → Prop

class DisjointOp (α : Type u) where
  disjoint : α → α → Prop

class DisjUnion (α : Type u) where
  disj_union : α → α → α

class SingletonMS (α : Type u) (β : Type v) where
  singletonMS : α → β

class FilterOp (α : Type u) (β : Type v) where
  filter : ∀ (P : α → Prop) [∀ x, Decidable (P x)], β → β

class UpClose (α : Type u) (β : Type v) where
  up_close : α → β

/-! ## Operational typeclasses for maps -/

class Lookup (K A M : Type u) where
  lookup : K → M → Option A

class LookupTotal (K A M : Type u) where
  lookup_total : K → M → A

class SingletonM (K A M : Type u) where
  singletonM : K → A → M

class Insert (K A M : Type u) where
  insert : K → A → M → M

class DeleteOp (K M : Type u) where
  delete : K → M → M

class Alter (K A M : Type u) where
  alter : (A → A) → K → M → M

class PartialAlter (K A M : Type u) where
  partial_alter : (Option A → Option A) → K → M → M

class Dom (M D : Type u) where
  dom : M → D

class MergeOp (M : Type u → Type u) where
  merge : ∀ {A B C : Type u}, (Option A → Option B → Option C) → M A → M B → M C

class UnionWithOp (A M : Type u) where
  union_with : (A → A → Option A) → M → M → M

class IntersectionWithOp (A M : Type u) where
  intersection_with : (A → A → Option A) → M → M → M

class DifferenceWithOp (A M : Type u) where
  difference_with : (A → A → Option A) → M → M → M

/-! ## Lattice-style classes -/

class SqSubsetEq (α : Type u) where
  sqsubseteq : α → α → Prop

class Meet (α : Type u) where
  meet : α → α → α

class Join (α : Type u) where
  join : α → α → α

class Bottom (α : Type u) where
  bottom : α

class Half (α : Type u) where
  half : α → α

class Lexico (α : Type u) where
  lexico : α → α → Prop

class ScalarMul (N : Type u) (A : Type v) where
  scalar_mul : N → A → A

/-! ## Set / FinSet axioms (stdpp's `Set_` etc.) -/

class SemiSet (α : Type u) (C : Type v) [ElemOfOp α C] [EmptyOp C]
    [SingletonOp α C] [UnionOp C] : Prop where
  not_elem_of_empty : ∀ (x : α), ¬ @ElemOfOp.elem_of α C _ x (@EmptyOp.empty C _)
  elem_of_singleton : ∀ (x y : α),
      @ElemOfOp.elem_of α C _ x (@SingletonOp.singleton α C _ y) ↔ x = y
  elem_of_union : ∀ (X Y : C) (x : α),
      @ElemOfOp.elem_of α C _ x (@UnionOp.union C _ X Y) ↔
        @ElemOfOp.elem_of α C _ x X ∨ @ElemOfOp.elem_of α C _ x Y
  set_eq_ext : ∀ (X Y : C),
      (∀ x, @ElemOfOp.elem_of α C _ x X ↔ @ElemOfOp.elem_of α C _ x Y) → X = Y

class Set_ (α : Type u) (C : Type v)
    [ElemOfOp α C] [EmptyOp C] [SingletonOp α C]
    [UnionOp C] [IntersectionOp C] [DifferenceOp C] : Prop extends SemiSet α C where
  elem_of_intersection : ∀ (X Y : C) (x : α),
    @ElemOfOp.elem_of α C _ x (@IntersectionOp.intersection C _ X Y) ↔
      @ElemOfOp.elem_of α C _ x X ∧ @ElemOfOp.elem_of α C _ x Y
  elem_of_difference : ∀ (X Y : C) (x : α),
    @ElemOfOp.elem_of α C _ x (@DifferenceOp.difference C _ X Y) ↔
      @ElemOfOp.elem_of α C _ x X ∧ ¬ @ElemOfOp.elem_of α C _ x Y

/-! ## Monadic operations (stdpp `MRet`, `MBind`, etc.) -/

class MRet (M : Type u → Type u) where
  mret : ∀ {A}, A → M A

class MBind (M : Type u → Type u) where
  mbind : ∀ {A B}, (A → M B) → M A → M B

class MJoin (M : Type u → Type u) where
  mjoin : ∀ {A}, M (M A) → M A

class FMapOp (M : Type u → Type u) where
  fmap : ∀ {A B}, (A → B) → M A → M B

class OMapOp (M : Type u → Type u) where
  omap : ∀ {A B}, (A → Option B) → M A → M B

class MThrow (E : Type u) (M : Type u → Type u) where
  mthrow : ∀ {A}, E → M A

/-! ## Booleans -/

def bool_le (β1 β2 : Bool) : Prop := (!β1) || β2 = true

theorem andb_True (b1 b2 : Bool) : (b1 && b2 = true) ↔ (b1 = true ∧ b2 = true) := by
  cases b1 <;> cases b2 <;> simp

theorem orb_True (b1 b2 : Bool) : (b1 || b2 = true) ↔ (b1 = true ∨ b2 = true) := by
  cases b1 <;> cases b2 <;> simp

theorem negb_True (b : Bool) : (!b = true) ↔ ¬ (b = true) := by
  cases b <;> simp

theorem Is_true_true (b : Bool) : Is_true b ↔ b = true := by
  rcases b with _ | _ <;> simp [Is_true]

theorem Is_true_true_1 (b : Bool) : Is_true b → b = true := (Is_true_true b).mp
theorem Is_true_true_2 (b : Bool) : b = true → Is_true b := (Is_true_true b).mpr
theorem Is_true_false (b : Bool) : ¬ Is_true b ↔ b = false := by
  cases b <;> simp [Is_true]
theorem Is_true_false_1 (b : Bool) : ¬ Is_true b → b = false := (Is_true_false b).mp
theorem Is_true_false_2 (b : Bool) : b = false → ¬ Is_true b := (Is_true_false b).mpr

/-! ## Sigma types and existential helpers -/

theorem proj1_sig_inj_eq {α : Type u} {P : α → Prop} (x : α) (px : P x) (y : α) (py : P y) :
    (⟨x, px⟩ : Subtype P) = ⟨y, py⟩ → x = y := by
  intro h
  exact Subtype.mk.inj h

def proj1_ex {P : Prop} {Q : P → Prop} (h : ∃ p, Q p) : P :=
  h.choose

def proj2_ex {P : Prop} {Q : P → Prop} (h : ∃ p, Q p) : Q (proj1_ex h) :=
  h.choose_spec

/-! ## Default value via Inhabited -/

abbrev inhabitant {α : Sort u} [Inhabited α] : α := default

/-! ## Currying helpers -/

def uncurry3 {α β γ δ : Type u} (f : α → β → γ → δ) : α × β × γ → δ
  | (a, b, c) => f a b c

def uncurry4 {α β γ δ ε : Type u} (f : α → β → γ → δ → ε) : α × β × γ × δ → ε
  | (a, b, c, d) => f a b c d

def curry3 {α β γ δ : Type u} (f : α × β × γ → δ) (a : α) (b : β) (c : γ) : δ :=
  f (a, b, c)

def curry4 {α β γ δ ε : Type u} (f : α × β × γ × δ → ε) (a : α) (b : β) (c : γ) (d : δ) : ε :=
  f (a, b, c, d)

theorem curry_uncurry {α β γ : Type u} (f : α → β → γ) :
    Function.curry (Function.uncurry f) = f := rfl

theorem uncurry_curry {α β γ : Type u} (f : α × β → γ) (p : α × β) :
    Function.uncurry (Function.curry f) p = f p := by
  rcases p with ⟨a, b⟩; rfl

/-! ## NoDup and elem_of_list -/

inductive NoDup {α : Type u} : List α → Prop
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem NoDup_ListNoDup {α : Type u} (l : List α) : NoDup l ↔ List.Nodup l := by
  constructor
  · intro h
    induction h with
    | nil => exact List.Pairwise.nil
    | cons hx _ ih =>
        refine List.Pairwise.cons ?_ ih
        intro y hy h
        exact hx (h ▸ hy)
  · intro h
    induction l with
    | nil => exact NoDup.nil
    | cons x xs ih =>
        rcases List.pairwise_cons.mp h with ⟨hx, hxs⟩
        refine NoDup.cons ?_ (ih hxs)
        intro hxIn
        exact (hx _ hxIn) rfl

end Iris.Std
