module

public import CRIS.IrisCompat.Std.ListMonad

/-! Compatibility module for stdpp's `list_misc.v`. -/

@[expose] public section

namespace Iris.Std
namespace List

/-! ## Auxiliary list utilities -/

/-- `replicate_as xs y` is a list of `xs.length` copies of `y`. -/
def replicate_as (xs : List α) (y : β) : List β :=
  _root_.List.replicate xs.length y

theorem length_replicate_as (xs : List α) (y : β) :
    (replicate_as xs y).length = xs.length := by
  simp [replicate_as]

/-- Resize a list to length `n` by truncating or padding with `y`. -/
def resize (n : Nat) (y : α) (l : List α) : List α :=
  l.take n ++ _root_.List.replicate (n - l.length) y

/-- Find the first index whose element satisfies a decidable predicate. -/
def list_find {α} (P : α → Prop) [DecidablePred P] : List α → Option (Nat × α) :=
  fun l =>
    let rec go : List α → Option (Nat × α)
      | [] => none
      | x :: xs =>
        if _h : P x then some (0, x)
        else (go xs).map (fun p => (p.1 + 1, p.2))
    go l

/-- Mask: apply `f` to elements of `l` where the corresponding bool in `bs` is true. -/
def mask (f : α → α) : List Bool → List α → List α
  | [], l => l
  | _ :: _, [] => []
  | b :: bs, x :: l => (if b then f x else x) :: mask f bs l

/-- Reshape a list of lists with the given chunk sizes (taking from the front). -/
def reshape : List Nat → List α → List (List α)
  | [], _ => []
  | sz :: szs, l => l.take sz :: reshape szs (l.drop sz)

/-! ## Replicate lemmas -/

theorem replicate_zero (x : α) : _root_.List.replicate 0 x = [] := rfl

theorem replicate_succ (n : Nat) (x : α) :
    _root_.List.replicate (n + 1) x = x :: _root_.List.replicate n x := rfl

theorem length_replicate (n : Nat) (x : α) :
    (_root_.List.replicate n x).length = n := by
  simp

theorem replicate_add (n m : Nat) (x : α) :
    _root_.List.replicate (n + m) x =
      _root_.List.replicate n x ++ _root_.List.replicate m x :=
  _root_.List.replicate_append_replicate.symm

theorem lookup_replicate {n : Nat} {x : α} {i : Nat} :
    (_root_.List.replicate n x)[i]? =
      if i < n then some x else none := by
  rw [_root_.List.getElem?_replicate]

theorem lookup_replicate_2 {n : Nat} {x : α} {i : Nat} :
    i < n → (_root_.List.replicate n x)[i]? = some x := by
  intro h
  rw [lookup_replicate]
  simp [h]

theorem take_replicate (n m : Nat) (x : α) :
    (_root_.List.replicate m x).take n = _root_.List.replicate (min n m) x :=
  _root_.List.take_replicate

theorem drop_replicate (n m : Nat) (x : α) :
    (_root_.List.replicate m x).drop n = _root_.List.replicate (m - n) x :=
  _root_.List.drop_replicate

theorem fmap_replicate {f : α → β} (n : Nat) (x : α) :
    (_root_.List.replicate n x).map f = _root_.List.replicate n (f x) := by
  simp

theorem reverse_replicate (n : Nat) (x : α) :
    (_root_.List.replicate n x).reverse = _root_.List.replicate n x := by
  simp

theorem elem_of_replicate {n : Nat} {x y : α} :
    x ∈ _root_.List.replicate n y ↔ x = y ∧ n ≠ 0 := by
  simp [_root_.List.mem_replicate]
  constructor
  · intro ⟨a, b⟩; exact ⟨b, a⟩
  · intro ⟨a, b⟩; exact ⟨b, a⟩

/-! ## Resize lemmas -/

theorem resize_spec (l : List α) (n : Nat) (x : α) :
    resize n x l = l.take n ++ _root_.List.replicate (n - l.length) x := rfl

theorem resize_0 (l : List α) (x : α) : resize 0 x l = [] := by
  simp [resize]

theorem resize_nil (n : Nat) (x : α) :
    resize n x ([] : List α) = _root_.List.replicate n x := by
  simp [resize]

theorem resize_ge (l : List α) (n : Nat) (x : α) :
    l.length ≤ n → resize n x l = l ++ _root_.List.replicate (n - l.length) x := by
  intro h
  simp [resize, _root_.List.take_of_length_le h]

theorem resize_le (l : List α) (n : Nat) (x : α) :
    n ≤ l.length → resize n x l = l.take n := by
  intro h
  rw [resize_spec, Nat.sub_eq_zero_iff_le.mpr h]
  simp

theorem resize_all (l : List α) (x : α) : resize l.length x l = l := by
  rw [resize_le _ _ _ (Nat.le_refl _)]
  simp

theorem length_resize (l : List α) (n : Nat) (x : α) :
    (resize n x l).length = n := by
  simp [resize, _root_.List.length_append, _root_.List.length_take]
  omega

/-! ## Filter lemmas -/

theorem filter_nil (P : α → Bool) :
    ([] : List α).filter P = [] := rfl

theorem filter_cons (P : α → Bool) (x : α) (l : List α) :
    (x :: l).filter P = if P x then x :: l.filter P else l.filter P := by
  rw [_root_.List.filter_cons]

theorem filter_app (P : α → Bool) (l1 l2 : List α) :
    (l1 ++ l2).filter P = l1.filter P ++ l2.filter P := by
  simp

theorem length_filter_le (P : α → Bool) (l : List α) :
    (l.filter P).length ≤ l.length :=
  _root_.List.length_filter_le _ _

theorem mem_filter {P : α → Bool} {l : List α} {x : α} :
    x ∈ l.filter P ↔ x ∈ l ∧ P x := by
  simp [_root_.List.mem_filter, and_comm]

/-! ## foldr / foldl lemmas -/

theorem foldr_nil (f : α → β → β) (b : β) :
    ([] : List α).foldr f b = b := rfl

theorem foldr_cons (f : α → β → β) (b : β) (x : α) (xs : List α) :
    (x :: xs).foldr f b = f x (xs.foldr f b) := rfl

theorem foldr_app (f : α → β → β) (b : β) (l1 l2 : List α) :
    (l1 ++ l2).foldr f b = l1.foldr f (l2.foldr f b) := by
  simp

theorem foldl_nil (f : β → α → β) (b : β) :
    ([] : List α).foldl f b = b := rfl

theorem foldl_cons (f : β → α → β) (b : β) (x : α) (xs : List α) :
    (x :: xs).foldl f b = xs.foldl f (f b x) := rfl

theorem foldl_app (f : β → α → β) (b : β) (l1 l2 : List α) :
    (l1 ++ l2).foldl f b = l2.foldl f (l1.foldl f b) := by
  simp

/-! ## map lemmas -/

theorem map_nil (f : α → β) : ([] : List α).map f = [] := rfl

theorem map_cons (f : α → β) (x : α) (xs : List α) :
    (x :: xs).map f = f x :: xs.map f := rfl

theorem map_app (f : α → β) (l1 l2 : List α) :
    (l1 ++ l2).map f = l1.map f ++ l2.map f := by simp

theorem length_map (f : α → β) (l : List α) :
    (l.map f).length = l.length := by simp

theorem map_id (l : List α) : l.map id = l := by simp

theorem map_map (g : β → γ) (f : α → β) (l : List α) :
    (l.map f).map g = l.map (g ∘ f) := by
  simp

/-! ## zip / zipWith lemmas -/

theorem zip_nil_l (l : List β) : ([] : List α).zip l = [] := rfl

theorem zip_nil_r (l : List α) : l.zip ([] : List β) = [] := by
  cases l <;> rfl

theorem zip_cons_cons (x : α) (xs : List α) (y : β) (ys : List β) :
    (x :: xs).zip (y :: ys) = (x, y) :: xs.zip ys := rfl

theorem length_zip (l : List α) (k : List β) :
    (l.zip k).length = min l.length k.length := by
  simp

theorem zipWith_nil_l (f : α → β → γ) (l : List β) :
    _root_.List.zipWith f [] l = [] := rfl

theorem zipWith_nil_r (f : α → β → γ) (l : List α) :
    _root_.List.zipWith f l [] = [] := by
  cases l <;> rfl

theorem zipWith_cons_cons (f : α → β → γ) (x : α) (xs : List α) (y : β) (ys : List β) :
    _root_.List.zipWith f (x :: xs) (y :: ys) = f x y :: _root_.List.zipWith f xs ys := rfl

theorem length_zipWith (f : α → β → γ) (l : List α) (k : List β) :
    (_root_.List.zipWith f l k).length = min l.length k.length := by
  simp

/-! ## reshape lemmas -/

theorem length_reshape (szs : List Nat) (l : List α) :
    (reshape szs l).length = szs.length := by
  induction szs generalizing l with
  | nil => rfl
  | cons sz szs ih => simp [reshape, ih]

/-! ## sum_list -/

/-- Sum of a list of natural numbers. -/
def sum_list_with (f : α → Nat) (l : List α) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

theorem sum_list_with_nil (f : α → Nat) :
    sum_list_with f [] = 0 := rfl

theorem sum_list_with_cons (f : α → Nat) (x : α) (xs : List α) :
    sum_list_with f (x :: xs) = f x + sum_list_with f xs := rfl

theorem sum_list_with_app (f : α → Nat) (l1 l2 : List α) :
    sum_list_with f (l1 ++ l2) = sum_list_with f l1 + sum_list_with f l2 := by
  induction l1 with
  | nil => simp [sum_list_with]
  | cons x xs ih =>
    show f x + sum_list_with f (xs ++ l2) = (f x + sum_list_with f xs) + sum_list_with f l2
    rw [ih]; omega

end List
end Iris.Std
