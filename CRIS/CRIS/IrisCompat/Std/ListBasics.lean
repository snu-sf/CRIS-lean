module

public import CRIS.IrisCompat.Std.List

/-! Compatibility module for stdpp's `list_basics.v`. -/

@[expose] public section

namespace Iris.Std
namespace List

/-! ## Notation and helpers

The Lean stdlib's `List` API is used as the backing implementation. We expose
stdpp-style lemma names as thin wrappers. -/

def imap (f : Nat → α → β) (xs : List α) : List β :=
  xs.mapIdx f

/-! ## Length lemmas -/

theorem length_nil : (@List.nil α).length = 0 := rfl

theorem length_cons (x : α) (xs : List α) : (x :: xs).length = xs.length + 1 := rfl

theorem length_app (l1 l2 : List α) : (l1 ++ l2).length = l1.length + l2.length := by
  simp

theorem nil_length_inv {l : List α} : l.length = 0 → l = [] := by
  intro h; cases l <;> simp_all

theorem nil_or_length_pos (l : List α) : l = [] ∨ l.length ≠ 0 := by
  cases l <;> simp

/-! ## Append injectivity / structural lemmas -/

theorem app_nil_l (l : List α) : [] ++ l = l := rfl

theorem app_nil_r (l : List α) : l ++ [] = l := _root_.List.append_nil l

theorem app_assoc (l1 l2 l3 : List α) : (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3) :=
  _root_.List.append_assoc l1 l2 l3

theorem app_nil {l1 l2 : List α} : l1 ++ l2 = [] ↔ l1 = [] ∧ l2 = [] :=
  _root_.List.append_eq_nil_iff

theorem cons_middle (x : α) (l1 l2 : List α) : l1 ++ x :: l2 = l1 ++ [x] ++ l2 := by
  simp

theorem app_inj_1 {l1 k1 l2 k2 : List α} :
    l1.length = k1.length → l1 ++ l2 = k1 ++ k2 → l1 = k1 ∧ l2 = k2 := by
  intro hlen heq
  exact _root_.List.append_inj heq hlen

theorem app_inj_2 {l1 k1 l2 k2 : List α} :
    l2.length = k2.length → l1 ++ l2 = k1 ++ k2 → l1 = k1 ∧ l2 = k2 := by
  intro hlen heq
  exact _root_.List.append_inj' heq hlen

theorem list_app_l_inj {l1 l2 k : List α} : k ++ l1 = k ++ l2 → l1 = l2 :=
  _root_.List.append_cancel_left

theorem list_app_r_inj {l1 l2 k : List α} : l1 ++ k = l2 ++ k → l1 = l2 :=
  _root_.List.append_cancel_right

/-! ## Lookup lemmas -/

theorem lookup_nil (i : Nat) : (@List.nil α)[i]? = none := by
  simp

theorem lookup_lt_isSome {xs : List α} {i : Nat} : xs[i]? ≠ none ↔ i < xs.length := by
  constructor
  · intro h
    by_cases hi : i < xs.length
    · exact hi
    · exact False.elim (h ((_root_.List.getElem?_eq_none_iff).mpr (Nat.le_of_not_gt hi)))
  · intro hi hnone
    rw [_root_.List.getElem?_eq_getElem hi] at hnone
    cases hnone

theorem lookup_lt_Some {l : List α} {i : Nat} {x : α} :
    l[i]? = some x → i < l.length := by
  intro h
  exact (_root_.List.getElem?_eq_some_iff.mp h).1

theorem lookup_lt_is_Some_1 {l : List α} {i : Nat} :
    (∃ x, l[i]? = some x) → i < l.length := by
  intro ⟨_, h⟩
  exact lookup_lt_Some h

theorem lookup_lt_is_Some_2 {l : List α} {i : Nat} :
    i < l.length → ∃ x, l[i]? = some x := by
  intro h
  exact ⟨l[i], _root_.List.getElem?_eq_getElem h⟩

theorem lookup_lt_is_Some {l : List α} {i : Nat} :
    (∃ x, l[i]? = some x) ↔ i < l.length :=
  ⟨lookup_lt_is_Some_1, lookup_lt_is_Some_2⟩

theorem lookup_ge_None {l : List α} {i : Nat} : l[i]? = none ↔ l.length ≤ i :=
  _root_.List.getElem?_eq_none_iff

theorem lookup_ge_None_1 {l : List α} {i : Nat} : l[i]? = none → l.length ≤ i :=
  lookup_ge_None.mp

theorem lookup_ge_None_2 {l : List α} {i : Nat} : l.length ≤ i → l[i]? = none :=
  lookup_ge_None.mpr

theorem lookup_cons_zero (x : α) (l : List α) : (x :: l)[0]? = some x := rfl

theorem lookup_cons_succ (x : α) (l : List α) (i : Nat) :
    (x :: l)[i + 1]? = l[i]? := rfl

theorem lookup_cons_ne_0 {l : List α} {x : α} {i : Nat} :
    i ≠ 0 → (x :: l)[i]? = l[i.pred]? := by
  intro hne
  cases i with
  | zero => exact absurd rfl hne
  | succ k => simp

theorem list_lookup_singleton_zero (x : α) : ([x] : List α)[0]? = some x := rfl

theorem list_lookup_singleton_Some {x : α} {i : Nat} {y : α} :
    ([x] : List α)[i]? = some y ↔ i = 0 ∧ x = y := by
  cases i with
  | zero => exact ⟨fun h => ⟨rfl, by simp at h; exact h⟩, fun ⟨_, h⟩ => by subst h; rfl⟩
  | succ k => simp

theorem list_eq {l1 l2 : List α} (h : ∀ (i : Nat), l1[i]? = l2[i]?) : l1 = l2 :=
  _root_.List.ext_getElem? h

/-! ## Lookup and append -/

theorem lookup_app_l {l1 l2 : List α} {i : Nat} :
    i < l1.length → (l1 ++ l2)[i]? = l1[i]? :=
  _root_.List.getElem?_append_left

theorem lookup_app_l_Some {l1 l2 : List α} {i : Nat} {x : α} :
    l1[i]? = some x → (l1 ++ l2)[i]? = some x := by
  intro h
  rw [lookup_app_l (lookup_lt_Some h), h]

theorem lookup_app_r {l1 l2 : List α} {i : Nat} :
    l1.length ≤ i → (l1 ++ l2)[i]? = l2[i - l1.length]? :=
  _root_.List.getElem?_append_right

theorem lookup_app_Some {l1 l2 : List α} {i : Nat} {x : α} :
    (l1 ++ l2)[i]? = some x ↔
      l1[i]? = some x ∨ l1.length ≤ i ∧ l2[i - l1.length]? = some x := by
  constructor
  · intro h
    rcases Nat.lt_or_ge i l1.length with hlt | hge
    · rw [lookup_app_l hlt] at h; exact Or.inl h
    · rw [lookup_app_r hge] at h
      exact Or.inr ⟨hge, h⟩
  · intro h
    rcases h with h | ⟨hlen, h⟩
    · exact lookup_app_l_Some h
    · rw [lookup_app_r hlen, h]

theorem list_lookup_middle (l1 l2 : List α) (x : α) (n : Nat) :
    n = l1.length → (l1 ++ x :: l2)[n]? = some x := by
  rintro rfl
  rw [lookup_app_r (Nat.le_refl _)]
  simp

/-! ## Reverse lemmas -/

theorem reverse_nil : ([] : List α).reverse = [] := rfl

theorem reverse_singleton (x : α) : [x].reverse = [x] := rfl

theorem reverse_cons (l : List α) (x : α) : (x :: l).reverse = l.reverse ++ [x] := by
  simp

theorem reverse_snoc (l : List α) (x : α) : (l ++ [x]).reverse = x :: l.reverse := by
  simp

theorem reverse_app (l1 l2 : List α) : (l1 ++ l2).reverse = l2.reverse ++ l1.reverse := by
  simp

theorem length_reverse (l : List α) : l.reverse.length = l.length := by simp

theorem reverse_involutive (l : List α) : l.reverse.reverse = l :=
  _root_.List.reverse_reverse l

/-! ## getElem?_map -/

theorem getElem?_map {xs : List α} {i : Nat} {f : α → β} :
    (xs.map f)[i]? = xs[i]?.map f := by
  exact _root_.List.getElem?_map

/-! ## Take/drop lemmas -/

theorem take_drop (i : Nat) (l : List α) : l.take i ++ l.drop i = l :=
  _root_.List.take_append_drop i l

theorem take_0 (l : List α) : l.take 0 = [] := rfl

theorem take_nil (n : Nat) : ([] : List α).take n = [] := by simp

theorem take_ge {l : List α} {n : Nat} : l.length ≤ n → l.take n = l := by
  intro h
  exact _root_.List.take_of_length_le h

theorem drop_0 (l : List α) : l.drop 0 = l := rfl

theorem drop_nil (n : Nat) : ([] : List α).drop n = [] := by simp

theorem drop_ge {l : List α} {n : Nat} : l.length ≤ n → l.drop n = [] := by
  intro h
  exact _root_.List.drop_of_length_le h

theorem drop_all (l : List α) : l.drop l.length = [] :=
  drop_ge (Nat.le_refl _)

theorem length_take (l : List α) (n : Nat) : (l.take n).length = min n l.length := by
  simp

theorem length_drop (l : List α) (n : Nat) : (l.drop n).length = l.length - n := by
  simp

theorem drop_drop (l : List α) (n1 n2 : Nat) : (l.drop n2).drop n1 = l.drop (n2 + n1) := by
  rw [_root_.List.drop_drop]

theorem take_take (l : List α) (n m : Nat) : (l.take m).take n = l.take (min n m) := by
  rw [_root_.List.take_take]

theorem take_idemp (l : List α) (n : Nat) : (l.take n).take n = l.take n := by
  rw [take_take, Nat.min_self]

theorem lookup_take {l : List α} {n i : Nat} (h : i < n) : (l.take n)[i]? = l[i]? := by
  rw [_root_.List.getElem?_take]
  simp [h]

theorem lookup_drop (l : List α) (n i : Nat) : (l.drop n)[i]? = l[n + i]? := by
  rw [_root_.List.getElem?_drop]

/-! ## Last lemmas -/

theorem last_nil : ([] : List α).getLast? = none := rfl

theorem last_singleton (x : α) : ([x] : List α).getLast? = some x := rfl

theorem last_None {l : List α} : l.getLast? = none ↔ l = [] := by
  cases l <;> simp [_root_.List.getLast?]

theorem last_snoc (x : α) (l : List α) : (l ++ [x]).getLast? = some x := by
  rw [_root_.List.getLast?_append]
  simp

/-! ## Head/tail lemmas -/

theorem head_nil : ([] : List α).head? = none := rfl

theorem head_cons (x : α) (l : List α) : (x :: l).head? = some x := rfl

theorem head_None {l : List α} : l.head? = none ↔ l = [] := by
  cases l <;> simp

theorem lookup_tail (l : List α) (i : Nat) : l.tail[i]? = l[i + 1]? := by
  cases l <;> simp

/-! ## Membership / mem lemmas (stdpp's `elem_of`) -/

theorem not_elem_of_nil (x : α) : x ∉ ([] : List α) := by simp

theorem elem_of_nil (x : α) : x ∈ ([] : List α) ↔ False := by simp

theorem elem_of_cons (l : List α) (x y : α) : x ∈ y :: l ↔ x = y ∨ x ∈ l := by
  simp

theorem not_elem_of_cons (l : List α) (x y : α) : x ∉ y :: l ↔ x ≠ y ∧ x ∉ l := by
  simp [not_or]

theorem elem_of_app (l1 l2 : List α) (x : α) : x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2 := by
  simp

theorem not_elem_of_app (l1 l2 : List α) (x : α) : x ∉ l1 ++ l2 ↔ x ∉ l1 ∧ x ∉ l2 := by
  simp [not_or]

theorem elem_of_list_singleton (x y : α) : x ∈ [y] ↔ x = y := by simp

theorem elem_of_reverse (l : List α) (x : α) : x ∈ l.reverse ↔ x ∈ l := by
  simp

theorem elem_of_list_lookup_2 {l : List α} {i : Nat} {x : α} :
    l[i]? = some x → x ∈ l := by
  intro h
  exact _root_.List.mem_of_getElem? h

/-! ## Prefix and lookup -/

/-- If `l₁` is a prefix of `l₂` and the index `i` is in range for `l₁`, then
the lookup at `i` in `l₂` equals the lookup at `i` in `l₁`. -/
theorem prefix_lookup_eq {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : Nat}
    (hi : i < l₁.length) : l₂[i]? = l₁[i]? := by
  obtain ⟨t, rfl⟩ := h
  exact _root_.List.getElem?_append_left hi

/-- If `l₁` is a prefix of `l₂` and `l₁[i]? = some a`, then `l₂[i]? = some a`. -/
theorem prefix_lookup_Some {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : Nat} {a : α}
    (hi : l₁[i]? = some a) : l₂[i]? = some a := by
  have hlt : i < l₁.length := lookup_lt_Some hi
  rw [prefix_lookup_eq h hlt]
  exact hi

end List
end Iris.Std
