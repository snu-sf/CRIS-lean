/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Batteries.Data.List.Perm
public import Mathlib.Data.List.Nodup
public import ClightPlus.CompCert.Coqlib
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert finite maps

The `PTree`, defaulted `PMap`, and integer-indexed `ZMap` fragment of
`CompCert-intptr/lib/Maps.v` used by the concrete memory model.
-/

namespace ClightPlus

namespace PTree

@[rocq_alias PTree.tree]
inductive tree (A : Type) : Type where
  | Leaf
  | Node (l : tree A) (o : Option A) (r : tree A)

export tree (Leaf Node)

@[rocq_alias PTree.t]
abbrev t := tree

@[rocq_alias PTree.empty]
def empty (A : Type) : t A := Leaf

@[rocq_alias PTree.get]
def get {A : Type} : Pos → t A → Option A
  | .xH, Leaf => none
  | .xO _, Leaf => none
  | .xI _, Leaf => none
  | .xH, Node _ o _ => o
  | .xO i, Node l _ _ => get i l
  | .xI i, Node _ _ r => get i r

@[rocq_alias PTree.set]
def set {A : Type} : Pos → A → t A → t A
  | .xH, v, Leaf => Node Leaf (some v) Leaf
  | .xO i, v, Leaf => Node (set i v Leaf) none Leaf
  | .xI i, v, Leaf => Node Leaf none (set i v Leaf)
  | .xH, v, Node l _ r => Node l (some v) r
  | .xO i, v, Node l o r => Node (set i v l) o r
  | .xI i, v, Node l o r => Node l o (set i v r)

@[rocq_alias PTree.remove]
def remove {A : Type} : Pos → t A → t A
  | .xH, Leaf => Leaf
  | .xH, Node Leaf _ Leaf => Leaf
  | .xH, Node l _ r => Node l none r
  | .xO i, Leaf => Leaf
  | .xO i, Node l none Leaf =>
      match remove i l with
      | Leaf => Leaf
      | mm => Node mm none Leaf
  | .xO i, Node l o r => Node (remove i l) o r
  | .xI i, Leaf => Leaf
  | .xI i, Node Leaf none r =>
      match remove i r with
      | Leaf => Leaf
      | mm => Node Leaf none mm
  | .xI i, Node l o r => Node l o (remove i r)

@[rocq_alias PTree.gempty]
theorem gempty {A : Type} (i : Pos) : get i (empty A) = none := by
  cases i <;> rfl

@[rocq_alias PTree.gss]
theorem gss {A : Type} (i : Pos) (x : A) (m : t A) :
    get i (set i x m) = some x := by
  induction i generalizing m with
  | xH => cases m <;> rfl
  | xO i ih => cases m <;> simp [get, set, ih]
  | xI i ih => cases m <;> simp [get, set, ih]

@[rocq_alias PTree.gleaf]
theorem gleaf {A : Type} (i : Pos) : get i (Leaf : t A) = none := gempty i

@[rocq_alias PTree.gso]
theorem gso {A : Type} (i j : Pos) (x : A) (m : t A) (H : i ≠ j) :
    get i (set j x m) = get i m := by
  induction i generalizing j m with
  | xH =>
      cases j <;> cases m <;> simp [get, set] at H ⊢
  | xO i ih =>
      cases j <;> cases m <;> simp [get, set, gleaf] at H ⊢
      all_goals first
        | simpa [gleaf] using (ih _ Leaf H)
        | exact ih _ _ H
  | xI i ih =>
      cases j <;> cases m <;> simp [get, set, gleaf] at H ⊢
      all_goals first
        | simpa [gleaf] using (ih _ Leaf H)
        | exact ih _ _ H

@[rocq_alias PTree.gsspec]
theorem gsspec {A : Type} (i j : Pos) (x : A) (m : t A) :
    get i (set j x m) = if i = j then some x else get i m := by
  by_cases H : i = j
  · subst j
    simp [gss]
  · simp [H, gso i j x m H]

@[rocq_alias PTree.gsident]
theorem gsident {A : Type} (i : Pos) (m : t A) (v : A)
    (GET : get i m = some v) : set i v m = m := by
  induction i generalizing m with
  | xH =>
      cases m <;> simp [get, set] at GET ⊢
      exact GET.symm
  | xO i IH =>
      cases m with
      | Leaf => simp [get] at GET
      | Node l o r =>
          simp only [get, set] at GET ⊢
          rw [IH l GET]
  | xI i IH =>
      cases m with
      | Leaf => simp [get] at GET
      | Node l o r =>
          simp only [get, set] at GET ⊢
          rw [IH r GET]

@[rocq_alias PTree.set2]
theorem set2 {A : Type} (i : Pos) (m : t A) (v1 v2 : A) :
    set i v2 (set i v1 m) = set i v2 m := by
  induction i generalizing m with
  | xH => cases m <;> rfl
  | xO i ih =>
      cases m with
      | Leaf => simp only [set, ih]
      | Node l o r => simp only [set, ih]
  | xI i ih =>
      cases m with
      | Leaf => simp only [set, ih]
      | Node l o r => simp only [set, ih]

@[rocq_alias PTree.Node']
def Node' {A : Type} (l : t A) (x : Option A) (r : t A) : t A :=
  match l, x, r with
  | Leaf, none, Leaf => Leaf
  | _, _, _ => Node l x r

@[rocq_alias PTree.gnode']
theorem gnode' {A : Type} (l r : t A) (x : Option A) (i : Pos) :
    get i (Node' l x r) = get i (Node l x r) := by
  cases l <;> cases x <;> cases r <;> cases i <;>
    simp [Node', get, gleaf]

private theorem remove_xH_node {A : Type} (l r : t A) (o : Option A) :
    remove Pos.xH (Node l o r) = Node' l none r := by
  cases l <;> cases r <;> rfl

private theorem remove_xO_node {A : Type} (i : Pos)
    (l r : t A) (o : Option A) :
    remove (Pos.xO i) (Node l o r) = Node' (remove i l) o r := by
  cases o <;> cases r <;> simp only [remove] <;>
    generalize RESULT : remove i l = q <;> cases q <;> rfl

private theorem remove_xI_node {A : Type} (i : Pos)
    (l r : t A) (o : Option A) :
    remove (Pos.xI i) (Node l o r) = Node' l o (remove i r) := by
  cases l with
  | Leaf =>
      cases o with
      | none =>
          simp only [remove]
          cases remove i r <;> rfl
      | some x => rfl
  | Node ll lo lr => rfl

@[rocq_alias PTree.rleaf]
theorem rleaf {A : Type} (i : Pos) : remove i (Leaf : t A) = Leaf := by
  cases i <;> rfl

@[rocq_alias PTree.grs]
theorem grs {A : Type} (i : Pos) (m : t A) :
    get i (remove i m) = none := by
  induction i generalizing m with
  | xH =>
      cases m with
      | Leaf => rfl
      | Node l o r =>
          rw [remove_xH_node, gnode']
          rfl
  | xO i ih =>
      cases m with
      | Leaf => rfl
      | Node l o r =>
          rw [remove_xO_node, gnode']
          exact ih l
  | xI i ih =>
      cases m with
      | Leaf => rfl
      | Node l o r =>
          rw [remove_xI_node, gnode']
          exact ih r

@[rocq_alias PTree.gro]
theorem gro {A : Type} (i j : Pos) (m : t A) (NE : i ≠ j) :
    get i (remove j m) = get i m := by
  induction i generalizing j m with
  | xH =>
      cases j with
      | xH => exact (NE rfl).elim
      | xO j =>
          cases m with
          | Leaf => rfl
          | Node l o r =>
              rw [remove_xO_node, gnode']
              rfl
      | xI j =>
          cases m with
          | Leaf => rfl
          | Node l o r =>
              rw [remove_xI_node, gnode']
              rfl
  | xO i ih =>
      cases j with
      | xH =>
          cases m with
          | Leaf => rfl
          | Node l o r =>
              rw [remove_xH_node, gnode']
              rfl
      | xO j =>
          have NE' : i ≠ j := by
            intro SAME
            apply NE
            rw [SAME]
          cases m with
          | Leaf => rfl
          | Node l o r =>
              rw [remove_xO_node, gnode']
              exact ih j l NE'
      | xI j =>
          cases m with
          | Leaf => rfl
          | Node l o r =>
              rw [remove_xI_node, gnode']
              rfl
  | xI i ih =>
      cases j with
      | xH =>
          cases m with
          | Leaf => rfl
          | Node l o r =>
              rw [remove_xH_node, gnode']
              rfl
      | xO j =>
          cases m with
          | Leaf => rfl
          | Node l o r =>
              rw [remove_xO_node, gnode']
              rfl
      | xI j =>
          have NE' : i ≠ j := by
            intro SAME
            apply NE
            rw [SAME]
          cases m with
          | Leaf => rfl
          | Node l o r =>
              rw [remove_xI_node, gnode']
              exact ih j r NE'

@[rocq_alias PTree.grspec]
theorem grspec {A : Type} (i j : Pos) (m : t A) :
    get i (remove j m) = if i = j then none else get i m := by
  by_cases SAME : i = j
  · subst j
    simp only [if_pos, grs]
  · rw [if_neg SAME]
    exact gro i j m SAME

@[rocq_alias PTree.xcombine_l]
def xcombine_l {A C : Type} (f : Option A → Option C) : t A → t C
  | Leaf => Leaf
  | Node l o r => Node' (xcombine_l f l) (f o) (xcombine_l f r)

@[rocq_alias PTree.xgcombine_l]
theorem xgcombine_l {A C : Type} (f : Option A → Option C)
    (Hnone : f none = none) (m : t A) (i : Pos) :
    get i (xcombine_l f m) = f (get i m) := by
  induction m generalizing i with
  | Leaf => cases i <;> simp [xcombine_l, get, Hnone]
  | Node l o r ihl ihr =>
      rw [xcombine_l, gnode']
      cases i with
      | xI i => exact ihr i
      | xO i => exact ihl i
      | xH => rfl

@[rocq_alias PTree.xcombine_r]
def xcombine_r {B C : Type} (f : Option B → Option C) : t B → t C
  | Leaf => Leaf
  | Node l o r => Node' (xcombine_r f l) (f o) (xcombine_r f r)

@[rocq_alias PTree.xgcombine_r]
theorem xgcombine_r {B C : Type} (f : Option B → Option C)
    (Hnone : f none = none) (m : t B) (i : Pos) :
    get i (xcombine_r f m) = f (get i m) := by
  induction m generalizing i with
  | Leaf => cases i <;> simp [xcombine_r, get, Hnone]
  | Node l o r ihl ihr =>
      rw [xcombine_r, gnode']
      cases i with
      | xI i => exact ihr i
      | xO i => exact ihl i
      | xH => rfl

@[rocq_alias PTree.combine]
def combine {A B C : Type} (f : Option A → Option B → Option C) :
    t A → t B → t C
  | Leaf, m2 => xcombine_r (f none) m2
  | m1@(Node l1 o1 r1), m2 =>
      match m2 with
      | Leaf => xcombine_l (fun o => f o none) m1
      | Node l2 o2 r2 =>
          Node' (combine f l1 l2) (f o1 o2) (combine f r1 r2)

@[rocq_alias PTree.gcombine]
theorem gcombine {A B C : Type} (f : Option A → Option B → Option C)
    (Hnone : f none none = none) (m1 : t A) (m2 : t B) (i : Pos) :
    get i (combine f m1 m2) = f (get i m1) (get i m2) := by
  induction m1 generalizing m2 i with
  | Leaf =>
      simp only [combine]
      simpa only [gleaf] using xgcombine_r (f none) Hnone m2 i
  | Node l1 o1 r1 ihl ihr =>
      cases m2 with
      | Leaf =>
          simp only [combine]
          simpa only [gleaf] using
            xgcombine_l (fun o => f o none) Hnone _ i
      | Node l2 o2 r2 =>
          rw [combine, gnode']
          cases i <;> simp only [get] <;> first | apply ihl | apply ihr | rfl

@[rocq_alias PTree.bempty]
def bempty {A : Type} : t A → Bool
  | Leaf => true
  | Node l none r => bempty l && bempty r
  | Node _ (some _) _ => false

@[rocq_alias PTree.beq]
def beq {A : Type} (beqA : A → A → Bool) : t A → t A → Bool
  | Leaf, m2 => bempty m2
  | m1, Leaf => bempty m1
  | Node l1 o1 r1, Node l2 o2 r2 =>
      (match o1, o2 with
       | none, none => true
       | some y1, some y2 => beqA y1 y2
       | _, _ => false) && beq beqA l1 l2 && beq beqA r1 r2

@[rocq_alias PTree.bempty_correct]
theorem bempty_correct {A : Type} (m : t A) :
    bempty m = true ↔ ∀ x, get x m = none := by
  induction m with
  | Leaf =>
      constructor
      · intro _ x
        exact gleaf x
      · intro _
        rfl
  | Node l o r IHL IHR =>
      cases o with
      | some a =>
          constructor
          · intro H
            contradiction
          · intro H
            have := H Pos.xH
            contradiction
      | none =>
          constructor
          · intro H x
            have BOTH : bempty l = true ∧ bempty r = true := by
              simpa only [bempty, Bool.and_eq_true] using H
            cases x with
            | xH => rfl
            | xO x => exact IHL.mp BOTH.1 x
            | xI x => exact IHR.mp BOTH.2 x
          · intro H
            simp only [bempty, Bool.and_eq_true]
            constructor
            · apply IHL.mpr
              intro x
              exact H (Pos.xO x)
            · apply IHR.mpr
              intro x
              exact H (Pos.xI x)

@[rocq_alias PTree.beq_correct]
theorem beq_correct {A : Type} (beqA : A → A → Bool) (m1 m2 : t A) :
    beq beqA m1 m2 = true ↔
      ∀ x,
        match get x m1, get x m2 with
        | none, none => True
        | some y1, some y2 => beqA y1 y2 = true
        | _, _ => False := by
  induction m1 generalizing m2 with
  | Leaf =>
      simp only [beq]
      rw [bempty_correct]
      constructor
      · intro H x
        rw [gleaf, H x]
        trivial
      · intro H x
        specialize H x
        rw [gleaf] at H
        cases GET : get x m2 <;> simp_all
  | Node l1 o1 r1 IHL IHR =>
      cases m2 with
      | Leaf =>
          simp only [beq]
          rw [bempty_correct]
          constructor
          · intro H x
            rw [H x, gleaf]
            trivial
          · intro H x
            specialize H x
            rw [gleaf] at H
            cases GET : get x (Node l1 o1 r1) <;> simp_all
      | Node l2 o2 r2 =>
          simp only [beq]
          constructor
          · intro H x
            simp only [Bool.and_eq_true] at H
            rcases H with ⟨⟨Hroot, Hleft⟩, Hright⟩
            have HL := IHL l2 |>.mp Hleft
            have HR := IHR r2 |>.mp Hright
            cases x with
            | xO x => exact HL x
            | xI x => exact HR x
            | xH =>
                cases o1 with
                | none =>
                    cases o2 with
                    | none => trivial
                    | some _ => cases Hroot
                | some a =>
                    cases o2 with
                    | none => cases Hroot
                    | some b => exact Hroot
          · intro H
            simp only [Bool.and_eq_true]
            constructor
            · constructor
              · specialize H Pos.xH
                cases o1 with
                | none =>
                    cases o2 with
                    | none => rfl
                    | some _ => exact H.elim
                | some a =>
                    cases o2 with
                    | none => exact H.elim
                    | some b => exact H
              · apply (IHL l2).mpr
                intro x
                exact H (Pos.xO x)
            · apply (IHR r2).mpr
              intro x
              exact H (Pos.xI x)

def selectAux {A B : Type} (pred : Pos → A → Option B) :
    t A → (Pos → Pos) → Option B
  | Leaf, _ => none
  | Node l o r, rebuild =>
      match selectAux pred l (fun p => rebuild (.xO p)) with
      | some b => some b
      | none =>
          match o.bind (pred (rebuild .xH)) with
          | some b => some b
          | none => selectAux pred r (fun p => rebuild (.xI p))

@[rocq_alias PTree.select]
def select {A B : Type} (pred : Pos → A → Option B) (m : t A) : Option B :=
  selectAux pred m id

private theorem selectAux_some {A B : Type}
    (pred : Pos → A → Option B) (m : t A) (rebuild : Pos → Pos) (b : B)
    (H : selectAux pred m rebuild = some b) :
    ∃ i a, get i m = some a ∧ pred (rebuild i) a = some b := by
  induction m generalizing rebuild with
  | Leaf =>
      simp [selectAux] at H
  | Node l o r IHl IHr =>
      simp only [selectAux] at H
      cases Hl : selectAux pred l (fun p => rebuild (.xO p)) with
      | some b' =>
          rw [Hl] at H
          cases H
          obtain ⟨i, a, Hget, Hpred⟩ := IHl _ Hl
          exact ⟨.xO i, a, Hget, Hpred⟩
      | none =>
          rw [Hl] at H
          cases o with
          | none =>
              simp only [Option.bind_none] at H
              obtain ⟨i, a, Hget, Hpred⟩ := IHr _ H
              exact ⟨.xI i, a, Hget, Hpred⟩
          | some a =>
              simp only [Option.bind_some] at H
              cases Hp : pred (rebuild .xH) a with
              | some b' =>
                  rw [Hp] at H
                  cases H
                  exact ⟨.xH, a, rfl, Hp⟩
              | none =>
                  rw [Hp] at H
                  obtain ⟨i, a', Hget, Hpred⟩ := IHr _ H
                  exact ⟨.xI i, a', Hget, Hpred⟩

private theorem selectAux_none {A B : Type}
    (pred : Pos → A → Option B) (m : t A) (rebuild : Pos → Pos)
    (H : selectAux pred m rebuild = none) :
    ∀ i a, get i m = some a → pred (rebuild i) a = none := by
  induction m generalizing rebuild with
  | Leaf =>
      intro i a Hget
      cases i <;> simp [get] at Hget
  | Node l o r IHl IHr =>
      have Hl : selectAux pred l (fun p => rebuild (.xO p)) = none := by
        cases Hl : selectAux pred l (fun p => rebuild (.xO p)) with
        | none => rfl
        | some b =>
            simp only [selectAux, Hl] at H
            contradiction
      simp only [selectAux, Hl] at H
      cases o with
      | none =>
          simp only [Option.bind_none] at H
          intro i a Hget
          cases i with
          | xO i => exact IHl _ Hl i a Hget
          | xH => simp [get] at Hget
          | xI i => exact IHr _ H i a Hget
      | some a0 =>
          simp only [Option.bind_some] at H
          have Hp : pred (rebuild .xH) a0 = none := by
            cases Hp : pred (rebuild .xH) a0 with
            | none => rfl
            | some b =>
                rw [Hp] at H
                contradiction
          rw [Hp] at H
          intro i a Hget
          cases i with
          | xO i => exact IHl _ Hl i a Hget
          | xH =>
              simp only [get, Option.some.injEq] at Hget
              subst a
              exact Hp
          | xI i => exact IHr _ H i a Hget

@[rocq_alias PTree.gselectf]
theorem gselectf {A B : Type} (pred : Pos → A → Option B)
    (m : t A) (b : B) (H : select pred m = some b) :
    ∃ i a, get i m = some a ∧ pred i a = some b := by
  simpa [select] using selectAux_some pred m id b H

@[rocq_alias PTree.gselectnf]
theorem gselectnf {A B : Type} (pred : Pos → A → Option B)
    (m : t A) (H : select pred m = none) :
    ¬∃ i a, get i m = some a ∧ pred i a ≠ none := by
  rintro ⟨i, a, Hget, Hpred⟩
  apply Hpred
  simpa [select] using selectAux_none pred m id H i a Hget

@[rocq_alias PTree.gselectspec]
theorem gselectspec {A B : Type} (pred : Pos → A → Option B)
    (m : t A) :
    match select pred m with
    | some b => ∃ i a, get i m = some a ∧ pred i a = some b
    | none => ¬∃ i a, get i m = some a ∧ pred i a ≠ none := by
  cases H : select pred m with
  | some b => exact gselectf pred m b H
  | none => exact gselectnf pred m H

@[rocq_alias PTree.prev_append]
def prev_append : Pos → Pos → Pos
  | .xH, j => j
  | .xI i, j => prev_append i (.xI j)
  | .xO i, j => prev_append i (.xO j)

@[rocq_alias PTree.prev]
def prev (i : Pos) : Pos := prev_append i .xH

@[rocq_alias PTree.prev_append_prev]
theorem prev_append_prev (i j : Pos) :
    prev (prev_append i j) = prev_append j i := by
  induction i generalizing j with
  | xH => rfl
  | xO i ih =>
      simp only [prev_append]
      rw [show prev (prev_append i (Pos.xO j)) =
          prev_append (Pos.xO j) i from ih (Pos.xO j)]
      rfl
  | xI i ih =>
      simp only [prev_append]
      rw [show prev (prev_append i (Pos.xI j)) =
          prev_append (Pos.xI j) i from ih (Pos.xI j)]
      rfl

@[rocq_alias PTree.prev_involutive]
theorem prev_involutive (i : Pos) : prev (prev i) = i := by
  simpa only [prev, prev_append] using prev_append_prev i Pos.xH

@[rocq_alias PTree.prev_append_inj]
theorem prev_append_inj (i j j' : Pos)
    (H : prev_append i j = prev_append i j') : j = j' := by
  induction i generalizing j j' with
  | xH => exact H
  | xO i ih => exact Pos.xO.inj (ih (Pos.xO j) (Pos.xO j') H)
  | xI i ih => exact Pos.xI.inj (ih (Pos.xI j) (Pos.xI j') H)

@[rocq_alias PTree.xmap]
def xmap {A B : Type} (f : Pos → A → B) : t A → Pos → t B
  | Leaf, _ => Leaf
  | Node l o r, i =>
      Node (xmap f l (Pos.xO i)) (Option.map (f (prev i)) o)
        (xmap f r (Pos.xI i))

@[rocq_alias PTree.map]
def map {A B : Type} (f : Pos → A → B) (m : t A) : t B :=
  xmap f m Pos.xH

@[rocq_alias PTree.xgmap]
theorem xgmap {A B : Type} (f : Pos → A → B) (i j : Pos) (m : t A) :
    get i (xmap f m j) =
      Option.map (f (prev (prev_append i j))) (get i m) := by
  induction i generalizing j m with
  | xH =>
      cases m <;> rfl
  | xO i IH =>
      cases m with
      | Leaf => rfl
      | Node l o r =>
          exact IH (Pos.xO j) l
  | xI i IH =>
      cases m with
      | Leaf => rfl
      | Node l o r =>
          exact IH (Pos.xI j) r

@[rocq_alias PTree.gmap]
theorem gmap {A B : Type} (f : Pos → A → B) (i : Pos) (m : t A) :
    get i (map f m) = Option.map (f i) (get i m) := by
  unfold map
  rw [xgmap]
  change Option.map (f (prev (prev i))) (get i m) = _
  rw [prev_involutive]

@[rocq_alias PTree.map1]
def map1 {A B : Type} (f : A → B) : t A → t B
  | Leaf => Leaf
  | Node l o r => Node (map1 f l) (Option.map f o) (map1 f r)

@[rocq_alias PTree.gmap1]
theorem gmap1 {A B : Type} (f : A → B) (i : Pos) (m : t A) :
    get i (map1 f m) = Option.map f (get i m) := by
  induction i generalizing m with
  | xH => cases m <;> rfl
  | xO i IH =>
      cases m with
      | Leaf => rfl
      | Node l o r => exact IH l
  | xI i IH =>
      cases m with
      | Leaf => rfl
      | Node l o r => exact IH r

@[rocq_alias PTree.xelements]
def xelements {A : Type} : t A → Pos → List (Pos × A) → List (Pos × A)
  | Leaf, _, k => k
  | Node l none r, i, k =>
      xelements l (.xO i) (xelements r (.xI i) k)
  | Node l (some x) r, i, k =>
      xelements l (.xO i) ((prev i, x) :: xelements r (.xI i) k)

@[rocq_alias PTree.elements]
def elements {A : Type} (m : t A) : List (Pos × A) := xelements m .xH []

@[rocq_alias PTree.xelements_append]
theorem xelements_append {A : Type} (m : t A) (i : Pos)
    (k1 k2 : List (Pos × A)) :
    xelements m i (k1 ++ k2) = xelements m i k1 ++ k2 := by
  induction m generalizing i k1 k2 with
  | Leaf => rfl
  | Node l o r ihl ihr =>
      cases o with
      | none =>
          simp only [xelements]
          rw [ihr, ← ihl]
      | some x =>
          simp only [xelements]
          rw [ihr]
          change xelements l (Pos.xO i)
              (((prev i, x) :: xelements r (Pos.xI i) k1) ++ k2) = _
          rw [ihl]

@[rocq_alias PTree.xelements_leaf]
theorem xelements_leaf {A : Type} (i : Pos) :
    xelements (Leaf : t A) i [] = [] := rfl

@[rocq_alias PTree.xelements_node]
theorem xelements_node {A : Type} (m1 : t A) (o : Option A)
    (m2 : t A) (i : Pos) :
    xelements (Node m1 o m2) i [] =
      xelements m1 (Pos.xO i) [] ++
        (match o with
         | none => []
         | some v => [(prev i, v)]) ++
        xelements m2 (Pos.xI i) [] := by
  cases o with
  | none =>
      simp only [xelements]
      simpa only [List.nil_append, List.append_nil] using
        xelements_append m1 (Pos.xO i) []
          (xelements m2 (Pos.xI i) [])
  | some v =>
      simp only [xelements]
      calc
        xelements m1 (Pos.xO i)
            ((prev i, v) :: xelements m2 (Pos.xI i) []) =
            xelements m1 (Pos.xO i) [(prev i, v)] ++
              xelements m2 (Pos.xI i) [] :=
          xelements_append m1 (Pos.xO i) [(prev i, v)]
            (xelements m2 (Pos.xI i) [])
        _ = (xelements m1 (Pos.xO i) [] ++ [(prev i, v)]) ++
              xelements m2 (Pos.xI i) [] := by
          have H := xelements_append m1 (Pos.xO i) [] [(prev i, v)]
          simp only [List.nil_append] at H
          exact congrArg
            (fun xs => xs ++ xelements m2 (Pos.xI i) []) H

@[rocq_alias PTree.xelements_incl]
theorem xelements_incl {A : Type} (m : t A) (i : Pos)
    (k : List (Pos × A)) (x : Pos × A) (H : x ∈ k) :
    x ∈ xelements m i k := by
  induction m generalizing i k with
  | Leaf => exact H
  | Node l o r ihl ihr =>
      cases o with
      | none =>
          simp only [xelements]
          exact ihl (Pos.xO i) _ (ihr (Pos.xI i) k H)
      | some v =>
          simp only [xelements]
          apply ihl
          exact List.mem_cons_of_mem _ (ihr (Pos.xI i) k H)

@[rocq_alias PTree.xelements_correct]
theorem xelements_correct {A : Type} (m : t A) (i j : Pos)
    (v : A) (k : List (Pos × A)) (H : get i m = some v) :
    (prev (prev_append i j), v) ∈ xelements m j k := by
  induction m generalizing i j k with
  | Leaf =>
      cases i <;> simp [get] at H
  | Node l o r ihl ihr =>
      cases o with
      | none =>
          cases i with
          | xO i =>
              exact ihl i (Pos.xO j) (xelements r (Pos.xI j) k) H
          | xH => simp [get] at H
          | xI i =>
              apply xelements_incl l (Pos.xO j)
              exact ihr i (Pos.xI j) k H
      | some x =>
          cases i with
          | xO i =>
              exact ihl i (Pos.xO j)
                ((prev j, x) :: xelements r (Pos.xI j) k) H
          | xH =>
              have Hv : x = v := Option.some.inj H
              subst v
              apply xelements_incl l (Pos.xO j)
              exact List.mem_cons_self
          | xI i =>
              apply xelements_incl l (Pos.xO j)
              apply List.mem_cons_of_mem
              exact ihr i (Pos.xI j) k H

@[rocq_alias PTree.elements_correct]
theorem elements_correct {A : Type} (m : t A) (i : Pos) (v : A)
    (H : get i m = some v) : (i, v) ∈ elements m := by
  have Hmem := xelements_correct m i Pos.xH v [] H
  simpa only [elements, prev_append_prev, prev_append] using Hmem

@[rocq_alias PTree.in_xelements]
theorem in_xelements {A : Type} (m : t A) (i k : Pos) (v : A)
    (H : (k, v) ∈ xelements m i []) :
    ∃ j, k = prev (prev_append j i) ∧ get j m = some v := by
  induction m generalizing i k with
  | Leaf => simp [xelements] at H
  | Node l o r ihl ihr =>
      rw [xelements_node] at H
      cases o with
      | none =>
          simp only [List.mem_append, List.not_mem_nil,
            or_false] at H
          rcases H with H | H
          · obtain ⟨j, Hj, Hget⟩ := ihl (Pos.xO i) k H
            exact ⟨Pos.xO j, by simpa only [prev_append] using Hj, Hget⟩
          · obtain ⟨j, Hj, Hget⟩ := ihr (Pos.xI i) k H
            exact ⟨Pos.xI j, by simpa only [prev_append] using Hj, Hget⟩
      | some x =>
          simp only [List.mem_append, List.mem_singleton] at H
          rcases H with (H | H) | H
          · obtain ⟨j, Hj, Hget⟩ := ihl (Pos.xO i) k H
            exact ⟨Pos.xO j, by simpa only [prev_append] using Hj, Hget⟩
          · have Hk : k = prev i := congrArg Prod.fst H
            have Hv : v = x := congrArg Prod.snd H
            subst k
            refine ⟨Pos.xH, by simp only [prev_append], ?_⟩
            simp only [get]
            exact congrArg some Hv.symm
          · obtain ⟨j, Hj, Hget⟩ := ihr (Pos.xI i) k H
            exact ⟨Pos.xI j, by simpa only [prev_append] using Hj, Hget⟩

@[rocq_alias PTree.elements_complete]
theorem elements_complete {A : Type} (m : t A) (i : Pos) (v : A)
    (H : (i, v) ∈ elements m) : get i m = some v := by
  obtain ⟨j, Hij, Hget⟩ := in_xelements m Pos.xH i v H
  have Hij' : i = j := by
    simpa only [prev_append_prev, prev_append] using Hij
  subst j
  exact Hget

@[rocq_alias PTree.xkeys]
def xkeys {A : Type} (m : t A) (i : Pos) : List Pos :=
  (xelements m i []).map Prod.fst

@[rocq_alias PTree.xkeys_leaf]
theorem xkeys_leaf {A : Type} (i : Pos) :
    xkeys (Leaf : t A) i = [] := rfl

@[rocq_alias PTree.xkeys_node]
theorem xkeys_node {A : Type} (m1 : t A) (o : Option A)
    (m2 : t A) (i : Pos) :
    xkeys (Node m1 o m2) i =
      xkeys m1 (Pos.xO i) ++
        (match o with
         | none => []
         | some _ => [prev i]) ++
        xkeys m2 (Pos.xI i) := by
  unfold xkeys
  rw [xelements_node, List.map_append, List.map_append]
  cases o <;> rfl

@[rocq_alias PTree.in_xkeys]
theorem in_xkeys {A : Type} (m : t A) (i k : Pos)
    (H : k ∈ xkeys m i) : ∃ j, k = prev (prev_append j i) := by
  unfold xkeys at H
  obtain ⟨⟨j, v⟩, Hmem, Hfst⟩ := List.mem_map.mp H
  simp only at Hfst
  obtain ⟨j', Hj', _⟩ := in_xelements m i j v Hmem
  exact ⟨j', Hfst.symm.trans Hj'⟩

@[rocq_alias PTree.xelements_keys_norepet]
theorem xelements_keys_norepet {A : Type} (m : t A) (i : Pos) :
    (xkeys m i).Nodup := by
  induction m generalizing i with
  | Leaf => exact List.nodup_nil
  | Node l o r ihl ihr =>
      have NOTIN1 : prev i ∉ xkeys l (Pos.xO i) := by
        intro H
        obtain ⟨j, Hj⟩ := in_xkeys l (Pos.xO i) (prev i) H
        rw [prev, prev_append_prev] at Hj
        simp only [prev_append] at Hj
        have Hbad := prev_append_inj i Pos.xH (Pos.xO j) Hj
        cases Hbad
      have NOTIN2 : prev i ∉ xkeys r (Pos.xI i) := by
        intro H
        obtain ⟨j, Hj⟩ := in_xkeys r (Pos.xI i) (prev i) H
        rw [prev, prev_append_prev] at Hj
        simp only [prev_append] at Hj
        have Hbad := prev_append_inj i Pos.xH (Pos.xI j) Hj
        cases Hbad
      have DISJ : ∀ x, x ∈ xkeys l (Pos.xO i) →
          x ∈ xkeys r (Pos.xI i) → False := by
        intro x Hleft Hright
        obtain ⟨j1, Hj1⟩ := in_xkeys l (Pos.xO i) x Hleft
        obtain ⟨j2, Hj2⟩ := in_xkeys r (Pos.xI i) x Hright
        have Heq : prev (prev_append j1 (Pos.xO i)) =
            prev (prev_append j2 (Pos.xI i)) := Hj1.symm.trans Hj2
        rw [prev_append_prev, prev_append_prev] at Heq
        simp only [prev_append] at Heq
        have Hbad := prev_append_inj i (Pos.xO j1) (Pos.xI j2) Heq
        cases Hbad
      rw [xkeys_node]
      cases o with
      | none =>
          simp only [List.append_nil]
          apply List.nodup_append.mpr
          refine ⟨ihl (Pos.xO i), ihr (Pos.xI i), ?_⟩
          intro a Ha b Hb Hab
          subst b
          exact DISJ a Ha Hb
      | some x =>
          have HleftRoot :
              (xkeys l (Pos.xO i) ++ [prev i]).Nodup := by
            apply List.nodup_append.mpr
            refine ⟨ihl (Pos.xO i), by simp, ?_⟩
            intro a Ha b Hb Hab
            simp only [List.mem_singleton] at Hb
            subst b
            apply NOTIN1
            simpa only [Hb] using Ha
          apply List.nodup_append.mpr
          refine ⟨HleftRoot, ihr (Pos.xI i), ?_⟩
          intro a Ha b Hb Hab
          subst b
          rcases List.mem_append.mp Ha with Ha | Ha
          · exact DISJ a Ha Hb
          · simp only [List.mem_singleton] at Ha
            subst a
            exact NOTIN2 Hb

@[rocq_alias PTree.elements_keys_norepet]
theorem elements_keys_norepet {A : Type} (m : t A) :
    ((elements m).map Prod.fst).Nodup :=
  xelements_keys_norepet m Pos.xH

@[rocq_alias PTree.xelements_empty]
theorem xelements_empty {A : Type} (m : t A) (i : Pos)
    (H : ∀ i, get i m = none) : xelements m i [] = [] := by
  induction m generalizing i with
  | Leaf => rfl
  | Node l o r IHl IHr =>
      rw [xelements_node]
      have HL : ∀ j, get j l = none := by
        intro j
        exact H (Pos.xO j)
      have HR : ∀ j, get j r = none := by
        intro j
        exact H (Pos.xI j)
      rw [IHl (Pos.xO i) HL, IHr (Pos.xI i) HR]
      have HO : o = none := by
        simpa only [get] using H Pos.xH
      rw [HO]
      rfl

@[rocq_alias PTree.elements_canonical_order']
theorem elements_canonical_order' {A B : Type} (R : A → B → Prop)
    (m : t A) (n : t B)
    (H : ∀ i, option_rel R (get i m) (get i n)) :
    List.Forall₂
      (fun i_x i_y => i_x.1 = i_y.1 ∧ R i_x.2 i_y.2)
      (elements m) (elements n) := by
  unfold elements
  generalize HI : Pos.xH = i
  clear HI
  induction m generalizing n i with
  | Leaf =>
      have HN : ∀ j, get j n = none := by
        intro j
        have Hj := H j
        rw [gleaf] at Hj
        cases Hget : get j n with
        | none => rfl
        | some v =>
            rw [Hget] at Hj
            cases Hj
      rw [xelements_empty n i HN]
      exact List.Forall₂.nil
  | Node l o r IHl IHr =>
      cases n with
      | Leaf =>
          have HM : ∀ j, get j (Node l o r) = none := by
            intro j
            have Hj := H j
            rw [gleaf] at Hj
            cases Hget : get j (Node l o r) with
            | none => rfl
            | some v =>
                rw [Hget] at Hj
                cases Hj
          rw [xelements_empty (Node l o r) i HM]
          exact List.Forall₂.nil
      | Node l' o' r' =>
          rw [xelements_node, xelements_node]
          apply list_forall2_app
          · apply list_forall2_app
            · exact IHl l' (fun j => H (Pos.xO j)) (Pos.xO i)
            · have HO : option_rel R o o' := by
                simpa only [get] using H Pos.xH
              cases HO with
              | option_rel_none => exact List.Forall₂.nil
              | option_rel_some x y Hxy =>
                  apply List.Forall₂.cons
                  · exact ⟨rfl, Hxy⟩
                  · exact List.Forall₂.nil
          · exact IHr r' (fun j => H (Pos.xI j)) (Pos.xI i)

@[rocq_alias PTree.elements_canonical_order]
theorem elements_canonical_order {A B : Type} (R : A → B → Prop)
    (m : t A) (n : t B)
    (FORWARD : ∀ i x, get i m = some x →
      ∃ y, get i n = some y ∧ R x y)
    (BACKWARD : ∀ i y, get i n = some y →
      ∃ x, get i m = some x ∧ R x y) :
    List.Forall₂
      (fun i_x i_y => i_x.1 = i_y.1 ∧ R i_x.2 i_y.2)
      (elements m) (elements n) := by
  apply elements_canonical_order' R m n
  intro i
  cases HM : get i m with
  | none =>
      cases HN : get i n with
      | none => exact option_rel_none
      | some y =>
          rcases BACKWARD i y HN with ⟨x, HX, _⟩
          rw [HM] at HX
          contradiction
  | some x =>
      rcases FORWARD i x HM with ⟨y, HY, HREL⟩
      rw [HY]
      exact option_rel_some x y HREL

@[rocq_alias PTree.elements_extensional]
theorem elements_extensional {A : Type} (m n : t A)
    (H : ∀ i, get i m = get i n) : elements m = elements n := by
  have HREL : ∀ i,
      option_rel (fun x y : A => x = y) (get i m) (get i n) := by
    intro i
    rw [H i]
    cases get i n with
    | none => exact option_rel_none
    | some x => exact option_rel_some x x rfl
  have HEL := elements_canonical_order'
    (fun x y : A => x = y) m n HREL
  have FORALL2_EQ : ∀ (l_x l_y : List (Pos × A)),
      List.Forall₂
        (fun i_x i_y => i_x.1 = i_y.1 ∧ i_x.2 = i_y.2)
        l_x l_y → l_x = l_y := by
    intro l_x l_y HLIST
    induction HLIST with
    | nil => rfl
    | cons HXY _ IH =>
        rename_i i_x i_y l_x' l_y' HTAIL
        have HHEAD : i_x = i_y := by
          apply Prod.ext
          · exact HXY.1
          · exact HXY.2
        rw [HHEAD, IH]
  exact FORALL2_EQ (elements m) (elements n) HEL

private theorem xelements_node' {A : Type} (l r : t A) (o : Option A)
    (j : Pos) :
    xelements (Node' l o r) j [] = xelements (Node l o r) j [] := by
  cases l <;> cases o <;> cases r <;> rfl

@[rocq_alias PTree.xelements_remove]
theorem xelements_remove {A : Type} (v : A) (m : t A) (i j : Pos)
    (GET : get i m = some v) :
    ∃ l1 l2,
      xelements m j [] =
        l1 ++ (prev (prev_append i j), v) :: l2 ∧
      xelements (remove i m) j [] = l1 ++ l2 := by
  induction m generalizing i j with
  | Leaf =>
    cases i <;> cases GET
  | Node left o right IHleft IHright =>
    cases i with
    | xI i =>
      simp only [get] at GET
      rcases IHright i (Pos.xI j) GET with ⟨l1, l2, EQ, EQ'⟩
      cases o with
      | none =>
          refine ⟨xelements left (Pos.xO j) [] ++ l1, l2, ?_, ?_⟩
          · rw [xelements_node, EQ]
            simp only [prev_append, List.nil_append, List.append_assoc]
          · rw [remove_xI_node, xelements_node', xelements_node, EQ']
            simp only [List.nil_append, List.append_assoc]
      | some x =>
          refine ⟨xelements left (Pos.xO j) [] ++ [(prev j, x)] ++ l1,
            l2, ?_, ?_⟩
          · rw [xelements_node, EQ]
            simp only [prev_append, List.append_assoc]
          · rw [remove_xI_node, xelements_node', xelements_node, EQ']
            simp only [List.append_assoc]
    | xO i =>
      simp only [get] at GET
      rcases IHleft i (Pos.xO j) GET with ⟨l1, l2, EQ, EQ'⟩
      cases o with
      | none =>
          refine ⟨l1, l2 ++ xelements right (Pos.xI j) [], ?_, ?_⟩
          · rw [xelements_node, EQ]
            simp only [prev_append, List.nil_append, List.append_assoc,
              List.cons_append]
          · rw [remove_xO_node, xelements_node', xelements_node, EQ']
            simp only [List.nil_append, List.append_assoc]
      | some x =>
          refine ⟨l1,
            l2 ++ [(prev j, x)] ++ xelements right (Pos.xI j) [], ?_, ?_⟩
          · rw [xelements_node, EQ]
            simp only [prev_append, List.append_assoc, List.cons_append]
          · rw [remove_xO_node, xelements_node', xelements_node, EQ']
            simp only [List.append_assoc]
    | xH =>
      simp only [get] at GET
      cases o with
      | none => contradiction
      | some x =>
        cases Option.some.inj GET
        refine ⟨xelements left (Pos.xO j) [],
          xelements right (Pos.xI j) [], ?_, ?_⟩
        · simp only [xelements_node, prev_append, List.singleton_append,
            List.append_assoc]
        · rw [remove_xH_node, xelements_node', xelements_node]
          simp only [List.nil_append, List.append_nil]

@[rocq_alias PTree.elements_remove]
theorem elements_remove {A : Type} (i : Pos) (v : A) (m : t A)
    (GET : get i m = some v) :
    ∃ l1 l2,
      elements m = l1 ++ (i, v) :: l2 ∧
      elements (remove i m) = l1 ++ l2 := by
  rcases xelements_remove v m i Pos.xH GET with ⟨l1, l2, EQ, EQ'⟩
  refine ⟨l1, l2, ?_, ?_⟩
  · simpa only [elements, prev_append_prev, prev_append] using EQ
  · exact EQ'

@[rocq_alias PTree.xfold]
def xfold {A B : Type} (f : B → Pos → A → B) (i : Pos) :
    t A → B → B
  | Leaf, v => v
  | Node l none r, v =>
      let v1 := xfold f (.xO i) l v
      xfold f (.xI i) r v1
  | Node l (some x) r, v =>
      let v1 := xfold f (.xO i) l v
      let v2 := f v1 (prev i) x
      xfold f (.xI i) r v2

@[rocq_alias PTree.fold]
def fold {A B : Type} (f : B → Pos → A → B) (m : t A) (v : B) : B :=
  xfold f .xH m v

@[rocq_alias PTree.xfold_xelements]
theorem xfold_xelements {A B : Type} (f : B → Pos → A → B)
    (m : t A) (i : Pos) (v : B) (l : List (Pos × A)) :
    l.foldl (fun a p => f a p.1 p.2) (xfold f i m v) =
      (xelements m i l).foldl (fun a p => f a p.1 p.2) v := by
  induction m generalizing i v l with
  | Leaf => rfl
  | Node left o right IHleft IHright =>
      cases o with
      | none =>
          simp only [xfold, xelements]
          rw [IHright, IHleft]
      | some x =>
          simp only [xfold, xelements]
          rw [IHright]
          have LEFT := IHleft (Pos.xO i) v
            ((prev i, x) :: xelements right (Pos.xI i) l)
          simpa only [List.foldl_cons] using LEFT

@[rocq_alias PTree.fold_spec]
theorem fold_spec {A B : Type} (f : B → Pos → A → B)
    (v : B) (m : t A) :
    fold f m v =
      (elements m).foldl (fun a p => f a p.1 p.2) v := by
  simpa only [fold, elements, List.foldl_nil] using
    xfold_xelements f m Pos.xH v []

end PTree

namespace PTree_Properties

@[rocq_alias PTree_Properties.of_list]
def of_list {A : Type} (l : List (Pos × A)) : PTree.t A :=
  l.foldl (fun m kv => PTree.set kv.1 kv.2 m) (PTree.empty A)

@[rocq_alias PTree_Properties.in_of_list]
theorem in_of_list {A : Type} (l : List (Pos × A)) (k : Pos) (v : A)
    (H : PTree.get k (of_list l) = some v) : (k, v) ∈ l := by
  have REC : ∀ (k : Pos) (v : A) (l : List (Pos × A))
      (m : PTree.t A),
      PTree.get k
          (l.foldl (fun m kv => PTree.set kv.1 kv.2 m) m) = some v →
        (k, v) ∈ l ∨ PTree.get k m = some v := by
    intro k v l
    induction l with
    | nil =>
        intro m H
        exact Or.inr H
    | cons kv l ih =>
        rcases kv with ⟨k1, v1⟩
        intro m H
        simp only [List.foldl_cons] at H
        rcases ih (PTree.set k1 v1 m) H with Hmem | Hget
        · exact Or.inl (List.mem_cons_of_mem _ Hmem)
        · rw [PTree.gsspec] at Hget
          by_cases Hk : k = k1
          · rw [if_pos Hk] at Hget
            subst k1
            have Hv : v1 = v := Option.some.inj Hget
            subst v1
            exact Or.inl (by simp)
          · rw [if_neg Hk] at Hget
            exact Or.inr Hget
  have H' := REC k v l (PTree.empty A) (by simpa [of_list] using H)
  rcases H' with Hmem | Hempty
  · exact Hmem
  · rw [PTree.gempty] at Hempty
    contradiction

@[rocq_alias PTree_Properties.of_list_dom]
theorem of_list_dom {A : Type} (l : List (Pos × A)) (k : Pos)
    (H : k ∈ l.map Prod.fst) :
    ∃ v, PTree.get k (of_list l) = some v := by
  have REC : ∀ (k : Pos) (l : List (Pos × A)) (m : PTree.t A),
      (k ∈ l.map Prod.fst ∨ ∃ v, PTree.get k m = some v) →
        ∃ v, PTree.get k
          (l.foldl (fun m kv => PTree.set kv.1 kv.2 m) m) = some v := by
    intro k l
    induction l with
    | nil =>
        intro m H
        simpa using H
    | cons kv l ih =>
        rcases kv with ⟨k1, v1⟩
        intro m H
        simp only [List.foldl_cons]
        apply ih
        by_cases Hk : k = k1
        · subst k1
          exact Or.inr ⟨v1, PTree.gss k v1 m⟩
        · rcases H with Hkeys | ⟨v, Hget⟩
          · simp only [List.map_cons, List.mem_cons] at Hkeys
            rcases Hkeys with Heq | Htail
            · exact (Hk Heq).elim
            · exact Or.inl Htail
          · exact Or.inr ⟨v, by
              rw [PTree.gso k k1 v1 m Hk]
              exact Hget⟩
  simpa [of_list] using REC k l (PTree.empty A) (Or.inl H)

@[rocq_alias PTree_Properties.of_list_unchanged]
theorem of_list_unchanged {A : Type} (k : Pos) (l : List (Pos × A))
    (m : PTree.t A) (H : k ∉ l.map Prod.fst) :
    PTree.get k
        (l.foldl (fun m kv => PTree.set kv.1 kv.2 m) m) =
      PTree.get k m := by
  induction l generalizing m with
  | nil => rfl
  | cons kv l ih =>
      rcases kv with ⟨k1, v1⟩
      simp only [List.map_cons, List.mem_cons, not_or] at H
      simp only [List.foldl_cons]
      rw [ih (PTree.set k1 v1 m) H.2]
      exact PTree.gso k k1 v1 m H.1

@[rocq_alias PTree_Properties.of_list_unique]
theorem of_list_unique {A : Type} (k : Pos) (v : A)
    (l1 l2 : List (Pos × A)) (H : k ∉ l2.map Prod.fst) :
    PTree.get k (of_list (l1 ++ (k, v) :: l2)) = some v := by
  unfold of_list
  rw [List.foldl_append]
  simp only [List.foldl_cons]
  rw [of_list_unchanged k l2]
  · exact PTree.gss k v _
  · exact H

@[rocq_alias PTree_Properties.of_list_norepet]
theorem of_list_norepet {A : Type} (l : List (Pos × A))
    (k : Pos) (v : A) (NODUP : (l.map Prod.fst).Nodup)
    (H : (k, v) ∈ l) : PTree.get k (of_list l) = some v := by
  have REC : ∀ (k : Pos) (v : A) (l : List (Pos × A))
      (m : PTree.t A),
      (l.map Prod.fst).Nodup → (k, v) ∈ l →
        PTree.get k
          (l.foldl (fun m kv => PTree.set kv.1 kv.2 m) m) = some v := by
    intro k v l
    induction l with
    | nil => simp
    | cons kv l ih =>
        rcases kv with ⟨k1, v1⟩
        intro m Hnod Hmem
        have Hparts := List.nodup_cons.mp Hnod
        simp only [List.mem_cons] at Hmem
        simp only [List.foldl_cons]
        rcases Hmem with Heq | Htail
        · cases Heq
          rw [of_list_unchanged k l]
          · exact PTree.gss k v m
          · exact Hparts.1
        · exact ih (PTree.set k1 v1 m) Hparts.2 Htail
  simpa [of_list] using REC k v l (PTree.empty A) NODUP H

@[rocq_alias PTree_Properties.of_list_elements]
theorem of_list_elements {A : Type} (m : PTree.t A) (k : Pos) :
    PTree.get k (of_list (PTree.elements m)) = PTree.get k m := by
  cases M : PTree.get k m with
  | some v =>
      exact of_list_norepet (PTree.elements m) k v
        (PTree.elements_keys_norepet m) (PTree.elements_correct m k v M)
  | none =>
      cases M' : PTree.get k (of_list (PTree.elements m)) with
      | none => rfl
      | some v =>
          have Hin := in_of_list (PTree.elements m) k v M'
          have Hget := PTree.elements_complete m k v Hin
          rw [M] at Hget
          contradiction

@[rocq_alias PTree_Properties.fold_ind]
def fold_ind {V A : Type} (f : A → Pos → V → A)
    (P : PTree.t V → A → Type) (init : A) (m_final : PTree.t V)
    (H_base : ∀ m, (∀ k, PTree.get k m = none) → P m init)
    (H_rec : ∀ m a k v,
      PTree.get k m = some v → PTree.get k m_final = some v →
      P (PTree.remove k m) a → P m (f a k v)) :
    P m_final (PTree.fold f m_final init) := by
  let f' : Pos × V → A → A := fun p a => f a p.1 p.2
  let P' : List (Pos × V) → A → Type := fun l a =>
    ∀ m, (∀ k v, (k, v) ∈ l ↔ PTree.get k m = some v) → P m a
  have H_base' : P' [] init := by
    intro m EQV
    apply H_base m
    intro k
    cases GET : PTree.get k m with
    | none => rfl
    | some v =>
        have IN : (k, v) ∈ ([] : List (Pos × V)) := (EQV k v).mpr GET
        cases IN
  have H_rec' : ∀ k v l a,
      k ∉ l.map Prod.fst → PTree.get k m_final = some v →
      P' l a → P' ((k, v) :: l) (f a k v) := by
    intro k v l a NOTIN FINAL HR m EQV
    apply H_rec m a k v
    · apply (EQV k v).mp
      simp only [List.mem_cons, true_or]
    · exact FINAL
    · apply HR (PTree.remove k m)
      intro k' v'
      rw [PTree.grspec]
      by_cases SAME : k' = k
      · subst k'
        rw [if_pos rfl]
        constructor
        · intro IN
          exact (NOTIN (List.mem_map_of_mem IN)).elim
        · intro BAD
          cases BAD
      · rw [if_neg SAME]
        constructor
        · intro IN
          apply (EQV k' v').mp
          exact List.mem_cons_of_mem _ IN
        · intro GET
          have IN := (EQV k' v').mpr GET
          rw [List.mem_cons] at IN
          rcases IN with HEAD | TAIL
          · cases HEAD
            exact (SAME rfl).elim
          · exact TAIL
  have AUX : ∀ l,
      (∀ k v, (k, v) ∈ l → PTree.get k m_final = some v) →
      (l.map Prod.fst).Nodup →
      P' l (l.foldr f' init) := by
    intro l
    induction l with
    | nil =>
        intro _ _
        exact H_base'
    | cons p l IH =>
        rcases p with ⟨k, v⟩
        intro FINAL NODUP
        simp only [List.map_cons, List.nodup_cons] at NODUP
        simp only [List.foldr_cons]
        apply H_rec' k v l (l.foldr f' init) NODUP.1
        · apply FINAL k v
          simp only [List.mem_cons, true_or]
        · apply IH
          · intro k' v' IN
            exact FINAL k' v' (List.mem_cons_of_mem _ IN)
          · exact NODUP.2
  let l' := (PTree.elements m_final).reverse
  have NODUP : (l'.map Prod.fst).Nodup := by
    unfold l'
    rw [List.map_reverse]
    exact List.nodup_reverse.mpr (PTree.elements_keys_norepet m_final)
  have FINAL : ∀ k v, (k, v) ∈ l' → PTree.get k m_final = some v := by
    intro k v IN
    apply PTree.elements_complete m_final k v
    exact List.mem_reverse.mp IN
  have X := AUX l' FINAL NODUP
  have XM : P m_final (l'.foldr f' init) := by
    apply X m_final
    intro k v
    constructor
    · exact FINAL k v
    · intro GET
      apply List.mem_reverse.mpr
      exact PTree.elements_correct m_final k v GET
  rw [PTree.fold_spec]
  simpa only [l', f', List.foldr_reverse] using XM

@[rocq_alias PTree_Properties.fold_rec]
theorem fold_rec {V A : Type} (f : A → Pos → V → A)
    (P : PTree.t V → A → Prop) (init : A) (m_final : PTree.t V)
    (P_compat : ∀ m m' a,
      (∀ x, PTree.get x m = PTree.get x m') → P m a → P m' a)
    (H_base : P (PTree.empty V) init)
    (H_rec : ∀ m a k v, PTree.get k m = none →
      PTree.get k m_final = some v → P m a →
      P (PTree.set k v m) (f a k v)) :
    P m_final (PTree.fold f m_final init) := by
  let items := PTree.elements m_final
  have ITEMS_NODUP : (items.map Prod.fst).Nodup := by
    exact PTree.elements_keys_norepet m_final
  have ITEMS_FINAL : ∀ k v, (k, v) ∈ items →
      PTree.get k m_final = some v := by
    intro k v IN
    exact PTree.elements_complete m_final k v IN
  have AUX : ∀ (l : List (Pos × V)),
      (l.map Prod.fst).Nodup →
      (∀ k v, (k, v) ∈ l → PTree.get k m_final = some v) →
      ∀ (m : PTree.t V) (a : A),
        (∀ k, k ∈ l.map Prod.fst → PTree.get k m = none) →
        P m a →
        P (l.foldl (fun m kv => PTree.set kv.1 kv.2 m) m)
          (l.foldl (fun a kv => f a kv.1 kv.2) a) := by
    intro l NODUP FINAL
    induction l with
    | nil =>
        intro m a FRESH HP
        exact HP
    | cons kv l IH =>
        rcases kv with ⟨k, v⟩
        intro m a FRESH HP
        have NODUP_PARTS := List.nodup_cons.mp NODUP
        have EMPTY : PTree.get k m = none := by
          apply FRESH k
          simp
        have PRESENT : PTree.get k m_final = some v := by
          apply FINAL k v
          simp
        have STEP := H_rec m a k v EMPTY PRESENT HP
        simp only [List.foldl_cons]
        apply IH NODUP_PARTS.2
        · intro k' v' IN
          exact FINAL k' v' (List.mem_cons_of_mem _ IN)
        · intro k' IN
          rw [PTree.gso]
          · apply FRESH k'
            simp only [List.map_cons, List.mem_cons]
            exact Or.inr IN
          · intro EQ
            apply NODUP_PARTS.1
            simpa [EQ] using IN
        · exact STEP
  have BUILT := AUX items ITEMS_NODUP ITEMS_FINAL
    (PTree.empty V) init
    (by
      intro k IN
      exact PTree.gempty k)
    H_base
  rw [PTree.fold_spec]
  apply P_compat
    (of_list (PTree.elements m_final)) m_final _
  · intro k
    exact of_list_elements m_final k
  · simpa only [items, of_list] using BUILT

@[rocq_alias PTree_Properties.cardinal]
def cardinal {V : Type} (x : PTree.t V) : Nat :=
  (PTree.elements x).length

@[rocq_alias PTree_Properties.cardinal_remove]
theorem cardinal_remove {V : Type} (x : Pos) (m : PTree.t V) (y : V)
    (GET : PTree.get x m = some y) :
    cardinal (PTree.remove x m) < cardinal m := by
  unfold cardinal
  rcases PTree.elements_remove x y m GET with ⟨l1, l2, P, Q⟩
  rw [P, Q]
  simp only [List.length_append, List.length_cons]
  omega

@[rocq_alias PTree_Properties.cardinal_set]
theorem cardinal_set {V : Type} (x : Pos) (m : PTree.t V) (y : V)
    (GET : PTree.get x m = none) :
    cardinal m < cardinal (PTree.set x y m) := by
  let m' := PTree.set x y m
  have REMOVE : cardinal m = cardinal (PTree.remove x m') := by
    unfold cardinal
    congr 1
    apply PTree.elements_extensional
    intro i
    rw [PTree.grspec, PTree.gsspec]
    by_cases SAME : i = x
    · subst i
      simp only [if_pos, GET]
    · simp only [if_neg SAME]
  rw [REMOVE]
  exact cardinal_remove x m' y (PTree.gss x y m)

@[rocq_alias PTree_Properties.of_list_related]
theorem of_list_related {A B : Type} (R : A → B → Prop) (k : Pos)
    (l1 : List (Pos × A)) (l2 : List (Pos × B))
    (H : List.Forall₂
      (fun ka kb => ka.1 = kb.1 ∧ R ka.2 kb.2) l1 l2) :
    option_rel R (PTree.get k (of_list l1))
      (PTree.get k (of_list l2)) := by
  have REC : ∀ (l1 : List (Pos × A)) (l2 : List (Pos × B)),
      List.Forall₂ (fun ka kb => ka.1 = kb.1 ∧ R ka.2 kb.2) l1 l2 →
      ∀ (m1 : PTree.t A) (m2 : PTree.t B),
        option_rel R (PTree.get k m1) (PTree.get k m2) →
        option_rel R
          (PTree.get k
            (l1.foldl (fun m kv => PTree.set kv.1 kv.2 m) m1))
          (PTree.get k
            (l2.foldl (fun m kv => PTree.set kv.1 kv.2 m) m2)) := by
    intro l1 l2 Hrel
    induction Hrel with
    | nil =>
        intro m1 m2 Hm
        exact Hm
    | cons Hkab Hrel ih =>
        intro m1 m2 Hm
        rename_i ka kb ls1 ls2
        simp only [List.foldl_cons]
        apply ih
        rw [PTree.gsspec, PTree.gsspec, ← Hkab.1]
        by_cases Heq : k = ka.1
        · simpa only [if_pos Heq] using
            option_rel_some ka.2 kb.2 Hkab.2
        · simpa only [if_neg Heq] using Hm
  have Hempty : option_rel R
      (PTree.get k (PTree.empty A)) (PTree.get k (PTree.empty B)) := by
    rw [PTree.gempty, PTree.gempty]
    exact option_rel_none
  simpa [of_list] using
    REC l1 l2 H (PTree.empty A) (PTree.empty B) Hempty

@[rocq_alias PTree_Properties.for_all]
def for_all {A : Type} (m : PTree.t A) (f : Pos → A → Bool) : Bool :=
  (PTree.elements m).all (fun p => f p.1 p.2)

@[rocq_alias PTree_Properties.for_all_correct]
theorem for_all_correct {A : Type} (m : PTree.t A)
    (f : Pos → A → Bool) :
    for_all m f = true ↔
      ∀ x a, PTree.get x m = some a → f x a = true := by
  rw [for_all, List.all_eq_true]
  constructor
  · intro H x a Hget
    exact H (x, a) (PTree.elements_correct m x a Hget)
  · intro H p Hp
    rcases p with ⟨x, a⟩
    exact H x a (PTree.elements_complete m x a Hp)

end PTree_Properties

namespace PMap

@[rocq_alias PMap.t]
abbrev t (A : Type) := A × PTree.t A

@[rocq_alias PMap.init]
def init {A : Type} (x : A) : t A := (x, PTree.empty A)

@[rocq_alias PMap.get]
def get {A : Type} (i : Pos) (m : t A) : A :=
  match PTree.get i m.2 with
  | some x => x
  | none => m.1

@[rocq_alias PMap.set]
def set {A : Type} (i : Pos) (x : A) (m : t A) : t A :=
  (m.1, PTree.set i x m.2)

@[rocq_alias PMap.gi]
theorem gi {A : Type} (i : Pos) (x : A) : get i (init x) = x := by
  simp [get, init, PTree.gempty]

@[rocq_alias PMap.gss]
theorem gss {A : Type} (i : Pos) (x : A) (m : t A) :
    get i (set i x m) = x := by
  simp [get, set, PTree.gss]

@[rocq_alias PMap.gso]
theorem gso {A : Type} (i j : Pos) (x : A) (m : t A) (H : i ≠ j) :
    get i (set j x m) = get i m := by
  simp [get, set, PTree.gso i j x m.2 H]

@[rocq_alias PMap.gsspec]
theorem gsspec {A : Type} (i j : Pos) (x : A) (m : t A) :
    get i (set j x m) = if i = j then x else get i m := by
  by_cases H : i = j
  · subst j
    simp [gss]
  · simp [H, gso i j x m H]

@[rocq_alias PMap.set2]
theorem set2 {A : Type} (i : Pos) (m : t A) (v1 v2 : A) :
    set i v2 (set i v1 m) = set i v2 m := by
  unfold set
  simp only [PTree.set2]

end PMap

namespace ZMap

@[rocq_alias ZIndexed.index]
def index : _root_.Int → Pos
  | .ofNat 0 => .xH
  | .ofNat (n + 1) => .xO (Pos.ofNat n)
  | .negSucc n => .xI (Pos.ofNat n)

@[rocq_alias ZIndexed.index_inj]
theorem index_inj (x y : _root_.Int) (H : index x = index y) : x = y := by
  cases x with
  | ofNat x =>
      cases x with
      | zero =>
          cases y with
          | ofNat y => cases y with
            | zero => rfl
            | succ y => simp [index] at H
          | negSucc y => simp [index] at H
      | succ x =>
          cases y with
          | ofNat y =>
              cases y with
              | zero => simp [index] at H
              | succ y =>
                  simp only [index, Pos.xO.injEq] at H
                  have := Pos.Pos_ofNat_inj H
                  simp [this]
          | negSucc y => simp [index] at H
  | negSucc x =>
      cases y with
      | ofNat y => cases y <;> simp [index] at H
      | negSucc y =>
          simp only [index, Pos.xI.injEq] at H
          have := Pos.Pos_ofNat_inj H
          simp [this]

@[rocq_alias ZMap.t]
abbrev t (A : Type) := PMap.t A

@[rocq_alias ZMap.init]
def init {A : Type} (x : A) : t A := PMap.init x

@[rocq_alias ZMap.get]
def get {A : Type} (i : _root_.Int) (m : t A) : A := PMap.get (index i) m

@[rocq_alias ZMap.set]
def set {A : Type} (i : _root_.Int) (x : A) (m : t A) : t A :=
  PMap.set (index i) x m

@[rocq_alias ZMap.gi]
theorem gi {A : Type} (i : _root_.Int) (x : A) : get i (init x) = x := PMap.gi _ _

@[rocq_alias ZMap.gss]
theorem gss {A : Type} (i : _root_.Int) (x : A) (m : t A) :
    get i (set i x m) = x := PMap.gss _ _ _

@[rocq_alias ZMap.gso]
theorem gso {A : Type} (i j : _root_.Int) (x : A) (m : t A) (H : i ≠ j) :
    get i (set j x m) = get i m := by
  apply PMap.gso
  intro Hij
  exact H (index_inj i j Hij)

@[rocq_alias ZMap.gsspec]
theorem gsspec {A : Type} (i j : _root_.Int) (x : A) (m : t A) :
    get i (set j x m) = if i = j then x else get i m := by
  by_cases H : i = j
  · subst j
    simp [gss]
  · simp [H, gso i j x m H]

end ZMap

namespace ZTree

@[rocq_alias ZTree.elt]
abbrev elt := _root_.Int

@[rocq_alias ZTree.t]
abbrev t (A : Type) := PTree.t A

@[rocq_alias ZTree.empty]
def empty (A : Type) : t A := PTree.empty A

@[rocq_alias ZTree.get]
def get {A : Type} (i : elt) (m : t A) : Option A :=
  PTree.get (ZMap.index i) m

@[rocq_alias ZTree.set]
def set {A : Type} (i : elt) (x : A) (m : t A) : t A :=
  PTree.set (ZMap.index i) x m

@[rocq_alias ZTree.remove]
def remove {A : Type} (i : elt) (m : t A) : t A :=
  PTree.remove (ZMap.index i) m

@[rocq_alias ZTree.gempty]
theorem gempty {A : Type} (i : elt) : get i (empty A) = none :=
  PTree.gempty _

@[rocq_alias ZTree.gss]
theorem gss {A : Type} (i : elt) (x : A) (m : t A) :
    get i (set i x m) = some x :=
  PTree.gss _ _ _

@[rocq_alias ZTree.gso]
theorem gso {A : Type} (i j : elt) (x : A) (m : t A) (H : i ≠ j) :
    get i (set j x m) = get i m := by
  apply PTree.gso
  intro EQ
  exact H (ZMap.index_inj i j EQ)

@[rocq_alias ZTree.grs]
theorem grs {A : Type} (i : elt) (m : t A) :
    get i (remove i m) = none :=
  PTree.grs _ _

@[rocq_alias ZTree.gro]
theorem gro {A : Type} (i j : elt) (m : t A) (H : i ≠ j) :
    get i (remove j m) = get i m := by
  apply PTree.gro
  intro EQ
  exact H (ZMap.index_inj i j EQ)

@[rocq_alias ZTree.beq]
def beq {A : Type} (beqA : A → A → Bool) (m1 m2 : t A) : Bool :=
  PTree.beq beqA m1 m2

@[rocq_alias ZTree.beq_sound]
theorem beq_sound {A : Type} (beqA : A → A → Bool) (m1 m2 : t A)
    (H : beq beqA m1 m2 = true) (x : elt) :
    match get x m1, get x m2 with
    | none, none => True
    | some y1, some y2 => beqA y1 y2 = true
    | _, _ => False := by
  exact (PTree.beq_correct beqA m1 m2).mp H (ZMap.index x)

@[rocq_alias ZTree.combine]
def combine {A B C : Type} (f : Option A → Option B → Option C)
    (m1 : t A) (m2 : t B) : t C :=
  PTree.combine f m1 m2

@[rocq_alias ZTree.gcombine]
theorem gcombine {A B C : Type} (f : Option A → Option B → Option C)
    (Hnone : f none none = none) (m1 : t A) (m2 : t B) (i : elt) :
    get i (combine f m1 m2) = f (get i m1) (get i m2) :=
  PTree.gcombine f Hnone m1 m2 (ZMap.index i)

end ZTree

/-! ## Types indexed injectively by positive numbers -/

@[rocq_alias INDEXED_TYPE]
structure INDEXED_TYPE : Type 1 where
  t : Type
  index : t → Pos
  index_inj : ∀ x y, index x = index y → x = y
  eq : DecidableEq t

/-! ## Maps over types with decidable equality -/

@[rocq_alias EQUALITY_TYPE]
structure EQUALITY_TYPE : Type 1 where
  t : Type
  eq : DecidableEq t

namespace EMap

@[rocq_alias EMap.elt]
abbrev elt (X : EQUALITY_TYPE) := X.t

@[rocq_alias EMap.elt_eq]
def elt_eq (X : EQUALITY_TYPE) : DecidableEq (elt X) := X.eq

@[rocq_alias EMap.t]
abbrev t (X : EQUALITY_TYPE) (A : Type) := X.t → A

@[rocq_alias EMap.init]
def init (X : EQUALITY_TYPE) {A : Type} (v : A) : t X A :=
  fun _ => v

@[rocq_alias EMap.get]
def get (X : EQUALITY_TYPE) {A : Type} (x : X.t) (m : t X A) : A :=
  m x

@[rocq_alias EMap.set]
def set (X : EQUALITY_TYPE) {A : Type} (x : X.t) (v : A)
    (m : t X A) : t X A :=
  fun y => match X.eq y x with
    | isTrue _ => v
    | isFalse _ => m y

@[rocq_alias EMap.gi]
theorem gi (X : EQUALITY_TYPE) {A : Type} (i : X.t) (x : A) :
    init X x i = x := rfl

@[rocq_alias EMap.gss]
theorem gss (X : EQUALITY_TYPE) {A : Type} (i : X.t) (x : A) (m : t X A) :
    set X i x m i = x := by
  unfold set
  cases X.eq i i with
  | isTrue => rfl
  | isFalse H => exact (H rfl).elim

@[rocq_alias EMap.gso]
theorem gso (X : EQUALITY_TYPE) {A : Type} (i j : X.t) (x : A)
    (m : t X A) (H : i ≠ j) : set X j x m i = m i := by
  unfold set
  cases X.eq i j with
  | isTrue Hij => exact (H Hij).elim
  | isFalse => rfl

@[rocq_alias EMap.gsspec]
theorem gsspec (X : EQUALITY_TYPE) {A : Type} (i j : X.t) (x : A)
    (m : t X A) :
    get X i (set X j x m) =
      match X.eq i j with
      | isTrue _ => x
      | isFalse _ => get X i m := by
  unfold get set
  cases X.eq i j <;> rfl

@[rocq_alias EMap.gsident]
theorem gsident (X : EQUALITY_TYPE) {A : Type} (i j : X.t) (m : t X A) :
    get X j (set X i (get X i m) m) = get X j m := by
  unfold get set
  cases X.eq j i with
  | isTrue H => subst j; rfl
  | isFalse => rfl

@[rocq_alias EMap.map]
def map (X : EQUALITY_TYPE) {A B : Type} (f : A → B) (m : t X A) : t X B :=
  fun x => f (m x)

@[rocq_alias EMap.gmap]
theorem gmap (X : EQUALITY_TYPE) {A B : Type} (f : A → B)
    (i : X.t) (m : t X A) :
    get X i (map X f m) = f (get X i m) := rfl

end EMap

end ClightPlus
