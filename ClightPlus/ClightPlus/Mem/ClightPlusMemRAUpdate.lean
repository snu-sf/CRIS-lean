/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus memory-resource updates

Lean port of `mem/ClightPlusMemRAUpdate.v`.
-/

namespace ClightPlus

open Iris Iris.Discrete Iris.Discrete.CMRA Iris.Std CRIS

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

noncomputable section

section MemURAUX

@[rocq_alias memUR_change_equiv1]
theorem memUR_change_equiv1 (p' p : _pointstoRA) (a : _allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA) (EQ : p = p') :
    ((((p, a), s), c) : memUR) = ((((p', a), s), c) : memUR) := by
  subst p'
  rfl

@[rocq_alias memUR_change_equiv2]
theorem memUR_change_equiv2 (a' : _allocatedRA) (p : _pointstoRA)
    (a : _allocatedRA) (s : _blocksizeRA) (c : _blockaddressRA)
    (EQ : a = a') :
    ((((p, a), s), c) : memUR) = ((((p, a'), s), c) : memUR) := by
  subst a'
  rfl

@[rocq_alias memUR_change_equiv3]
theorem memUR_change_equiv3 (s' : _blocksizeRA) (p : _pointstoRA)
    (a : _allocatedRA) (s : _blocksizeRA) (c : _blockaddressRA)
    (EQ : s = s') :
    ((((p, a), s), c) : memUR) = ((((p, a), s'), c) : memUR) := by
  subst s'
  rfl

@[rocq_alias memUR_change_equiv4]
theorem memUR_change_equiv4 (c' : _blockaddressRA) (p : _pointstoRA)
    (a : _allocatedRA) (s : _blocksizeRA) (c : _blockaddressRA)
    (EQ : c = c') :
    ((((p, a), s), c) : memUR) = ((((p, a), s), c') : memUR) := by
  subst c'
  rfl

end MemURAUX

section PROPS

@[rocq_alias mem_split]
theorem mem_split (blk : block) (z : _root_.Int) (mvl : List memval)
    (qp : Iris.Std.Qp) (tg : tag) (qa : Iris.Std.Qp) (sz : _root_.Int) :
    ((((Iris.Discrete.Auth.frag (__points_to blk z mvl qp),
          Iris.Discrete.Auth.frag (__allocated_with blk tg qa)),
        __has_size (some blk) sz),
      (Iris.Discrete.CMRA.unit : _blockaddressRA)) : memUR) =
      (((_points_to blk z mvl qp : memUR) •
        (_allocated_with blk tg qa : memUR)) : memUR) •
        (_has_size (some blk) sz : memUR) := by
  unfold _points_to _allocated_with _has_size
  change
    (((Iris.Discrete.Auth.frag (__points_to blk z mvl qp),
          Iris.Discrete.Auth.frag (__allocated_with blk tg qa)),
        __has_size (some blk) sz),
      (Iris.Discrete.CMRA.unit : _blockaddressRA)) =
    (((
        (Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat) (__points_to blk z mvl qp) •
          (Iris.Discrete.CMRA.unit : _pointstoRA)) • (Iris.Discrete.CMRA.unit : _pointstoRA),
        ((Iris.Discrete.CMRA.unit : _allocatedRA) •
          Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat) (__allocated_with blk tg qa)) •
          (Iris.Discrete.CMRA.unit : _allocatedRA)),
      ((Iris.Discrete.CMRA.unit : _blocksizeRA) • (Iris.Discrete.CMRA.unit : _blocksizeRA)) •
        __has_size (some blk) sz),
      ((Iris.Discrete.CMRA.unit : _blockaddressRA) •
        (Iris.Discrete.CMRA.unit : _blockaddressRA)) •
        (Iris.Discrete.CMRA.unit : _blockaddressRA))
  simp only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]

private theorem shot_idempotent {A : Type _} (a : A) :
    (some (Shot a) : Option (oneshotR A)) • some (Shot a) = some (Shot a) := by
  change some (Csum.inr (Agree.toAgree a • Agree.toAgree a) : oneshotR A) = _
  rw [Iris.Discrete.Agree.agree_idemp]
  rfl

@[rocq_alias mem_split_capture]
theorem mem_split_capture (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA) (blk : block)
    (tg : tag) (qa : Iris.Std.Qp) (addr : ptrofs) :
    ((((Iris.Discrete.Auth.authFull p,
          (Iris.Discrete.Auth.authFull a : _allocatedRA) •
            Iris.Discrete.Auth.frag (__allocated_with blk tg qa)),
        s), update c (some blk) (some (Shot addr))) : memUR) =
      Iris.Discrete.CMRA.op (α := memUR)
        (Iris.Discrete.CMRA.op (α := memUR)
          (((Iris.Discrete.Auth.authFull p, Iris.Discrete.Auth.authFull a),
            s), update c (some blk) (some (Shot addr)))
          (_allocated_with blk tg qa))
        (_has_base (some blk) addr) := by
  unfold _allocated_with _has_base
  let P : _pointstoRA := Iris.Discrete.Auth.authFull p
  let A : _allocatedRA :=
    (Iris.Discrete.Auth.authFull a : _allocatedRA) •
      Iris.Discrete.Auth.frag (__allocated_with blk tg qa)
  let S : _blocksizeRA := s
  let C : _blockaddressRA := update c (some blk) (some (Shot addr))
  change
    (((P, A), S), C) =
      (((
          (P • (Iris.Discrete.CMRA.unit : _pointstoRA)) •
            (Iris.Discrete.CMRA.unit : _pointstoRA),
          A • (Iris.Discrete.CMRA.unit : _allocatedRA)),
        (S • (Iris.Discrete.CMRA.unit : _blocksizeRA)) •
          (Iris.Discrete.CMRA.unit : _blocksizeRA)),
      (C • (Iris.Discrete.CMRA.unit : _blockaddressRA)) • __has_base (some blk) addr)
  simp only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
  congr 1
  funext ob
  cases ob with
  | none =>
      simp [C, update, __has_base, Iris.Option.op_none_right_id]
  | some b =>
      by_cases H : b = blk
      · subst b
        simp [C, update, __has_base, shot_idempotent]
      · simp [C, update, __has_base, H, Ne.symm H, Iris.Option.op_none_right_id]

@[rocq_alias Qp_add_contra]
theorem Qp_add_contra (q r : Iris.Std.Qp) (H : q = q + r) : False := by
  have Hlt := Iris.Std.Qp.lt_add_l q r
  rw [← H] at Hlt
  exact Iris.Std.Irreflexive.irreflexivity q Hlt

@[rocq_alias DfracOwn_add_contra]
theorem DfracOwn_add_contra (q : Iris.Std.Qp) (d : Iris.Discrete.DFrac Iris.Std.Qp)
    (H : Iris.Discrete.DFrac.own q = Iris.Discrete.DFrac.own q • d) : False := by
  cases d with
  | own r =>
      change Iris.Discrete.DFrac.own q = Iris.Discrete.DFrac.own (q + r) at H
      have H := Iris.Discrete.DFrac.own.inj H
      exact Qp_add_contra q r H
  | discard => cases H
  | ownDiscard r => cases H

@[rocq_alias to_agree_op_equiv]
theorem to_agree_op_equiv {A : Type _} (a b : A) (x : Iris.Discrete.Agree A)
    (H : Agree.toAgree a • x = Agree.toAgree b) : a = b := by
  apply Iris.Discrete.Agree.toAgree_inj
  exact Iris.Agree.valid_included Iris.Agree.toAgree_valid ⟨x, H.symm⟩

@[rocq_alias auth_des_weak]
theorem auth_des_weak {A : Type _} [UCMRA A] (b : A)
    (c : Iris.Discrete.Auth Iris.Discrete.PNat A)
    (WF : ✓ ((Iris.Discrete.Auth.authFull b : Iris.Discrete.Auth Iris.Discrete.PNat A) • c)) :
    ∃ a f,
      c = ((Iris.Discrete.Auth.authFull a : Iris.Discrete.Auth Iris.Discrete.PNat A) •
          (Iris.Discrete.Auth.frag f : Iris.Discrete.Auth Iris.Discrete.PNat A)) ∨
      c = (Iris.Discrete.Auth.frag f : Iris.Discrete.Auth Iris.Discrete.PNat A) := by
  rcases c with ⟨ca, cf⟩
  cases ca with
  | none =>
      exact ⟨b, cf, Or.inr rfl⟩
  | some dag =>
      rcases dag with ⟨dq, ag⟩
      exfalso
      have Hdq : ✓ (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat) • dq) := WF.1
      exact Iris.Discrete.CMRA.exclusive_l dq Hdq

@[rocq_alias auth_des_white]
theorem auth_des_white {A : Type _} [UCMRA A] (a : A)
    (w : Iris.Discrete.Auth Iris.Discrete.PNat A)
    (WF : ✓ ((Iris.Discrete.Auth.authFull a : Iris.Discrete.Auth Iris.Discrete.PNat A) • w)) :
    ∃ f, w = (Iris.Discrete.Auth.frag f : Iris.Discrete.Auth Iris.Discrete.PNat A) := by
  rcases auth_des_weak a w WF with ⟨a', f, H | H⟩
  · exfalso
    rw [H, Iris.Discrete.CMRA.assoc] at WF
    exact (Iris.Discrete.Auth.auth_op_valid.mp (Iris.Discrete.CMRA.valid_op_left WF)).elim
  · exact ⟨f, H⟩

@[rocq_alias auth_des_weak2]
theorem auth_des_weak2 {A : Type _} [UCMRA A] (b w : A)
    (c : Iris.Discrete.Auth Iris.Discrete.PNat A)
    (WF : ✓ (((Iris.Discrete.Auth.authFull b : Iris.Discrete.Auth Iris.Discrete.PNat A) •
      (Iris.Discrete.Auth.frag w : Iris.Discrete.Auth Iris.Discrete.PNat A)) • c)) :
    ∃ a f,
      c = ((Iris.Discrete.Auth.authFull a : Iris.Discrete.Auth Iris.Discrete.PNat A) •
          (Iris.Discrete.Auth.frag f : Iris.Discrete.Auth Iris.Discrete.PNat A)) ∨
      c = (Iris.Discrete.Auth.frag f : Iris.Discrete.Auth Iris.Discrete.PNat A) := by
  rcases c with ⟨ca, cf⟩
  cases ca with
  | none =>
      exact ⟨b, cf, Or.inr rfl⟩
  | some dag =>
      rcases dag with ⟨dq, ag⟩
      exfalso
      have Hdq : ✓ (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat) • dq) := WF.1
      exact Iris.Discrete.CMRA.exclusive_l dq Hdq

@[rocq_alias auth_des_white2]
theorem auth_des_white2 {A : Type _} [UCMRA A] (a f : A)
    (w : Iris.Discrete.Auth Iris.Discrete.PNat A)
    (WF : ✓ (((Iris.Discrete.Auth.authFull a : Iris.Discrete.Auth Iris.Discrete.PNat A) •
      (Iris.Discrete.Auth.frag f : Iris.Discrete.Auth Iris.Discrete.PNat A)) • w)) :
    ∃ f', w = (Iris.Discrete.Auth.frag f' : Iris.Discrete.Auth Iris.Discrete.PNat A) := by
  rcases auth_des_weak2 a f w WF with ⟨a', f', H | H⟩
  · exfalso
    rw [H, Iris.Discrete.CMRA.assoc] at WF
    have Hauth : ✓ ((Iris.Discrete.Auth.authFull a : Iris.Discrete.Auth Iris.Discrete.PNat A) •
        Iris.Discrete.Auth.authFull a') := by
      exact Iris.Discrete.CMRA.valid_of_included
        (Iris.Discrete.CMRA.inc_op_left
          ((Iris.Discrete.Auth.authFull a : Iris.Discrete.Auth Iris.Discrete.PNat A) •
            Iris.Discrete.Auth.authFull a')
          ((Iris.Discrete.Auth.frag f : Iris.Discrete.Auth Iris.Discrete.PNat A) •
            (Iris.Discrete.Auth.frag f' : Iris.Discrete.Auth Iris.Discrete.PNat A)))
        (by simpa [Iris.Discrete.CMRA.assoc, Iris.Discrete.CMRA.comm] using WF)
    exact (Iris.Discrete.Auth.auth_op_valid.mp Hauth).elim
  · exact ⟨f', H⟩

@[rocq_alias Some_Pending_Shot_invalid]
theorem Some_Pending_Shot_invalid {A : Type _}
    (x : Option (oneshotR A)) (z : A)
    (H : some Pending • x = some (Shot z)) : False := by
  cases x with
  | none => cases H
  | some x =>
      cases x <;> cases H

@[rocq_alias _pointstoRA_discrete]
theorem _pointstoRA_discrete : True := trivial

@[rocq_alias _allocatedRA_discrete]
theorem _allocatedRA_discrete : True := trivial

@[rocq_alias _blocksizeRA_discrete]
theorem _blocksizeRA_discrete : True := trivial

@[rocq_alias _blockaddressRA_discrete]
theorem _blockaddressRA_discrete : True := trivial

/- The duplicate Coq `memUR_discrete` proof is represented by the declaration
   already exported from `ClightPlusMemRA`. -/

private theorem unit_local_update_alloc {A : Type _} [UCMRA A]
    (x : A) (Hx : ✓ x) :
    ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) : A × A) ~l~>₀ (x, x) := by
  rw [Iris.Discrete.local_update_unital]
  intro z _ H
  rw [Iris.Discrete.CMRA.unit_left_id] at H
  subst z
  exact ⟨Hx, (Iris.Discrete.CMRA.unit_right_id x).symm⟩

private theorem discreteFun_alloc_local_update {K V : Type _} [UCMRA V]
    (f g : K -d> V)
    (H : ∀ k, g k = Iris.Discrete.CMRA.unit ∨ (f k = Iris.Discrete.CMRA.unit ∧ ✓ g k)) :
    (f, (Iris.Discrete.CMRA.unit : K -d> V)) ~l~>₀ (f • g, g) := by
  apply discreteFunLocalUpdate
  intro k
  change (f k, (Iris.Discrete.CMRA.unit : V)) ~l~>₀ (f k • g k, g k)
  rcases H k with Hg | ⟨Hf, Hvg⟩
  · rw [Hg]
    simpa only [discreteFunLookupOp, Iris.Discrete.CMRA.unit_right_id] using
      (Iris.Discrete.LocalUpdate.id (f k, (Iris.Discrete.CMRA.unit : V)))
  · rw [Hf]
    simpa only [discreteFunLookupOp, Iris.Discrete.CMRA.unit_left_id] using
      unit_local_update_alloc (g k) Hvg

private theorem points_alloc_local_update (p : __pointstoRA) (blk : block)
    (z : _root_.Int) (mvl : List memval) (qp : Iris.Std.Qp)
    (Qprange : qp ≤ (1 : Iris.Std.Qp))
    (UP : ∀ ofs : _root_.Int,
      z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length →
        p blk ofs = Iris.Discrete.CMRA.unit) :
    (p, (Iris.Discrete.CMRA.unit : __pointstoRA)) ~l~>₀
      (p • __points_to blk z mvl qp, __points_to blk z mvl qp) := by
  apply discreteFunLocalUpdate
  intro b
  change (p b, (Iris.Discrete.CMRA.unit : _root_.Int -d>
      Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))) ~l~>₀
    (p b • __points_to blk z mvl qp b,
      __points_to blk z mvl qp b)
  by_cases Hb : b = blk
  · subst b
    apply discreteFun_alloc_local_update
    intro ofs
    by_cases Hrange : z ≤ ofs ∧
        ofs < z + _root_.Int.ofNat mvl.length
    · cases Hmv : mvl[_root_.Int.toNat (ofs - z)]? with
      | none =>
          apply Or.inl
          change __points_to blk z mvl qp blk ofs =
            (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))
          simp [__points_to, Hrange, Hmv]
      | some mv =>
          refine Or.inr ⟨UP ofs Hrange, ?_⟩
          have Hv : ✓ (some (DFracAgree.Frac.mk qp mv) :
              Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) :=
            ⟨Qprange, Iris.Agree.toAgree_valid⟩
          have Hcond : blk = blk ∧ z ≤ ofs ∧
              ofs < z + _root_.Int.ofNat mvl.length := ⟨rfl, Hrange⟩
          rw [__points_to, if_pos Hcond, Hmv]
          exact Hv
    · apply Or.inl
      change __points_to blk z mvl qp blk ofs =
        (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))
      have Hcond : ¬ (blk = blk ∧ z ≤ ofs ∧
          ofs < z + _root_.Int.ofNat mvl.length) := fun H => Hrange H.2
      rw [__points_to, if_neg Hcond]
  · have Hg : __points_to blk z mvl qp b =
        (Iris.Discrete.CMRA.unit : _root_.Int -d>
          Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) := by
      funext ofs
      change __points_to blk z mvl qp b ofs =
        (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))
      have Hcond : ¬ (b = blk ∧ z ≤ ofs ∧
          ofs < z + _root_.Int.ofNat mvl.length) := fun H => Hb H.1
      rw [__points_to, if_neg Hcond]
    rw [Hg]
    simpa only [Iris.Discrete.CMRA.unit_right_id] using
      (Iris.Discrete.LocalUpdate.id (p b,
        (Iris.Discrete.CMRA.unit : _root_.Int -d>
          Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))))

private theorem allocated_alloc_local_update (a : __allocatedRA)
    (blk : block) (tg : tag) (qa : Iris.Std.Qp) (Qarange : qa ≤ (1 : Iris.Std.Qp))
    (UA : a blk = Iris.Discrete.CMRA.unit) :
    (a, (Iris.Discrete.CMRA.unit : __allocatedRA)) ~l~>₀
      (a • __allocated_with blk tg qa, __allocated_with blk tg qa) := by
  apply discreteFun_alloc_local_update
  intro b
  by_cases Hb : b = blk
  · subst b
    refine Or.inr ⟨UA, ?_⟩
    have Hv : ✓ (some (DFracAgree.Frac.mk qa tg) :
        Option (DFracAgree.DFracAgreeR Iris.Std.Qp tagO)) := ⟨Qarange, Iris.Agree.toAgree_valid⟩
    simpa [__allocated_with] using Hv
  · apply Or.inl
    change __allocated_with blk tg qa b =
      (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp tagO))
    simp [__allocated_with, Hb]

private theorem some_pending_update_shot {A : Type _} (z : A) :
    (some (Pending : oneshotR A) : Option (oneshotR A)) ~~>₀
      some (Shot z) := by
  intro mz Hv
  cases mz with
  | none => exact Iris.Agree.toAgree_valid
  | some y =>
      cases y with
      | none => exact Iris.Agree.toAgree_valid
      | some y =>
          unfold Pending at Hv
          change ✓ (Csum.inl (Excl.excl ()) : oneshotR A) • y at Hv
          exact (Iris.Discrete.CMRA.exclusive_l y Hv).elim

private theorem pending_update_shot (s : _blocksizeRA) (blk : block)
    (sz : _root_.Int) (BS : s (some blk) = some Pending) :
    s ~~>₀ update s (some blk) (some (Shot sz)) := by
  apply discreteFunUpdate
  intro ob
  by_cases Hob : ob = some blk
  · subst ob
    rw [update_same_blk, BS]
    exact some_pending_update_shot sz
  · rw [update_diff_blk _ _ _ _ (Ne.symm Hob)]
    exact Iris.Discrete.Update.id

private theorem update_shot_op_has_size (s : _blocksizeRA) (blk : block)
    (sz : _root_.Int) :
    update s (some blk) (some (Shot sz)) • __has_size (some blk) sz =
      update s (some blk) (some (Shot sz)) := by
  funext ob
  cases ob with
  | none => simp [update, __has_size, Iris.Option.op_none_right_id]
  | some b =>
      by_cases H : b = blk
      · subst b
        simp [update, __has_size, shot_idempotent]
      · simp [update, __has_size, H, Ne.symm H, Iris.Option.op_none_right_id]

private theorem pending_update_address_shot (c : _blockaddressRA)
    (blk : block) (addr : ptrofs)
    (BC : c (some blk) = some Pending) :
    c ~~>₀ update c (some blk) (some (Shot addr)) := by
  apply discreteFunUpdate
  intro ob
  by_cases Hob : ob = some blk
  · subst ob
    rw [update_same_blk, BC]
    exact some_pending_update_shot addr
  · rw [update_diff_blk _ _ _ _ (Ne.symm Hob)]
    exact Iris.Discrete.Update.id

private theorem update_shot_op_has_base (c : _blockaddressRA) (blk : block)
    (addr : ptrofs) :
    update c (some blk) (some (Shot addr)) • __has_base (some blk) addr =
      update c (some blk) (some (Shot addr)) := by
  funext ob
  cases ob with
  | none => simp [update, __has_base, Iris.Option.op_none_right_id]
  | some b =>
      by_cases H : b = blk
      · subst b
        simp [update, __has_base, shot_idempotent]
      · simp [update, __has_base, H, Ne.symm H, Iris.Option.op_none_right_id]

private theorem dfracAgree_some_dealloc_local_update {A : Type _}
    (q : Iris.Std.Qp) (v : A) :
    ((some (DFracAgree.Frac.mk q v), some (DFracAgree.Frac.mk q v)) :
      Option (DFracAgree.DFracAgreeR Iris.Std.Qp A) ×
        Option (DFracAgree.DFracAgreeR Iris.Std.Qp A)) ~l~>₀
      ((none, none) : Option (DFracAgree.DFracAgreeR Iris.Std.Qp A) ×
        Option (DFracAgree.DFracAgreeR Iris.Std.Qp A)) := by
  rw [Iris.Discrete.local_update_unital]
  intro mz _ HEq
  cases mz with
  | none => exact ⟨trivial, rfl⟩
  | some y =>
      exfalso
      rcases y with ⟨dq, ag⟩
      change some (DFracAgree.Frac.mk q v) =
        some (DFracAgree.Frac.mk q v • (dq, ag)) at HEq
      have HEqPair := Option.some.inj HEq
      have HEq' : Iris.Discrete.DFrac.own q = Iris.Discrete.DFrac.own q • dq :=
        congrArg Prod.fst HEqPair
      exact DfracOwn_add_contra q dq HEq'

private theorem points_free_local_update (p : __pointstoRA) (blk : block)
    (z : _root_.Int) (mvl : List memval) (qp : Iris.Std.Qp)
    (UP : ∀ ofs : _root_.Int,
      z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length →
        p blk ofs = __points_to blk z mvl qp blk ofs) :
    (p, __points_to blk z mvl qp) ~l~>₀
      (update p blk (fun ofs =>
          if z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length then
            Iris.Discrete.CMRA.unit
          else p blk ofs),
        (Iris.Discrete.CMRA.unit : __pointstoRA)) := by
  apply discreteFunLocalUpdate
  intro b
  change
    (p b, __points_to blk z mvl qp b) ~l~>₀
      (update p blk (fun ofs =>
          if z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length then
            Iris.Discrete.CMRA.unit
          else p blk ofs) b,
        (Iris.Discrete.CMRA.unit : _root_.Int -d>
          Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)))
  by_cases Hb : b = blk
  · subst b
    rw [update_same_blk]
    apply discreteFunLocalUpdate
    intro ofs
    rw [show (Iris.Discrete.CMRA.unit : _root_.Int -d>
        Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) ofs =
      (Iris.Discrete.CMRA.unit : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) from rfl]
    change
      (p blk ofs, __points_to blk z mvl qp blk ofs) ~l~>₀
        ((if z ≤ ofs ∧
            ofs < z + _root_.Int.ofNat mvl.length then Iris.Discrete.CMRA.unit
          else p blk ofs),
        (Iris.Discrete.CMRA.unit : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)))
    by_cases Hrange : z ≤ ofs ∧
        ofs < z + _root_.Int.ofNat mvl.length
    · have HP := UP ofs Hrange
      rw [if_pos Hrange]
      cases Hmv : mvl[_root_.Int.toNat (ofs - z)]? with
      | none =>
          have HN : __points_to blk z mvl qp blk ofs =
              (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) := by
            simp [__points_to, Hrange, Hmv]
          rw [HN] at HP
          rw [HN, HP]
          simpa using!
            (Iris.Discrete.LocalUpdate.id
              ((none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)), none))
      | some mv =>
          have Hcond : blk = blk ∧ z ≤ ofs ∧
              ofs < z + _root_.Int.ofNat mvl.length := ⟨rfl, Hrange⟩
          have HN : __points_to blk z mvl qp blk ofs =
              some (DFracAgree.Frac.mk qp mv) := by
            rw [__points_to, if_pos Hcond, Hmv]
          rw [HP, HN]
          exact dfracAgree_some_dealloc_local_update qp mv
    · have Hcond : ¬ (blk = blk ∧ z ≤ ofs ∧
          ofs < z + _root_.Int.ofNat mvl.length) := fun H => Hrange H.2
      rw [if_neg Hrange]
      have HN : __points_to blk z mvl qp blk ofs =
          (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) := by
        rw [__points_to, if_neg Hcond]
      rw [HN]
      simpa using!
        (Iris.Discrete.LocalUpdate.id
          (p blk ofs,
            (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))))
  · have HN : __points_to blk z mvl qp b =
        (Iris.Discrete.CMRA.unit : _root_.Int -d>
          Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) := by
      funext ofs
      change __points_to blk z mvl qp b ofs =
        (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))
      simp [__points_to, Hb]
    rw [HN]
    have HU : update p blk (fun ofs =>
        if z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length then
          Iris.Discrete.CMRA.unit
        else p blk ofs) b = p b :=
      update_diff_blk _ _ _ _ (Ne.symm Hb)
    rw [HU]
    exact Iris.Discrete.LocalUpdate.id _

private theorem allocated_free_local_update (a : __allocatedRA)
    (blk : block) (tg : tag) (qa : Iris.Std.Qp)
    (UA : a blk = some (DFracAgree.Frac.mk qa tg)) :
    (a, __allocated_with blk tg qa) ~l~>₀
      (update a blk Iris.Discrete.CMRA.unit, (Iris.Discrete.CMRA.unit : __allocatedRA)) := by
  apply discreteFunLocalUpdate
  intro b
  change (a b, __allocated_with blk tg qa b) ~l~>₀
    (update a blk Iris.Discrete.CMRA.unit b,
      (Iris.Discrete.CMRA.unit : Option (DFracAgree.DFracAgreeR Iris.Std.Qp tagO)))
  by_cases Hb : b = blk
  · subst b
    rw [UA]
    simpa [__allocated_with, update] using!
      dfracAgree_some_dealloc_local_update qa tg
  · have HN : __allocated_with blk tg qa b =
        (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp tagO)) := by
      simp [__allocated_with, Hb]
    rw [HN]
    have HU : update a blk Iris.Discrete.CMRA.unit b = a b :=
      update_diff_blk _ _ _ _ (Ne.symm Hb)
    rw [HU]
    exact Iris.Discrete.LocalUpdate.id _

private theorem dfracAgree_some_replace_local_update {A : Type _}
    (q : Iris.Std.Qp) (v v' : A) :
    ((some (DFracAgree.Frac.mk q v), some (DFracAgree.Frac.mk q v)) :
      Option (DFracAgree.DFracAgreeR Iris.Std.Qp A) ×
        Option (DFracAgree.DFracAgreeR Iris.Std.Qp A)) ~l~>₀
      ((some (DFracAgree.Frac.mk q v'), some (DFracAgree.Frac.mk q v')) :
        Option (DFracAgree.DFracAgreeR Iris.Std.Qp A) ×
          Option (DFracAgree.DFracAgreeR Iris.Std.Qp A)) := by
  rw [Iris.Discrete.local_update_unital]
  intro mz Hv HEq
  cases mz with
  | none => exact ⟨⟨Hv.1, Iris.Agree.toAgree_valid⟩, rfl⟩
  | some y =>
      exfalso
      rcases y with ⟨dq, ag⟩
      change some (DFracAgree.Frac.mk q v) =
        some (DFracAgree.Frac.mk q v • (dq, ag)) at HEq
      have HEqPair := Option.some.inj HEq
      have HEq' : Iris.Discrete.DFrac.own q = Iris.Discrete.DFrac.own q • dq :=
        congrArg Prod.fst HEqPair
      exact DfracOwn_add_contra q dq HEq'

private theorem points_store_local_update (p : __pointstoRA) (blk : block)
    (z : _root_.Int) (mvl mvl' : List memval) (qp : Iris.Std.Qp)
    (EQ : mvl.length = mvl'.length)
    (UP : ∀ ofs : _root_.Int,
      z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length →
        p blk ofs = __points_to blk z mvl qp blk ofs) :
    (p, __points_to blk z mvl qp) ~l~>₀
      (update p blk (fun ofs =>
          if z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl'.length then
            match mvl'[_root_.Int.toNat (ofs - z)]? with
            | some mv => some (DFracAgree.Frac.mk qp mv)
            | none => Iris.Discrete.CMRA.unit
          else p blk ofs),
        __points_to blk z mvl' qp) := by
  apply discreteFunLocalUpdate
  intro b
  change
    (p b, __points_to blk z mvl qp b) ~l~>₀
      (update p blk (fun ofs =>
          if z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl'.length then
            match mvl'[_root_.Int.toNat (ofs - z)]? with
            | some mv => some (DFracAgree.Frac.mk qp mv)
            | none => Iris.Discrete.CMRA.unit
          else p blk ofs) b,
        __points_to blk z mvl' qp b)
  by_cases Hb : b = blk
  · subst b
    rw [update_same_blk]
    apply discreteFunLocalUpdate
    intro ofs
    change
      (p blk ofs, __points_to blk z mvl qp blk ofs) ~l~>₀
        ((if z ≤ ofs ∧
              ofs < z + _root_.Int.ofNat mvl'.length then
            match mvl'[_root_.Int.toNat (ofs - z)]? with
            | some mv => some (DFracAgree.Frac.mk qp mv)
            | none => Iris.Discrete.CMRA.unit
          else p blk ofs),
        __points_to blk z mvl' qp blk ofs)
    by_cases Hrange : z ≤ ofs ∧
        ofs < z + _root_.Int.ofNat mvl.length
    · have Hrange' : z ≤ ofs ∧
          ofs < z + _root_.Int.ofNat mvl'.length := by
        simpa [EQ] using Hrange
      have Hidx : _root_.Int.toNat (ofs - z) < mvl.length := by
        rw [_root_.Int.toNat_lt (by omega)]
        have Hcast : (_root_.Int.ofNat mvl.length : _root_.Int) =
            (mvl.length : _root_.Int) := rfl
        rw [Hcast] at Hrange
        omega
      have Hidx' : _root_.Int.toNat (ofs - z) < mvl'.length := by
        simpa [EQ] using Hidx
      obtain ⟨mv0, Hmv⟩ : ∃ mv0 : memval,
          mvl[_root_.Int.toNat (ofs - z)]? = some mv0 := by
        cases H : mvl[_root_.Int.toNat (ofs - z)]? with
        | none =>
            exact False.elim
              (Nat.not_le_of_lt Hidx (List.getElem?_eq_none_iff.mp H))
        | some mv0 => exact ⟨mv0, rfl⟩
      obtain ⟨mv1, Hmv'⟩ : ∃ mv1 : memval,
          mvl'[_root_.Int.toNat (ofs - z)]? = some mv1 := by
        cases H : mvl'[_root_.Int.toNat (ofs - z)]? with
        | none =>
            exact False.elim
              (Nat.not_le_of_lt Hidx' (List.getElem?_eq_none_iff.mp H))
        | some mv1 => exact ⟨mv1, rfl⟩
      have HOld : __points_to blk z mvl qp blk ofs =
          some (DFracAgree.Frac.mk qp mv0) := by
        have Hcond : blk = blk ∧ z ≤ ofs ∧
            ofs < z + _root_.Int.ofNat mvl.length := ⟨rfl, Hrange⟩
        rw [__points_to, if_pos Hcond, Hmv]
      have HNew : __points_to blk z mvl' qp blk ofs =
          some (DFracAgree.Frac.mk qp mv1) := by
        have Hcond : blk = blk ∧ z ≤ ofs ∧
            ofs < z + _root_.Int.ofNat mvl'.length := ⟨rfl, Hrange'⟩
        rw [__points_to, if_pos Hcond, Hmv']
      rw [UP ofs Hrange, HOld, HNew, if_pos Hrange', Hmv']
      exact dfracAgree_some_replace_local_update qp mv0 mv1
    · have Hrange' : ¬ (z ≤ ofs ∧
          ofs < z + _root_.Int.ofNat mvl'.length) := by
        simpa [EQ] using Hrange
      have HOld : __points_to blk z mvl qp blk ofs =
          (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) := by
        have Hcond : ¬ (blk = blk ∧ z ≤ ofs ∧
            ofs < z + _root_.Int.ofNat mvl.length) := fun H => Hrange H.2
        rw [__points_to, if_neg Hcond]
      have HNew : __points_to blk z mvl' qp blk ofs =
          (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) := by
        have Hcond : ¬ (blk = blk ∧ z ≤ ofs ∧
            ofs < z + _root_.Int.ofNat mvl'.length) := fun H => Hrange' H.2
        rw [__points_to, if_neg Hcond]
      rw [HOld, HNew, if_neg Hrange']
      exact Iris.Discrete.LocalUpdate.id _
  · have HOld : __points_to blk z mvl qp b =
        (Iris.Discrete.CMRA.unit : _root_.Int -d>
          Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) := by
      funext ofs
      change __points_to blk z mvl qp b ofs =
        (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))
      simp [__points_to, Hb]
    have HNew : __points_to blk z mvl' qp b =
        (Iris.Discrete.CMRA.unit : _root_.Int -d>
          Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)) := by
      funext ofs
      change __points_to blk z mvl' qp b ofs =
        (none : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO))
      simp [__points_to, Hb]
    rw [HOld, HNew]
    have HU : update p blk (fun ofs =>
        if z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl'.length then
          match mvl'[_root_.Int.toNat (ofs - z)]? with
          | some mv => some (DFracAgree.Frac.mk qp mv)
          | none => Iris.Discrete.CMRA.unit
        else p blk ofs) b = p b :=
      update_diff_blk _ _ _ _ (Ne.symm Hb)
    rw [HU]
    exact Iris.Discrete.LocalUpdate.id _

private theorem points_to_none_iff_of_length_eq (blk : block)
    (z : _root_.Int) (mvl mvl' : List memval) (qp : Iris.Std.Qp)
    (EQ : mvl.length = mvl'.length) (b : block) (ofs : _root_.Int) :
    __points_to blk z mvl qp b ofs = none ↔
      __points_to blk z mvl' qp b ofs = none := by
  by_cases Hcond : b = blk ∧ z ≤ ofs ∧
      ofs < z + _root_.Int.ofNat mvl.length
  · have Hcond' : b = blk ∧ z ≤ ofs ∧
        ofs < z + _root_.Int.ofNat mvl'.length := by
      simpa [EQ] using Hcond
    rw [__points_to, if_pos Hcond, __points_to, if_pos Hcond']
    cases H0 : mvl[_root_.Int.toNat (ofs - z)]? with
    | none =>
        cases H1 : mvl'[_root_.Int.toNat (ofs - z)]? with
        | none => simp
        | some _ =>
            have Hge := List.getElem?_eq_none_iff.mp H0
            have Hlt := (List.getElem?_eq_some_iff.mp H1).1
            omega
    | some _ =>
        cases H1 : mvl'[_root_.Int.toNat (ofs - z)]? with
        | none =>
            have Hlt := (List.getElem?_eq_some_iff.mp H0).1
            have Hge := List.getElem?_eq_none_iff.mp H1
            omega
        | some _ => simp
  · have Hcond' : ¬ (b = blk ∧ z ≤ ofs ∧
        ofs < z + _root_.Int.ofNat mvl'.length) := by
      simpa [EQ] using Hcond
    rw [__points_to, if_neg Hcond, __points_to, if_neg Hcond']

private theorem dfracAgree_result_some_of_same_support {A : Type _}
    (old new frame : Option (DFracAgree.DFracAgreeR Iris.Std.Qp A))
    (dq : Iris.Discrete.DFrac Iris.Std.Qp) (v : A) (Hsupport : old = none ↔ new = none)
    (Hvalid : ✓ old • frame)
    (Hnew : new • frame = some (dq, Agree.toAgree v)) :
    ∃ dq' v', old • frame = some (dq', Agree.toAgree v') := by
  cases old with
  | none =>
      have HnewNone := Hsupport.mp rfl
      subst new
      exact ⟨dq, v, by simpa only [Iris.Discrete.CMRA.unit_left_id] using Hnew⟩
  | some old =>
      rcases old with ⟨dq0, ag0⟩
      cases frame with
      | none =>
          change ✓ (dq0, ag0) at Hvalid
          obtain ⟨v0, h⟩ := Iris.Agree.toAgree_uninj Hvalid.2
          exact ⟨dq0, v0, congrArg (fun x => some (dq0, x)) h.symm⟩
      | some frame =>
          rcases frame with ⟨dq1, ag1⟩
          change ✓ (dq0 • dq1, ag0 • ag1) at Hvalid
          obtain ⟨v0, h⟩ := Iris.Agree.toAgree_uninj Hvalid.2
          exact ⟨dq0 • dq1, v0, congrArg (fun x => some (dq0 • dq1, x)) h.symm⟩

private theorem auth_allocated_lookup (a f : __allocatedRA)
    (Hvalid : ✓ ((Iris.Discrete.Auth.authFull a : _allocatedRA) •
      Iris.Discrete.Auth.frag f)) (b : block) (dq : Iris.Discrete.DFrac Iris.Std.Qp)
    (tg : tag) (Hf : f b = some (dq, Agree.toAgree tg)) :
    ∃ dq', a b = some (dq', Agree.toAgree tg) := by
  have Hboth := (Iris.Discrete.Auth.both_valid.mp Hvalid)
  have Hinc := discreteFunIncludedSpec1 f a b Hboth.1
  rcases Hinc with ⟨r, Hr⟩
  have Hv : ✓ f b • r := by
    rw [← Hr]
    exact Hboth.2 b
  obtain ⟨dq', HEq⟩ := dfracAgreeOption_op_eq_left Hv Hf
  exact ⟨dq', Hr.trans HEq⟩

private theorem auth_pointsto_lookup (p f : __pointstoRA)
    (Hvalid : ✓ ((Iris.Discrete.Auth.authFull p : _pointstoRA) •
      Iris.Discrete.Auth.frag f)) (b : block) (ofs : _root_.Int)
    (dq : Iris.Discrete.DFrac Iris.Std.Qp) (mv : memval)
    (Hf : f b ofs = some (dq, Agree.toAgree mv)) :
    ∃ dq', p b ofs = some (dq', Agree.toAgree mv) := by
  have Hboth := (Iris.Discrete.Auth.both_valid.mp Hvalid)
  have Hinc0 := discreteFunIncludedSpec1 f p b Hboth.1
  have Hinc := discreteFunIncludedSpec1 (f b) (p b) ofs Hinc0
  rcases Hinc with ⟨r, Hr⟩
  have Hv : ✓ f b ofs • r := by
    rw [← Hr]
    exact Hboth.2 b ofs
  obtain ⟨dq', HEq⟩ := dfracAgreeOption_op_eq_left Hv Hf
  exact ⟨dq', Hr.trans HEq⟩

private theorem shot_left_of_nonunit {A : Type _}
    (x y : Option (oneshotR A)) (z : A) (Hx : x ≠ Iris.Discrete.CMRA.unit)
    (Hvalid : ✓ x • y) (Hxy : x • y = some (Shot z)) :
    x = some (Shot z) := by
  cases x with
  | none => exact (Hx rfl).elim
  | some x =>
      cases x with
      | invalid =>
          cases y with
          | none => cases Hxy
          | some y => cases y <;> cases Hxy
      | inl ex =>
          cases ex with
          | invalid =>
              cases y with
              | none => cases Hxy
              | some y =>
                  cases y with
                  | invalid => cases Hxy
                  | inl ey => cases ey <;> cases Hxy
                  | inr _ => cases Hxy
          | excl u =>
              cases u
              exact (Some_Pending_Shot_invalid y z Hxy).elim
      | inr ag =>
          have hv : ✓ ag := Iris.Discrete.CMRA.valid_op_left (x := some (Csum.inr ag : oneshotR A)) (y := y) Hvalid
          obtain ⟨v, hv⟩ := Iris.Agree.toAgree_uninj hv
          subst ag
          exact (shotOption_op_eq_left Hvalid
            (rfl : (some (Csum.inr (Agree.toAgree v)) :
              Option (oneshotR A)) = some (Shot v))).symm.trans Hxy

private theorem some_shot_inj {A : Type _} (x y : A)
    (H : some (Shot x) = some (Shot y)) : x = y :=
  Iris.Discrete.Agree.toAgree_inj (Csum.inr.inj (Option.some.inj H))

private theorem mem_update_of_frame {x y : memUR}
    (H : ∀ z : memUR, ✓ (x • z) → ✓ (y • z)) : x ~~>₀ y := by
  intro mz Hv
  cases mz with
  | none =>
      have Hv' : ✓ (x • (Iris.Discrete.CMRA.unit : memUR)) := by
        simpa only [Iris.Discrete.CMRA.unit_right_id] using! Hv
      simpa only [Iris.Discrete.CMRA.unit_right_id] using! H (Iris.Discrete.CMRA.unit : memUR) Hv'
  | some z => exact H z Hv

@[rocq_alias alloc_update]
theorem alloc_update (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA) (blk : block)
    (z : _root_.Int) (mvl : List memval) (tg : tag) (qp qa : Iris.Std.Qp)
    (sz : _root_.Int) (Qprange : qp ≤ (1 : Iris.Std.Qp))
    (Qarange : qa ≤ (1 : Iris.Std.Qp))
    (UP : ∀ ofs : _root_.Int,
      z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length →
        p blk ofs = Iris.Discrete.CMRA.unit)
    (UA : a blk = Iris.Discrete.CMRA.unit)
    (BS : s (some blk) = some Pending)
    (BC : c (some blk) = some Pending) :
    Iris.Discrete.Update (α := memUR)
      ((((Iris.Discrete.Auth.authFull p,
          Iris.Discrete.Auth.authFull a), s), c) : memUR)
      (((((Iris.Discrete.Auth.authFull
                (p • __points_to blk z mvl qp),
              Iris.Discrete.Auth.authFull
                (a • __allocated_with blk tg qa)),
            update s (some blk) (some (Shot sz))), c) : memUR) •
        ((((Iris.Discrete.Auth.frag (__points_to blk z mvl qp),
              Iris.Discrete.Auth.frag (__allocated_with blk tg qa)),
            __has_size (some blk) sz),
          (Iris.Discrete.CMRA.unit : _blockaddressRA)) : memUR)) := by
  apply mem_update_of_frame
  rintro ⟨⟨⟨wp, wa⟩, ws⟩, wc⟩ H
  change memValid
    (((
        (Iris.Discrete.Auth.authFull p : _pointstoRA) • wp,
        (Iris.Discrete.Auth.authFull a : _allocatedRA) • wa),
      s • ws), c • wc) at H
  rcases H with ⟨Hraw, HAL, HPT⟩
  let TP : _pointstoRA :=
    ((Iris.Discrete.Auth.authFull
        (p • __points_to blk z mvl qp) : _pointstoRA) •
      Iris.Discrete.Auth.frag (__points_to blk z mvl qp)) • wp
  let TA : _allocatedRA :=
    ((Iris.Discrete.Auth.authFull
        (a • __allocated_with blk tg qa) : _allocatedRA) •
      Iris.Discrete.Auth.frag (__allocated_with blk tg qa)) • wa
  let TS : _blocksizeRA :=
    (update s (some blk) (some (Shot sz)) •
      __has_size (some blk) sz) • ws
  let TC : _blockaddressRA :=
    (c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) • wc
  change memValid (((TP, TA), TS), TC)
  refine ⟨?_, ?_, ?_⟩
  · change (((✓ (Iris.Discrete.Auth.authFull p : _pointstoRA) • wp ∧
        ✓ (Iris.Discrete.Auth.authFull a : _allocatedRA) • wa) ∧
        ✓ s • ws) ∧ ✓ c • wc) at Hraw
    rcases Hraw with ⟨⟨⟨HP, HA⟩, HS⟩, HC⟩
    have HTP : ✓ TP := by
      dsimp [TP]
      exact (Iris.Discrete.Auth.auth_update_alloc
        (points_alloc_local_update p blk z mvl qp Qprange UP))
        (some wp) HP
    have HTA : ✓ TA := by
      dsimp [TA]
      exact (Iris.Discrete.Auth.auth_update_alloc
        (allocated_alloc_local_update a blk tg qa Qarange UA))
        (some wa) HA
    have HTS : ✓ TS := by
      dsimp [TS]
      rw [update_shot_op_has_size]
      exact (pending_update_shot s blk sz BS) (some ws) HS
    have HTC : ✓ TC := by
      dsimp [TC]
      simpa only [Iris.Discrete.CMRA.unit_right_id] using HC
    exact ⟨⟨⟨HTP, HTA⟩, HTS⟩, HTC⟩
  · intro b0 b1 tg0 tg1 sz0 sz1 a0 a1 Hsz0 Hsz1 Hneq
    rintro ⟨dq0, HA0⟩ HS0 HC0 ⟨dq1, HA1⟩ HS1 HC1
    have TC_eq : TC = c • wc := by
      dsimp [TC]
      rw [Iris.Discrete.CMRA.unit_right_id]
    by_cases Hb0 : b0 = blk
    · subst b0
      rw [TC_eq] at HC0
      dsimp [addressPart] at HC0
      change (c (some blk) • wc (some blk)) = some (Shot a0) at HC0
      rw [BC] at HC0
      exact (Some_Pending_Shot_invalid (wc (some blk)) a0 HC0).elim
    · by_cases Hb1 : b1 = blk
      · subst b1
        rw [TC_eq] at HC1
        dsimp [addressPart] at HC1
        change (c (some blk) • wc (some blk)) = some (Shot a1) at HC1
        rw [BC] at HC1
        exact (Some_Pending_Shot_invalid (wc (some blk)) a1 HC1).elim
      · apply HAL b0 b1 tg0 tg1 sz0 sz1 a0 a1 Hsz0 Hsz1 Hneq
        · exact ⟨dq0, by
            change ((none • __allocated_with blk tg qa b0) • Iris.Discrete.View.frag wa b0) =
              some (dq0, Agree.toAgree tg0) at HA0
            change (none • Iris.Discrete.View.frag wa b0) = some (dq0, Agree.toAgree tg0)
            simpa [Iris.Option.op_none_left_id, __allocated_with, Hb0] using HA0⟩
        · simpa [TS, sizePart, update, __has_size, Hb0, Ne.symm Hb0,
            Iris.Option.op_none_right_id] using! HS0
        · simpa [TC_eq, addressPart] using HC0
        · exact ⟨dq1, by
            change ((none • __allocated_with blk tg qa b1) • Iris.Discrete.View.frag wa b1) =
              some (dq1, Agree.toAgree tg1) at HA1
            change (none • Iris.Discrete.View.frag wa b1) = some (dq1, Agree.toAgree tg1)
            simpa [Iris.Option.op_none_left_id, __allocated_with, Hb1] using HA1⟩
        · simpa [TS, sizePart, update, __has_size, Hb1, Ne.symm Hb1,
            Iris.Option.op_none_right_id] using! HS1
        · simpa [TC_eq, addressPart] using HC1
  · intro b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 Hz0 Hz1 Hneq
    rintro ⟨dq0, HP0⟩ HS0 HC0 ⟨dq1, HP1⟩ HS1 HC1
    have TC_eq : TC = c • wc := by
      dsimp [TC]
      rw [Iris.Discrete.CMRA.unit_right_id]
    by_cases Hb0 : b0 = blk
    · subst b0
      rw [TC_eq] at HC0
      dsimp [addressPart] at HC0
      change (c (some blk) • wc (some blk)) = some (Shot a0) at HC0
      rw [BC] at HC0
      exact (Some_Pending_Shot_invalid (wc (some blk)) a0 HC0).elim
    · by_cases Hb1 : b1 = blk
      · subst b1
        rw [TC_eq] at HC1
        dsimp [addressPart] at HC1
        change (c (some blk) • wc (some blk)) = some (Shot a1) at HC1
        rw [BC] at HC1
        exact (Some_Pending_Shot_invalid (wc (some blk)) a1 HC1).elim
      · apply HPT b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1
          Hz0 Hz1 Hneq
        · exact ⟨dq0, by
            change ((none • __points_to blk z mvl qp b0 z0) • Iris.Discrete.View.frag wp b0 z0) =
              some (dq0, Agree.toAgree mv0) at HP0
            change (none • Iris.Discrete.View.frag wp b0 z0) = some (dq0, Agree.toAgree mv0)
            simpa [Iris.Option.op_none_left_id, __points_to, Hb0] using HP0⟩
        · simpa [TS, sizePart, update, __has_size, Hb0, Ne.symm Hb0,
            Iris.Option.op_none_right_id] using! HS0
        · simpa [TC_eq, addressPart] using HC0
        · exact ⟨dq1, by
            change ((none • __points_to blk z mvl qp b1 z1) • Iris.Discrete.View.frag wp b1 z1) =
              some (dq1, Agree.toAgree mv1) at HP1
            change (none • Iris.Discrete.View.frag wp b1 z1) = some (dq1, Agree.toAgree mv1)
            simpa [Iris.Option.op_none_left_id, __points_to, Hb1] using HP1⟩
        · simpa [TS, sizePart, update, __has_size, Hb1, Ne.symm Hb1,
            Iris.Option.op_none_right_id] using! HS1
        · simpa [TC_eq, addressPart] using HC1

@[rocq_alias free_update]
theorem free_update (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA) (blk : block)
    (z : _root_.Int) (mvl : List memval) (tg : tag) (qp qa : Iris.Std.Qp)
    (UP : ∀ ofs : _root_.Int,
      z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length →
        p blk ofs = __points_to blk z mvl qp blk ofs)
    (UA : a blk = some (DFracAgree.Frac.mk qa tg)) :
    Iris.Discrete.Update (α := memUR)
      (((((Iris.Discrete.Auth.authFull p : _pointstoRA) •
              Iris.Discrete.Auth.frag (__points_to blk z mvl qp),
            (Iris.Discrete.Auth.authFull a : _allocatedRA) •
              Iris.Discrete.Auth.frag (__allocated_with blk tg qa)),
          s), c) : memUR)
      ((((Iris.Discrete.Auth.authFull
              (update p blk (fun ofs =>
                if z ≤ ofs ∧
                    ofs < z + _root_.Int.ofNat mvl.length then Iris.Discrete.CMRA.unit
                else p blk ofs)),
            Iris.Discrete.Auth.authFull (update a blk Iris.Discrete.CMRA.unit)),
          s), c) : memUR) := by
  apply mem_update_of_frame
  rintro ⟨⟨⟨wp, wa⟩, ws⟩, wc⟩ H
  let NP : __pointstoRA := __points_to blk z mvl qp
  let NA : __allocatedRA := __allocated_with blk tg qa
  let P' : __pointstoRA := update p blk (fun ofs =>
    if z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length then Iris.Discrete.CMRA.unit
    else p blk ofs)
  let A' : __allocatedRA := update a blk Iris.Discrete.CMRA.unit
  let SP : _pointstoRA :=
    ((Iris.Discrete.Auth.authFull p : _pointstoRA) •
      Iris.Discrete.Auth.frag NP) • wp
  let SA : _allocatedRA :=
    ((Iris.Discrete.Auth.authFull a : _allocatedRA) •
      Iris.Discrete.Auth.frag NA) • wa
  let SS : _blocksizeRA := s • ws
  let SC : _blockaddressRA := c • wc
  change memValid (((SP, SA), SS), SC) at H
  rcases H with ⟨Hraw, HAL, HPT⟩
  let TP : _pointstoRA :=
    (Iris.Discrete.Auth.authFull P' : _pointstoRA) • wp
  let TA : _allocatedRA :=
    (Iris.Discrete.Auth.authFull A' : _allocatedRA) • wa
  let TS : _blocksizeRA := s • ws
  let TC : _blockaddressRA := c • wc
  change memValid (((TP, TA), TS), TC)
  change (((✓ SP ∧ ✓ SA) ∧ ✓ SS) ∧ ✓ SC) at Hraw
  rcases Hraw with ⟨⟨⟨HP, HA⟩, HS⟩, HC⟩
  obtain ⟨fp, Hwp⟩ := auth_des_white2 p NP wp HP
  obtain ⟨fa, Hwa⟩ := auth_des_white2 a NA wa HA
  subst wp
  subst wa
  refine ⟨?_, ?_, ?_⟩
  · have HTP : ✓ TP := by
      dsimp [TP, P']
      exact (Iris.Discrete.Auth.auth_update_dealloc
        (points_free_local_update p blk z mvl qp UP))
        (some (Iris.Discrete.Auth.frag fp)) HP
    have HTA : ✓ TA := by
      dsimp [TA, A']
      exact (Iris.Discrete.Auth.auth_update_dealloc
        (allocated_free_local_update a blk tg qa UA))
        (some (Iris.Discrete.Auth.frag fa)) HA
    exact ⟨⟨⟨HTP, HTA⟩, HS⟩, HC⟩
  · have HFA : ✓ NA • fa := by
      simpa [SA, Iris.Discrete.Auth.authFull, Iris.Discrete.Auth.auth, Iris.Discrete.Auth.frag, View.Auth,
        View.Frag, Iris.Discrete.CMRA.op, View.op, Iris.Discrete.CMRA.unit_left_id] using!
        (viewFrag_valid SA HA)
    intro b0 b1 tg0 tg1 sz0 sz1 a0 a1 Hsz0 Hsz1 Hneq
    rintro ⟨dq0, HA0⟩ HS0 HC0 ⟨dq1, HA1⟩ HS1 HC1
    have Hfa0 : fa b0 = some (dq0, Agree.toAgree tg0) := by
      simpa [TA, allocatedPart, Iris.Discrete.Auth.authFull, Iris.Discrete.Auth.auth, View.Auth,
        Iris.Discrete.CMRA.op, View.op, Iris.Discrete.CMRA.unit_left_id] using! HA0
    have Hfa1 : fa b1 = some (dq1, Agree.toAgree tg1) := by
      simpa [TA, allocatedPart, Iris.Discrete.Auth.authFull, Iris.Discrete.Auth.auth, View.Auth,
        Iris.Discrete.CMRA.op, View.op, Iris.Discrete.CMRA.unit_left_id] using! HA1
    apply HAL b0 b1 tg0 tg1 sz0 sz1 a0 a1 Hsz0 Hsz1 Hneq
    · have Hv : ✓ fa b0 • NA b0 := by
        rw [Iris.Discrete.CMRA.comm]
        exact HFA b0
      obtain ⟨dq0', HEq⟩ := dfracAgreeOption_op_eq_left Hv Hfa0
      exact ⟨dq0', by
        change NA b0 • fa b0 = some (dq0', Agree.toAgree tg0)
        rw [Iris.Discrete.CMRA.comm]
        exact HEq⟩
    · simpa [TS, SS, sizePart] using HS0
    · simpa [TC, SC, addressPart] using HC0
    · have Hv : ✓ fa b1 • NA b1 := by
        rw [Iris.Discrete.CMRA.comm]
        exact HFA b1
      obtain ⟨dq1', HEq⟩ := dfracAgreeOption_op_eq_left Hv Hfa1
      exact ⟨dq1', by
        change NA b1 • fa b1 = some (dq1', Agree.toAgree tg1)
        rw [Iris.Discrete.CMRA.comm]
        exact HEq⟩
    · simpa [TS, SS, sizePart] using HS1
    · simpa [TC, SC, addressPart] using HC1
  · have HFP : ✓ NP • fp := by
      simpa [SP, Iris.Discrete.Auth.authFull, Iris.Discrete.Auth.auth, Iris.Discrete.Auth.frag, View.Auth,
        View.Frag, Iris.Discrete.CMRA.op, View.op, Iris.Discrete.CMRA.unit_left_id] using!
        (viewFrag_valid SP HP)
    intro b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 Hz0 Hz1 Hneq
    rintro ⟨dq0, HP0⟩ HS0 HC0 ⟨dq1, HP1⟩ HS1 HC1
    have Hfp0 : fp b0 z0 = some (dq0, Agree.toAgree mv0) := by
      simpa [TP, pointstoPart, Iris.Discrete.Auth.authFull, Iris.Discrete.Auth.auth, View.Auth,
        Iris.Discrete.CMRA.op, View.op, Iris.Discrete.CMRA.unit_left_id] using! HP0
    have Hfp1 : fp b1 z1 = some (dq1, Agree.toAgree mv1) := by
      simpa [TP, pointstoPart, Iris.Discrete.Auth.authFull, Iris.Discrete.Auth.auth, View.Auth,
        Iris.Discrete.CMRA.op, View.op, Iris.Discrete.CMRA.unit_left_id] using! HP1
    apply HPT b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 Hz0 Hz1 Hneq
    · have Hv : ✓ fp b0 z0 • NP b0 z0 := by
        rw [Iris.Discrete.CMRA.comm]
        exact HFP b0 z0
      obtain ⟨dq0', HEq⟩ := dfracAgreeOption_op_eq_left Hv Hfp0
      exact ⟨dq0', by
        change NP b0 z0 • fp b0 z0 = some (dq0', Agree.toAgree mv0)
        rw [Iris.Discrete.CMRA.comm]
        exact HEq⟩
    · simpa [TS, SS, sizePart] using HS0
    · simpa [TC, SC, addressPart] using HC0
    · have Hv : ✓ fp b1 z1 • NP b1 z1 := by
        rw [Iris.Discrete.CMRA.comm]
        exact HFP b1 z1
      obtain ⟨dq1', HEq⟩ := dfracAgreeOption_op_eq_left Hv Hfp1
      exact ⟨dq1', by
        change NP b1 z1 • fp b1 z1 = some (dq1', Agree.toAgree mv1)
        rw [Iris.Discrete.CMRA.comm]
        exact HEq⟩
    · simpa [TS, SS, sizePart] using HS1
    · simpa [TC, SC, addressPart] using HC1

@[rocq_alias store_update]
theorem store_update (p : __pointstoRA) (a : _allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA) (blk : block)
    (z : _root_.Int) (mvl mvl' : List memval) (qp : Iris.Std.Qp)
    (EQ : mvl.length = mvl'.length)
    (UP : ∀ ofs : _root_.Int,
      z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl.length →
        p blk ofs = __points_to blk z mvl qp blk ofs) :
    Iris.Discrete.Update (α := memUR)
      (((((Iris.Discrete.Auth.authFull p : _pointstoRA) •
            Iris.Discrete.Auth.frag (__points_to blk z mvl qp), a),
          s), c) : memUR)
      (((((Iris.Discrete.Auth.authFull
                (update p blk (fun ofs =>
                  if z ≤ ofs ∧
                      ofs < z + _root_.Int.ofNat mvl'.length then
                    match mvl'[_root_.Int.toNat (ofs - z)]? with
                    | some mv => some (DFracAgree.Frac.mk qp mv)
                    | none => Iris.Discrete.CMRA.unit
                  else p blk ofs)),
              a),
            s),
          c) : memUR) •
        ((((Iris.Discrete.Auth.frag (__points_to blk z mvl' qp),
              (Iris.Discrete.CMRA.unit : _allocatedRA)),
            (Iris.Discrete.CMRA.unit : _blocksizeRA)),
          (Iris.Discrete.CMRA.unit : _blockaddressRA)) : memUR)) := by
  apply mem_update_of_frame
  rintro ⟨⟨⟨wp, wa⟩, ws⟩, wc⟩ H
  let NO : __pointstoRA := __points_to blk z mvl qp
  let NN : __pointstoRA := __points_to blk z mvl' qp
  let P' : __pointstoRA := update p blk (fun ofs =>
    if z ≤ ofs ∧ ofs < z + _root_.Int.ofNat mvl'.length then
      match mvl'[_root_.Int.toNat (ofs - z)]? with
      | some mv => some (DFracAgree.Frac.mk qp mv)
      | none => Iris.Discrete.CMRA.unit
    else p blk ofs)
  let SP : _pointstoRA :=
    ((Iris.Discrete.Auth.authFull p : _pointstoRA) •
      Iris.Discrete.Auth.frag NO) • wp
  let SA : _allocatedRA := a • wa
  let SS : _blocksizeRA := s • ws
  let SC : _blockaddressRA := c • wc
  change memValid (((SP, SA), SS), SC) at H
  rcases H with ⟨Hraw, HAL, HPT⟩
  let TP : _pointstoRA :=
    ((Iris.Discrete.Auth.authFull P' : _pointstoRA) •
      Iris.Discrete.Auth.frag NN) • wp
  let TA : _allocatedRA :=
    (a • (Iris.Discrete.CMRA.unit : _allocatedRA)) • wa
  let TS : _blocksizeRA :=
    (s • (Iris.Discrete.CMRA.unit : _blocksizeRA)) • ws
  let TC : _blockaddressRA :=
    (c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) • wc
  change memValid (((TP, TA), TS), TC)
  change (((✓ SP ∧ ✓ SA) ∧ ✓ SS) ∧ ✓ SC) at Hraw
  rcases Hraw with ⟨⟨⟨HP, HA⟩, HS⟩, HC⟩
  obtain ⟨fp, Hwp⟩ := auth_des_white2 p NO wp HP
  subst wp
  refine ⟨?_, ?_, ?_⟩
  · have HTP : ✓ TP := by
      dsimp [TP, P']
      exact (Iris.Discrete.Auth.auth_update
        (points_store_local_update p blk z mvl mvl' qp EQ UP))
        (some (Iris.Discrete.Auth.frag fp)) HP
    have HTA : ✓ TA := by
      dsimp [TA]
      simpa only [Iris.Discrete.CMRA.unit_right_id] using HA
    have HTS : ✓ TS := by
      dsimp [TS]
      simpa only [Iris.Discrete.CMRA.unit_right_id] using HS
    have HTC : ✓ TC := by
      dsimp [TC]
      simpa only [Iris.Discrete.CMRA.unit_right_id] using HC
    exact ⟨⟨⟨HTP, HTA⟩, HTS⟩, HTC⟩
  · have TA_eq : TA = SA := by
      dsimp [TA, SA]
      rw [Iris.Discrete.CMRA.unit_right_id]
    have TS_eq : TS = SS := by
      dsimp [TS, SS]
      rw [Iris.Discrete.CMRA.unit_right_id]
    have TC_eq : TC = SC := by
      dsimp [TC, SC]
      rw [Iris.Discrete.CMRA.unit_right_id]
    intro b0 b1 tg0 tg1 sz0 sz1 a0 a1 Hsz0 Hsz1 Hneq
      HA0 HS0 HC0 HA1 HS1 HC1
    apply HAL b0 b1 tg0 tg1 sz0 sz1 a0 a1 Hsz0 Hsz1 Hneq
    · simpa [TA_eq, allocatedPart] using HA0
    · simpa [TS_eq, sizePart] using HS0
    · simpa [TC_eq, addressPart] using HC0
    · simpa [TA_eq, allocatedPart] using HA1
    · simpa [TS_eq, sizePart] using HS1
    · simpa [TC_eq, addressPart] using HC1
  · have HFO : ✓ NO • fp := by
      simpa [SP, Iris.Discrete.Auth.authFull, Iris.Discrete.Auth.auth, Iris.Discrete.Auth.frag, View.Auth,
        View.Frag, Iris.Discrete.CMRA.op, View.op, Iris.Discrete.CMRA.unit_left_id] using!
        (viewFrag_valid SP HP)
    have TS_eq : TS = SS := by
      dsimp [TS, SS]
      rw [Iris.Discrete.CMRA.unit_right_id]
    have TC_eq : TC = SC := by
      dsimp [TC, SC]
      rw [Iris.Discrete.CMRA.unit_right_id]
    intro b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 Hz0 Hz1 Hneq
    rintro ⟨dq0, HP0⟩ HS0 HC0 ⟨dq1, HP1⟩ HS1 HC1
    have Hnew0 : NN b0 z0 • fp b0 z0 =
        some (dq0, Agree.toAgree mv0) := by
      simpa [TP, pointstoPart, Iris.Discrete.Auth.authFull, Iris.Discrete.Auth.auth, Iris.Discrete.Auth.frag,
        View.Auth, View.Frag, Iris.Discrete.CMRA.op, View.op, Iris.Discrete.CMRA.unit_left_id] using! HP0
    have Hnew1 : NN b1 z1 • fp b1 z1 =
        some (dq1, Agree.toAgree mv1) := by
      simpa [TP, pointstoPart, Iris.Discrete.Auth.authFull, Iris.Discrete.Auth.auth, Iris.Discrete.Auth.frag,
        View.Auth, View.Frag, Iris.Discrete.CMRA.op, View.op, Iris.Discrete.CMRA.unit_left_id] using! HP1
    obtain ⟨dq0', mv0', Hold0⟩ :=
      dfracAgree_result_some_of_same_support
        (NO b0 z0) (NN b0 z0) (fp b0 z0) dq0 mv0
        (points_to_none_iff_of_length_eq blk z mvl mvl' qp EQ b0 z0)
        (HFO b0 z0) Hnew0
    obtain ⟨dq1', mv1', Hold1⟩ :=
      dfracAgree_result_some_of_same_support
        (NO b1 z1) (NN b1 z1) (fp b1 z1) dq1 mv1
        (points_to_none_iff_of_length_eq blk z mvl mvl' qp EQ b1 z1)
        (HFO b1 z1) Hnew1
    apply HPT b0 b1 mv0' mv1' z0 z1 sz0 sz1 a0 a1 Hz0 Hz1 Hneq
    · exact ⟨dq0', by
        change NO b0 z0 • fp b0 z0 =
          some (dq0', Agree.toAgree mv0')
        exact Hold0⟩
    · simpa [TS_eq, sizePart] using HS0
    · simpa [TC_eq, addressPart] using HC0
    · exact ⟨dq1', by
        change NO b1 z1 • fp b1 z1 =
          some (dq1', Agree.toAgree mv1')
        exact Hold1⟩
    · simpa [TS_eq, sizePart] using HS1
    · simpa [TC_eq, addressPart] using HC1

@[rocq_alias capture_update]
theorem capture_update (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA) (blk : block)
    (tg : tag) (qa : Iris.Std.Qp) (addr : ptrofs) (sz : _root_.Int)
    (BS : s (some blk) = some (Shot sz))
    (BC : c (some blk) = some Pending)
    (Gp : ∀ (b' : block) (q0 q1 : Iris.Discrete.DFrac Iris.Std.Qp)
      (mv0 mv1 : Iris.Discrete.Agree memvalO) (z z' sz' : _root_.Int)
      (addr' : ptrofs), blk ≠ b' →
      (0 ≤ z ∧ z < sz) →
      (0 ≤ z' ∧ z' < sz') →
      p blk z = some (q0, mv0) →
      p b' z' = some (q1, mv1) →
      s (some b') = some (Shot sz') →
      c (some b') = some (Shot addr') →
      sz' ≤ Ptrofs.unsigned addr - Ptrofs.unsigned addr' ∨
        sz ≤ Ptrofs.unsigned addr' - Ptrofs.unsigned addr)
    (Ga : ∀ (b' : block) (q' : Iris.Discrete.DFrac Iris.Std.Qp) (tg' : Iris.Discrete.Agree tagO)
      (sz' : _root_.Int) (addr' : ptrofs),
      0 < sz → 0 < sz' → b' ≠ blk →
      a b' = some (q', tg') →
      s (some b') = some (Shot sz') →
      c (some b') = some (Shot addr') →
      sz ≤ Ptrofs.unsigned addr' - Ptrofs.unsigned addr ∨
        sz' ≤ Ptrofs.unsigned addr - Ptrofs.unsigned addr')
    (Gs : ∀ k, s k ≠ Iris.Discrete.CMRA.unit)
    (Gc : ∀ k, c k ≠ Iris.Discrete.CMRA.unit) :
    Iris.Discrete.Update (α := memUR)
      ((((Iris.Discrete.Auth.authFull p,
          (Iris.Discrete.Auth.authFull a : _allocatedRA) •
            Iris.Discrete.Auth.frag (__allocated_with blk tg qa)),
        s), c) : memUR)
      (Iris.Discrete.CMRA.op (α := memUR)
        ((((Iris.Discrete.Auth.authFull p,
              Iris.Discrete.Auth.authFull a),
            s), update c (some blk) (some (Shot addr))) : memUR)
        (Iris.Discrete.CMRA.op (α := memUR)
          ((((Iris.Discrete.CMRA.unit : _pointstoRA),
              Iris.Discrete.Auth.frag (__allocated_with blk tg qa)),
            (Iris.Discrete.CMRA.unit : _blocksizeRA)),
          (Iris.Discrete.CMRA.unit : _blockaddressRA))
          ((((Iris.Discrete.CMRA.unit : _pointstoRA), (Iris.Discrete.CMRA.unit : _allocatedRA)),
            (Iris.Discrete.CMRA.unit : _blocksizeRA)),
          __has_base (some blk) addr))) := by
  apply mem_update_of_frame
  rintro ⟨⟨⟨wp, wa⟩, ws⟩, wc⟩ H
  let NA : __allocatedRA := __allocated_with blk tg qa
  let SP : _pointstoRA :=
    (Iris.Discrete.Auth.authFull p : _pointstoRA) • wp
  let SA : _allocatedRA :=
    ((Iris.Discrete.Auth.authFull a : _allocatedRA) •
      Iris.Discrete.Auth.frag NA) • wa
  let SS : _blocksizeRA := s • ws
  let SC : _blockaddressRA := c • wc
  change memValid (((SP, SA), SS), SC) at H
  rcases H with ⟨Hraw, HAL, HPT⟩
  let TP : _pointstoRA :=
    ((Iris.Discrete.Auth.authFull p : _pointstoRA) •
      ((Iris.Discrete.CMRA.unit : _pointstoRA) • (Iris.Discrete.CMRA.unit : _pointstoRA))) • wp
  let TA : _allocatedRA :=
    ((Iris.Discrete.Auth.authFull a : _allocatedRA) •
      (Iris.Discrete.Auth.frag NA •
        (Iris.Discrete.CMRA.unit : _allocatedRA))) • wa
  let TS : _blocksizeRA :=
    (s • ((Iris.Discrete.CMRA.unit : _blocksizeRA) •
      (Iris.Discrete.CMRA.unit : _blocksizeRA))) • ws
  let TC : _blockaddressRA :=
    (update c (some blk) (some (Shot addr)) •
      ((Iris.Discrete.CMRA.unit : _blockaddressRA) • __has_base (some blk) addr)) • wc
  change memValid (((TP, TA), TS), TC)
  change (((✓ SP ∧ ✓ SA) ∧ ✓ SS) ∧ ✓ SC) at Hraw
  rcases Hraw with ⟨⟨⟨HP, HA⟩, HS⟩, HC⟩
  obtain ⟨fp, Hwp⟩ := auth_des_white p wp HP
  obtain ⟨fa, Hwa⟩ := auth_des_white2 a NA wa HA
  subst wp
  subst wa
  refine ⟨?_, ?_, ?_⟩
  · have HTP : ✓ TP := by
      dsimp [TP, SP] at HP ⊢
      simpa only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id] using HP
    have HTA : ✓ TA := by
      dsimp [TA, SA] at HA ⊢
      simpa only [Iris.Discrete.CMRA.unit_right_id] using HA
    have HTS : ✓ TS := by
      dsimp [TS, SS] at HS ⊢
      simpa only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id] using HS
    have HTC : ✓ TC := by
      dsimp [TC]
      rw [Iris.Discrete.CMRA.unit_left_id, update_shot_op_has_base]
      exact (pending_update_address_shot c blk addr BC) (some wc) HC
    exact ⟨⟨⟨HTP, HTA⟩, HTS⟩, HTC⟩
  · have HAauth : ✓ ((Iris.Discrete.Auth.authFull a : _allocatedRA) •
        Iris.Discrete.Auth.frag (NA • fa)) := by
      dsimp [SA] at HA
      rw [← Iris.Discrete.CMRA.assoc, ← Iris.Discrete.Auth.frag_op] at HA
      exact HA
    have TA_eq : TA = SA := by
      dsimp [TA, SA]
      rw [Iris.Discrete.CMRA.unit_right_id]
    have SA_frag : Iris.Discrete.View.frag SA = NA • fa := by
      dsimp [SA]
      change (((Iris.Discrete.CMRA.unit : __allocatedRA) • NA) • fa) = NA • fa
      rw [Iris.Discrete.CMRA.unit_left_id]
    have TS_eq : TS = SS := by
      dsimp [TS, SS]
      simp only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
    have TC_eq : TC = update c (some blk) (some (Shot addr)) • wc := by
      dsimp [TC]
      rw [Iris.Discrete.CMRA.unit_left_id, update_shot_op_has_base]
    have HUC : ✓ update c (some blk) (some (Shot addr)) • wc :=
      (pending_update_address_shot c blk addr BC) (some wc) HC
    intro b0 b1 tg0 tg1 sz0 sz1 a0 a1 Hsz0 Hsz1 Hneq
    rintro ⟨dq0, HA0⟩ HS0 HC0 ⟨dq1, HA1⟩ HS1 HC1
    have HA0' : (NA • fa) b0 = some (dq0, Agree.toAgree tg0) := by
      change Iris.Discrete.View.frag TA b0 = some (dq0, Agree.toAgree tg0) at HA0
      rw [TA_eq, SA_frag] at HA0
      exact HA0
    have HA1' : (NA • fa) b1 = some (dq1, Agree.toAgree tg1) := by
      change Iris.Discrete.View.frag TA b1 = some (dq1, Agree.toAgree tg1) at HA1
      rw [TA_eq, SA_frag] at HA1
      exact HA1
    have HS0' : s (some b0) • ws (some b0) = some (Shot sz0) := by
      simpa [TS_eq, SS, sizePart] using HS0
    have HS1' : s (some b1) • ws (some b1) = some (Shot sz1) := by
      simpa [TS_eq, SS, sizePart] using HS1
    have HC0' : update c (some blk) (some (Shot addr)) (some b0) •
        wc (some b0) = some (Shot a0) := by
      simpa [TC_eq, addressPart] using HC0
    have HC1' : update c (some blk) (some (Shot addr)) (some b1) •
        wc (some b1) = some (Shot a1) := by
      simpa [TC_eq, addressPart] using HC1
    by_cases Hb0 : b0 = blk
    · subst b0
      have HSleft : s (some blk) = some (Shot sz0) :=
        shot_left_of_nonunit (s (some blk)) (ws (some blk)) sz0
          (Gs (some blk)) (HS (some blk)) HS0'
      have HszEq : sz0 = sz := some_shot_inj sz0 sz (HSleft.symm.trans BS)
      subst sz0
      have HupdNe : update c (some blk) (some (Shot addr)) (some blk) ≠
          (Iris.Discrete.CMRA.unit : Option (oneshotR ptrofsO)) := by
        rw [update_same_blk]
        simp
      have HCleft : update c (some blk) (some (Shot addr)) (some blk) =
          some (Shot a0) :=
        shot_left_of_nonunit _ _ a0 HupdNe (HUC (some blk)) HC0'
      have HaddrEq : a0 = addr := some_shot_inj a0 addr
        (HCleft.symm.trans (update_same_blk c (some blk) (some (Shot addr))))
      subst a0
      have Hb1 : b1 ≠ blk := fun H => Hneq H.symm
      obtain ⟨dq1', HAauth1⟩ :=
        auth_allocated_lookup a (NA • fa) HAauth b1 dq1 tg1 HA1'
      have HSleft1 : s (some b1) = some (Shot sz1) :=
        shot_left_of_nonunit _ _ sz1 (Gs (some b1))
          (HS (some b1)) HS1'
      have HCcomb1 : c (some b1) • wc (some b1) = some (Shot a1) := by
        simpa [update, Hb1, Ne.symm Hb1] using HC1'
      have HCleft1 : c (some b1) = some (Shot a1) :=
        shot_left_of_nonunit _ _ a1 (Gc (some b1))
          (HC (some b1)) HCcomb1
      exact (Ga b1 dq1' (Agree.toAgree tg1) sz1 a1 Hsz0 Hsz1 Hb1
        HAauth1 HSleft1 HCleft1).symm
    · by_cases Hb1 : b1 = blk
      · subst b1
        have HSleft : s (some blk) = some (Shot sz1) :=
          shot_left_of_nonunit (s (some blk)) (ws (some blk)) sz1
            (Gs (some blk)) (HS (some blk)) HS1'
        have HszEq : sz1 = sz := some_shot_inj sz1 sz (HSleft.symm.trans BS)
        subst sz1
        have HupdNe : update c (some blk) (some (Shot addr)) (some blk) ≠
            (Iris.Discrete.CMRA.unit : Option (oneshotR ptrofsO)) := by
          rw [update_same_blk]
          simp
        have HCleft : update c (some blk) (some (Shot addr)) (some blk) =
            some (Shot a1) :=
          shot_left_of_nonunit _ _ a1 HupdNe (HUC (some blk)) HC1'
        have HaddrEq : a1 = addr := some_shot_inj a1 addr
          (HCleft.symm.trans (update_same_blk c (some blk) (some (Shot addr))))
        subst a1
        obtain ⟨dq0', HAauth0⟩ :=
          auth_allocated_lookup a (NA • fa) HAauth b0 dq0 tg0 HA0'
        have HSleft0 : s (some b0) = some (Shot sz0) :=
          shot_left_of_nonunit _ _ sz0 (Gs (some b0))
            (HS (some b0)) HS0'
        have HCcomb0 : c (some b0) • wc (some b0) = some (Shot a0) := by
          simpa [update, Hb0, Ne.symm Hb0] using HC0'
        have HCleft0 : c (some b0) = some (Shot a0) :=
          shot_left_of_nonunit _ _ a0 (Gc (some b0))
            (HC (some b0)) HCcomb0
        exact Ga b0 dq0' (Agree.toAgree tg0) sz0 a0 Hsz1 Hsz0 Hb0
          HAauth0 HSleft0 HCleft0
      · apply HAL b0 b1 tg0 tg1 sz0 sz1 a0 a1 Hsz0 Hsz1 Hneq
        · exact ⟨dq0, by simpa [TA_eq, SA, allocatedPart] using HA0⟩
        · simpa [TS_eq, SS, sizePart] using HS0
        · simpa [update, Hb0, Ne.symm Hb0, TC_eq, SC, addressPart] using HC0
        · exact ⟨dq1, by simpa [TA_eq, SA, allocatedPart] using HA1⟩
        · simpa [TS_eq, SS, sizePart] using HS1
        · simpa [update, Hb1, Ne.symm Hb1, TC_eq, SC, addressPart] using HC1
  · have HPauth : ✓ (Iris.Discrete.CMRA.op (α := _pointstoRA)
        (Iris.Discrete.Auth.authFull p) (Iris.Discrete.Auth.frag fp)) := by
      dsimp [SP] at HP
      exact HP
    have TP_eq : TP = SP := by
      dsimp [TP, SP]
      simp only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
    have SP_frag : Iris.Discrete.View.frag SP = fp := by
      dsimp [SP]
      change (Iris.Discrete.CMRA.unit : __pointstoRA) • fp = fp
      rw [Iris.Discrete.CMRA.unit_left_id]
    have TS_eq : TS = SS := by
      dsimp [TS, SS]
      simp only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
    have TC_eq : TC = update c (some blk) (some (Shot addr)) • wc := by
      dsimp [TC]
      rw [Iris.Discrete.CMRA.unit_left_id, update_shot_op_has_base]
    have HUC : ✓ update c (some blk) (some (Shot addr)) • wc :=
      (pending_update_address_shot c blk addr BC) (some wc) HC
    intro b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 Hz0 Hz1 Hneq
    rintro ⟨dq0, HP0⟩ HS0 HC0 ⟨dq1, HP1⟩ HS1 HC1
    have HP0' : fp b0 z0 = some (dq0, Agree.toAgree mv0) := by
      change Iris.Discrete.View.frag TP b0 z0 = some (dq0, Agree.toAgree mv0) at HP0
      rw [TP_eq, SP_frag] at HP0
      exact HP0
    have HP1' : fp b1 z1 = some (dq1, Agree.toAgree mv1) := by
      change Iris.Discrete.View.frag TP b1 z1 = some (dq1, Agree.toAgree mv1) at HP1
      rw [TP_eq, SP_frag] at HP1
      exact HP1
    have HS0' : s (some b0) • ws (some b0) = some (Shot sz0) := by
      simpa [TS_eq, SS, sizePart] using HS0
    have HS1' : s (some b1) • ws (some b1) = some (Shot sz1) := by
      simpa [TS_eq, SS, sizePart] using HS1
    have HC0' : update c (some blk) (some (Shot addr)) (some b0) •
        wc (some b0) = some (Shot a0) := by
      simpa [TC_eq, addressPart] using HC0
    have HC1' : update c (some blk) (some (Shot addr)) (some b1) •
        wc (some b1) = some (Shot a1) := by
      simpa [TC_eq, addressPart] using HC1
    by_cases Hb0 : b0 = blk
    · subst b0
      have HSleft : s (some blk) = some (Shot sz0) :=
        shot_left_of_nonunit (s (some blk)) (ws (some blk)) sz0
          (Gs (some blk)) (HS (some blk)) HS0'
      have HszEq : sz0 = sz := some_shot_inj sz0 sz (HSleft.symm.trans BS)
      subst sz0
      have HupdNe : update c (some blk) (some (Shot addr)) (some blk) ≠
          (Iris.Discrete.CMRA.unit : Option (oneshotR ptrofsO)) := by
        rw [update_same_blk]
        simp
      have HCleft : update c (some blk) (some (Shot addr)) (some blk) =
          some (Shot a0) :=
        shot_left_of_nonunit _ _ a0 HupdNe (HUC (some blk)) HC0'
      have HaddrEq : a0 = addr := some_shot_inj a0 addr
        (HCleft.symm.trans (update_same_blk c (some blk) (some (Shot addr))))
      subst a0
      have Hb1 : blk ≠ b1 := fun H => Hneq H
      obtain ⟨dq0', HPauth0⟩ :=
        auth_pointsto_lookup p fp HPauth blk z0 dq0 mv0 HP0'
      obtain ⟨dq1', HPauth1⟩ :=
        auth_pointsto_lookup p fp HPauth b1 z1 dq1 mv1 HP1'
      have HSleft1 : s (some b1) = some (Shot sz1) :=
        shot_left_of_nonunit _ _ sz1 (Gs (some b1))
          (HS (some b1)) HS1'
      have HCcomb1 : c (some b1) • wc (some b1) = some (Shot a1) := by
        simpa [update, Hb1, Ne.symm Hb1] using HC1'
      have HCleft1 : c (some b1) = some (Shot a1) :=
        shot_left_of_nonunit _ _ a1 (Gc (some b1))
          (HC (some b1)) HCcomb1
      exact Gp b1 dq0' dq1' (Agree.toAgree mv0) (Agree.toAgree mv1)
        z0 z1 sz1 a1 Hb1 Hz0 Hz1 HPauth0 HPauth1 HSleft1 HCleft1
    · by_cases Hb1 : b1 = blk
      · subst b1
        have HSleft : s (some blk) = some (Shot sz1) :=
          shot_left_of_nonunit (s (some blk)) (ws (some blk)) sz1
            (Gs (some blk)) (HS (some blk)) HS1'
        have HszEq : sz1 = sz := some_shot_inj sz1 sz (HSleft.symm.trans BS)
        subst sz1
        have HupdNe : update c (some blk) (some (Shot addr)) (some blk) ≠
            (Iris.Discrete.CMRA.unit : Option (oneshotR ptrofsO)) := by
          rw [update_same_blk]
          simp
        have HCleft : update c (some blk) (some (Shot addr)) (some blk) =
            some (Shot a1) :=
          shot_left_of_nonunit _ _ a1 HupdNe (HUC (some blk)) HC1'
        have HaddrEq : a1 = addr := some_shot_inj a1 addr
          (HCleft.symm.trans (update_same_blk c (some blk) (some (Shot addr))))
        subst a1
        have Hb0' : blk ≠ b0 := Ne.symm Hb0
        obtain ⟨dq1', HPauth1⟩ :=
          auth_pointsto_lookup p fp HPauth blk z1 dq1 mv1 HP1'
        obtain ⟨dq0', HPauth0⟩ :=
          auth_pointsto_lookup p fp HPauth b0 z0 dq0 mv0 HP0'
        have HSleft0 : s (some b0) = some (Shot sz0) :=
          shot_left_of_nonunit _ _ sz0 (Gs (some b0))
            (HS (some b0)) HS0'
        have HCcomb0 : c (some b0) • wc (some b0) = some (Shot a0) := by
          simpa [update, Hb0, Ne.symm Hb0] using HC0'
        have HCleft0 : c (some b0) = some (Shot a0) :=
          shot_left_of_nonunit _ _ a0 (Gc (some b0))
            (HC (some b0)) HCcomb0
        exact (Gp b0 dq1' dq0' (Agree.toAgree mv1) (Agree.toAgree mv0)
          z1 z0 sz0 a0 Hb0' Hz1 Hz0 HPauth1 HPauth0 HSleft0 HCleft0).symm
      · apply HPT b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 Hz0 Hz1 Hneq
        · exact ⟨dq0, by
            change Iris.Discrete.View.frag SP b0 z0 = some (dq0, Agree.toAgree mv0)
            rw [SP_frag]
            exact HP0'⟩
        · simpa [TS_eq, SS, sizePart] using HS0
        · simpa [update, Hb0, Ne.symm Hb0, TC_eq, SC, addressPart] using HC0
        · exact ⟨dq1, by
            change Iris.Discrete.View.frag SP b1 z1 = some (dq1, Agree.toAgree mv1)
            rw [SP_frag]
            exact HP1'⟩
        · simpa [TS_eq, SS, sizePart] using HS1
        · simpa [update, Hb1, Ne.symm Hb1, TC_eq, SC, addressPart] using HC1

end PROPS

end

end ClightPlus
