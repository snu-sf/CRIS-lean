/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Memdata
public import CRIS.Lib.AList
public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.Csum
public import CRIS.IrisCompat.Algebra.Excl
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.Lib.DFracAgree
public import CRIS.IrisCompat.Algebra.QpFrac
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus memory resource algebra

Lean port of `mem/ClightPlusMemRA.v`.
-/

namespace ClightPlus

open Iris Iris.Discrete Iris.Discrete.CMRA Iris.Std
open CRIS

noncomputable section

set_option linter.style.nameCheck false
set_option linter.iris.style.nameCheck false

@[rocq_alias tag]
inductive tag : Type where
  | Dynamic
  | Local
  | Unfreeable

export tag (Dynamic Local Unfreeable)

@[rocq_alias oneshotR]
abbrev oneshotR (X : Type _) := Csum (Excl Unit) (Iris.Discrete.Agree X)

@[rocq_alias Pending]
def Pending {X : Type _} : oneshotR X := Csum.inl (Excl.excl ())

@[rocq_alias Shot]
def Shot {X : Type _} (x : X) : oneshotR X := Csum.inr (Agree.toAgree x)

@[rocq_alias memvalO]
abbrev memvalO := memval

@[rocq_alias tagO]
abbrev tagO := tag

@[rocq_alias ptrofsO]
abbrev ptrofsO := ptrofs

@[rocq_alias __pointstoRA]
abbrev __pointstoRA :=
  block -d> _root_.Int -d> Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)

@[rocq_alias __allocatedRA]
abbrev __allocatedRA := block -d> Option (DFracAgree.DFracAgreeR Iris.Std.Qp tagO)

@[rocq_alias _pointstoRA]
abbrev _pointstoRA := Auth Iris.Discrete.PNat __pointstoRA

@[rocq_alias _allocatedRA]
abbrev _allocatedRA := Auth Iris.Discrete.PNat __allocatedRA

@[rocq_alias _blocksizeRA]
abbrev _blocksizeRA := Option block -d> Option (oneshotR _root_.Int)

@[rocq_alias _blockaddressRA]
abbrev _blockaddressRA := Option block -d> Option (oneshotR ptrofsO)

@[rocq_alias _memRA]
abbrev _memRA := (((_pointstoRA × _allocatedRA) × _blocksizeRA) × _blockaddressRA)

@[rocq_alias mem_car]
def mem_car : Type := _memRA

@[rocq_alias memO]
abbrev memO := mem_car

set_option synthInstance.maxSize 256 in
@[reducible]
noncomputable def memRawUCMRA : UCMRA _memRA := inferInstance

@[reducible]
noncomputable def memRawCMRA : CMRA _memRA := memRawUCMRA.toCMRA

abbrev pointstoPart (m : mem_car) : _pointstoRA := m.1.1.1

abbrev allocatedPart (m : mem_car) : _allocatedRA := m.1.1.2

abbrev sizePart (m : mem_car) : _blocksizeRA := m.1.2

abbrev addressPart (m : mem_car) : _blockaddressRA := m.2

def allocationsSeparated (m : mem_car) : Prop :=
  ∀ b0 b1 tg0 tg1 sz0 sz1 a0 a1,
    0 < sz0 →
    0 < sz1 →
    b0 ≠ b1 →
    (∃ dq0, View.frag (allocatedPart m) b0 = some (dq0, Agree.toAgree tg0)) →
    sizePart m (some b0) = some (Shot sz0) →
    addressPart m (some b0) = some (Shot a0) →
    (∃ dq1, View.frag (allocatedPart m) b1 = some (dq1, Agree.toAgree tg1)) →
    sizePart m (some b1) = some (Shot sz1) →
    addressPart m (some b1) = some (Shot a1) →
    sz1 ≤ Ptrofs.unsigned a0 - Ptrofs.unsigned a1 ∨
      sz0 ≤ Ptrofs.unsigned a1 - Ptrofs.unsigned a0

def pointsSeparated (m : mem_car) : Prop :=
  ∀ b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1,
    0 ≤ z0 ∧ z0 < sz0 →
    0 ≤ z1 ∧ z1 < sz1 →
    b0 ≠ b1 →
    (∃ dq0, View.frag (pointstoPart m) b0 z0 = some (dq0, Agree.toAgree mv0)) →
    sizePart m (some b0) = some (Shot sz0) →
    addressPart m (some b0) = some (Shot a0) →
    (∃ dq1, View.frag (pointstoPart m) b1 z1 = some (dq1, Agree.toAgree mv1)) →
    sizePart m (some b1) = some (Shot sz1) →
    addressPart m (some b1) = some (Shot a1) →
    sz1 ≤ Ptrofs.unsigned a0 - Ptrofs.unsigned a1 ∨
      sz0 ≤ Ptrofs.unsigned a1 - Ptrofs.unsigned a0

def memValid (m : mem_car) : Prop :=
  memRawCMRA.Valid m ∧ allocationsSeparated m ∧ pointsSeparated m

theorem viewFrag_valid {F A B : Type _} [UFraction F] [UCMRA B]
    {R : ViewRel A B} [IsViewRel R] (v : View F R) (hv : ✓ v) : ✓ v.frag := by
  change View.valid v at hv
  unfold View.valid at hv
  cases h : v.auth with
  | none =>
      rw [h] at hv
      obtain ⟨a, ha⟩ := hv
      exact IsViewRel.rel_valid ha
  | some p =>
      rw [h] at hv
      obtain ⟨_, a, _, ha⟩ := hv
      exact IsViewRel.rel_valid ha

theorem dfracAgreeOption_op_eq_left {A : Type _}
    {x y : Option (DFracAgree.DFracAgreeR Iris.Std.Qp A)} {dq : DFrac Iris.Std.Qp} {a : A}
    (hv : ✓ x • y) (hx : x = some (dq, Agree.toAgree a)) :
    ∃ dq', x • y = some (dq', Agree.toAgree a) := by
  subst x
  cases y with
  | none => exact ⟨dq, rfl⟩
  | some y =>
      obtain ⟨dq', ag⟩ := y
      have hag : Agree.toAgree a • ag = Agree.toAgree a :=
        (Iris.Agree.valid_included hv.2 ⟨ag, rfl⟩).symm
      exact ⟨dq • dq', by
        change some (dq • dq', Agree.toAgree a • ag) = _
        rw [hag]⟩

theorem shotOption_op_eq_left {A : Type _} {x y : Option (oneshotR A)}
    {a : A} (hv : ✓ x • y) (hx : x = some (Shot a)) :
    x • y = some (Shot a) := by
  subst x
  cases y with
  | none => rfl
  | some y =>
      cases y with
      | inl _ => exact hv.elim
      | invalid => exact hv.elim
      | inr ag =>
          have hag : Agree.toAgree a • ag = Agree.toAgree a :=
            (Iris.Agree.valid_included hv ⟨ag, rfl⟩).symm
          change some (Csum.inr (Agree.toAgree a • ag)) = _
          rw [hag]
          rfl

theorem allocationsSeparated_op_left (x y : mem_car)
    (hraw : memRawCMRA.Valid (memRawCMRA.op x y))
    (hsep : allocationsSeparated (memRawCMRA.op x y)) :
    allocationsSeparated x := by
  rcases x with ⟨⟨⟨p, a⟩, s⟩, c⟩
  rcases y with ⟨⟨⟨p', a'⟩, s'⟩, c'⟩
  change (((✓ p • p' ∧ ✓ a • a') ∧ ✓ s • s') ∧ ✓ c • c') at hraw
  obtain ⟨⟨⟨_, ha⟩, hs⟩, hc⟩ := hraw
  intro b0 b1 tg0 tg1 sz0 sz1 a0 a1 hsz0 hsz1 hne
  rintro ⟨dq0, ha0⟩ hs0 hc0 ⟨dq1, ha1⟩ hs1 hc1
  have hafrag : ✓ View.frag (a • a') := viewFrag_valid (a • a') ha
  have hva0 := hafrag b0
  have hva1 := hafrag b1
  change ✓ View.frag a b0 • View.frag a' b0 at hva0
  change ✓ View.frag a b1 • View.frag a' b1 at hva1
  obtain ⟨dq0', ha0'⟩ := dfracAgreeOption_op_eq_left hva0 ha0
  obtain ⟨dq1', ha1'⟩ := dfracAgreeOption_op_eq_left hva1 ha1
  have hvs0 := hs (some b0)
  have hvs1 := hs (some b1)
  have hvc0 := hc (some b0)
  have hvc1 := hc (some b1)
  change ✓ s (some b0) • s' (some b0) at hvs0
  change ✓ s (some b1) • s' (some b1) at hvs1
  change ✓ c (some b0) • c' (some b0) at hvc0
  change ✓ c (some b1) • c' (some b1) at hvc1
  have hs0' := shotOption_op_eq_left hvs0 hs0
  have hs1' := shotOption_op_eq_left hvs1 hs1
  have hc0' := shotOption_op_eq_left hvc0 hc0
  have hc1' := shotOption_op_eq_left hvc1 hc1
  apply hsep b0 b1 tg0 tg1 sz0 sz1 a0 a1 hsz0 hsz1 hne
  · exact ⟨dq0', ha0'⟩
  · exact hs0'
  · exact hc0'
  · exact ⟨dq1', ha1'⟩
  · exact hs1'
  · exact hc1'

theorem pointsSeparated_op_left (x y : mem_car)
    (hraw : memRawCMRA.Valid (memRawCMRA.op x y))
    (hsep : pointsSeparated (memRawCMRA.op x y)) :
    pointsSeparated x := by
  rcases x with ⟨⟨⟨p, a⟩, s⟩, c⟩
  rcases y with ⟨⟨⟨p', a'⟩, s'⟩, c'⟩
  change (((✓ p • p' ∧ ✓ a • a') ∧ ✓ s • s') ∧ ✓ c • c') at hraw
  obtain ⟨⟨⟨hp, _⟩, hs⟩, hc⟩ := hraw
  intro b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 hz0 hz1 hne
  rintro ⟨dq0, hp0⟩ hs0 hc0 ⟨dq1, hp1⟩ hs1 hc1
  have hpfrag : ✓ View.frag (p • p') := viewFrag_valid (p • p') hp
  have hvp0 := hpfrag b0 z0
  have hvp1 := hpfrag b1 z1
  change ✓ View.frag p b0 z0 • View.frag p' b0 z0 at hvp0
  change ✓ View.frag p b1 z1 • View.frag p' b1 z1 at hvp1
  obtain ⟨dq0', hp0'⟩ := dfracAgreeOption_op_eq_left hvp0 hp0
  obtain ⟨dq1', hp1'⟩ := dfracAgreeOption_op_eq_left hvp1 hp1
  have hvs0 := hs (some b0)
  have hvs1 := hs (some b1)
  have hvc0 := hc (some b0)
  have hvc1 := hc (some b1)
  change ✓ s (some b0) • s' (some b0) at hvs0
  change ✓ s (some b1) • s' (some b1) at hvs1
  change ✓ c (some b0) • c' (some b0) at hvc0
  change ✓ c (some b1) • c' (some b1) at hvc1
  have hs0' := shotOption_op_eq_left hvs0 hs0
  have hs1' := shotOption_op_eq_left hvs1 hs1
  have hc0' := shotOption_op_eq_left hvc0 hc0
  have hc1' := shotOption_op_eq_left hvc1 hc1
  apply hsep b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 hz0 hz1 hne
  · exact ⟨dq0', hp0'⟩
  · exact hs0'
  · exact hc0'
  · exact ⟨dq1', hp1'⟩
  · exact hs1'
  · exact hc1'

@[reducible]
noncomputable def memCmraImpl : CMRA mem_car := Iris.Discrete.ofLaws {
    pcore := memRawCMRA.pcore
    op := memRawCMRA.op
    Valid := memValid
    assoc := @Iris.Discrete.CMRA.assoc _ memRawCMRA.toOFE memRawCMRA.toOp
    comm := @Iris.Discrete.CMRA.comm _ memRawCMRA.toOFE memRawCMRA.toOp
    pcore_op_left := @Iris.Discrete.CMRA.pcore_op_left _ memRawCMRA.toORA
    pcore_idem := @Iris.Discrete.CMRA.pcore_idem _ memRawCMRA.toOFE memRawCMRA.toPCore
    pcore_op_mono := @Iris.Discrete.CMRA.pcore_op_mono _ memRawCMRA.toORA memRawCMRA.toOrdInc
    valid_op_left := by
      intro x y h
      obtain ⟨hraw, halloc, hpoints⟩ := h
      exact ⟨memRawCMRA.valid_op_left hraw,
        allocationsSeparated_op_left x y hraw halloc,
        pointsSeparated_op_left x y hraw hpoints⟩
  }

@[rocq_alias mem_cmra_mixin]
noncomputable opaque mem_cmra_mixin : CMRA mem_car := memCmraImpl

@[rocq_alias memR]
abbrev memR := mem_car

@[reducible]
noncomputable instance instCMRAMemR : CMRA memR := memCmraImpl

theorem allocationsSeparated_unit :
    allocationsSeparated (memRawUCMRA.unit : mem_car) := by
  intro b0 b1 tg0 tg1 sz0 sz1 a0 a1 hsz0 hsz1 hne ha0 hs0
  change (none : Option (oneshotR _root_.Int)) = some (Shot sz0) at hs0
  cases hs0

theorem pointsSeparated_unit :
    pointsSeparated (memRawUCMRA.unit : mem_car) := by
  intro b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 hz0 hz1 hne hp0 hs0
  change (none : Option (oneshotR _root_.Int)) = some (Shot sz0) at hs0
  cases hs0

@[reducible]
noncomputable def memUcmraImpl : UCMRA mem_car := Iris.UORA.ofUCMRAData {
  unit := memRawUCMRA.unit
  unit_valid := ⟨memRawUCMRA.unit_valid, allocationsSeparated_unit,
    pointsSeparated_unit⟩
  unit_left_id := @Iris.Discrete.CMRA.unit_left_id _ memRawUCMRA.toUORA
  pcore_unit := @Iris.Discrete.CMRA.pcore_unit _ memRawUCMRA.toUORA
}

@[rocq_alias mem_ucmra_mixin]
noncomputable opaque mem_ucmra_mixin : UCMRA mem_car := memUcmraImpl

@[rocq_alias memUR]
abbrev memUR := mem_car

@[reducible]
noncomputable instance instUCMRAMemUR : UCMRA memUR := memUcmraImpl

/- `CmraDiscrete` is automatic after erasing the OFE step index. -/
@[rocq_alias memUR_discrete]
theorem memUR_discrete : True := trivial

@[rocq_alias memUR_op]
theorem memUR_op (_p _p' : _pointstoRA) (_a _a' : _allocatedRA)
    (_s _s' : _blocksizeRA) (_c _c' : _blockaddressRA) :
    (((_p • _p', _a • _a'), _s • _s'), _c • _c') =
      Iris.Discrete.CMRA.op (α := memUR)
        (((_p, _a), _s), _c) (((_p', _a'), _s'), _c') := rfl

@[rocq_alias update_same_blk]
theorem update_same_blk {K : Type _} [Dec K] {V : Type _}
    (m : K → V) (k : K) (v : V) :
    update m k v k = v := by
  simp [update]

@[rocq_alias update_diff_blk]
theorem update_diff_blk {K : Type _} [Dec K] {V : Type _}
    (m : K → V) (k k' : K) (v : V) (NEQ : k ≠ k') :
    update m k v k' = m k' := by
  simp [update, NEQ]

@[rocq_alias __points_to]
def __points_to (b : block) (ofs : _root_.Int) (mvs : List memval)
    (q : Iris.Std.Qp) : __pointstoRA :=
  fun _b _ofs =>
    if _b = b ∧ ofs ≤ _ofs ∧ _ofs < ofs + _root_.Int.ofNat mvs.length then
      match mvs[_root_.Int.toNat (_ofs - ofs)]? with
      | some mv => some (DFracAgree.Frac.mk q mv)
      | none => none
    else
      none

@[rocq_alias _points_to]
def _points_to (b : block) (ofs : _root_.Int) (mvs : List memval)
    (q : Iris.Std.Qp) : memUR :=
  (((Auth.frag (__points_to b ofs mvs q),
      (Iris.Discrete.CMRA.unit : _allocatedRA)),
    (Iris.Discrete.CMRA.unit : _blocksizeRA)),
  (Iris.Discrete.CMRA.unit : _blockaddressRA))

@[rocq_alias __allocated_with]
def __allocated_with (b : block) (tg : tag) (q : Iris.Std.Qp) : __allocatedRA :=
  fun _b =>
    if _b = b then some (DFracAgree.Frac.mk q tg) else none

@[rocq_alias _allocated_with]
def _allocated_with (b : block) (tg : tag) (q : Iris.Std.Qp) : memUR :=
  ((((Iris.Discrete.CMRA.unit : _pointstoRA),
      Auth.frag (__allocated_with b tg q)),
    (Iris.Discrete.CMRA.unit : _blocksizeRA)),
  (Iris.Discrete.CMRA.unit : _blockaddressRA))

@[rocq_alias __has_size]
def __has_size (ob : Option block) (sz : _root_.Int) : _blocksizeRA :=
  fun _ob =>
    match ob, _ob with
    | some b, some _b => if _b = b then some (Shot sz) else none
    | none, none => some (Shot sz)
    | _, _ => none

@[rocq_alias _has_size]
def _has_size (ob : Option block) (sz : _root_.Int) : memUR :=
  ((((Iris.Discrete.CMRA.unit : _pointstoRA), (Iris.Discrete.CMRA.unit : _allocatedRA)),
    __has_size ob sz),
  (Iris.Discrete.CMRA.unit : _blockaddressRA))

@[rocq_alias __has_base]
def __has_base (ob : Option block) (base : ptrofs) : _blockaddressRA :=
  fun _ob =>
    match ob, _ob with
    | some b, some _b => if _b = b then some (Shot base) else none
    | none, none => some (Shot base)
    | _, _ => none

@[rocq_alias _has_base]
def _has_base (ob : Option block) (base : ptrofs) : memUR :=
  ((((Iris.Discrete.CMRA.unit : _pointstoRA), (Iris.Discrete.CMRA.unit : _allocatedRA)),
    (Iris.Discrete.CMRA.unit : _blocksizeRA)),
  __has_base ob base)

end

end ClightPlus
