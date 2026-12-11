/-
Copyright (c) 2025 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Сухарик (@suhr), Markus de Medeiros, Puming Liu, Zongyuan Liu
-/
module

public import Iris.Algebra.CMRA
meta import Iris.Std.RocqPorting

@[expose] public section

namespace Iris.Discrete

/-- Equip an ordinary carrier with discrete distance without choosing an OFE on the carrier itself. -/
def Carrier (α : Type u) : Type u := α

instance : OFE (Carrier α) := OFE.ofDiscrete _
instance : OFE.Discrete (Carrier α) := ⟨id⟩

/-- Unindexed laws for constructing a resource algebra with discrete distance and validity. -/
structure Laws (α : Type _) where
  pcore : α → Option α
  op : α → α → α
  Valid : α → Prop

  assoc : ∀ {x y z : α}, op x (op y z) = op (op x y) z
  comm : ∀ {x y : α}, op x y = op y x
  pcore_op_left : ∀ {x cx : α}, pcore x = some cx → op cx x = x
  pcore_idem : ∀ {x cx : α}, pcore x = some cx → pcore cx = some cx
  pcore_op_mono : ∀ {x cx : α}, pcore x = some cx →
    ∀ y, ∃ cy, pcore (op x y) = some (op cx cy)
  valid_op_left : ∀ {x y : α}, Valid (op x y) → Valid x

/-- Construct an official Iris camera from discrete algebra laws. -/
@[reducible] def ofLaws (d : Laws α) : Iris.CMRA α :=
  letI : Iris.OFE α := Iris.OFE.ofDiscrete α
  letI : Iris.OFE.Discrete α := ⟨id⟩
  Iris.CMRA.ofDiscrete d.pcore d.op d.Valid (@d.assoc) (@d.comm) (@d.pcore_op_left)
    (@d.pcore_idem) (@d.valid_op_left) (@d.pcore_op_mono)

instance (d : Laws α) : @Iris.ORA.Discrete α (ofLaws d).toORA :=
  letI := ofLaws d
  { discrete_0 := id, discrete_valid := id }

namespace CMRA

export Iris (Included IsTotal)
export Iris.IsTotal (total)
export Iris.ORA (CoreId core_id op? core assoc comm pcore_idem pcore_op_mono
  valid_op_left pcore_op_right pcore_op_self pcore_valid op_opM_assoc
  inc_op_left inc_op_right op_mono_right op_mono_left op_mono core_mono inc_refl core_op op_core
  pcore_eq_core core_idem unit unit_valid unit_left_id pcore_unit
  coreId_iff_core_eq_self)
export Iris.ORA (pcore_op_left)
namespace Included
export Iris.Included (trans)
end Included

variable [Iris.CMRA α]

abbrev op (x y : α) : α := Iris.Op.op x y
abbrev pcore (x : α) : Option α := Iris.PCore.pcore x
abbrev Valid (x : α) : Prop := Iris.Valid.Valid x

@[rocq_alias cris.Exclusive]
class Exclusive (x : α) : Prop where
  exclusive_l : ∀ y, ¬✓ x • y
export Exclusive (exclusive_l)

instance (priority := low) {x : α} [Iris.ORA.Exclusive x] : Exclusive x :=
  ⟨fun _ => Iris.ORA.not_valid_excl_op_left⟩

@[rocq_alias cris.Cancelable]
class Cancelable (x : α) : Prop where
  cancelable : ∀ {y z : α}, ✓ x • y → x • y = x • z → y = z
export Cancelable (cancelable)

@[rocq_alias cris.IdFree]
class IdFree (x : α) : Prop where
  id_free_r : ∀ y, ✓ x → ¬x • y = x
export IdFree (id_free_r)


theorem valid_op_right {x y : α} : ✓ (x • y) → ✓ y := Iris.ORA.valid_op_right x y

abbrev valid_of_included {x y : α} := @Iris.ORA.valid_of_inc α _ x y
theorem core_id_dup (x : α) [CoreId x] : x = x • x := (Iris.ORA.op_self x).symm
theorem core_eq_self [IsTotal α] (x : α) [CoreId x] : core x = x := Iris.ORA.core_eq_self
theorem core_op_core [IsTotal α] (x : α) : core x • core x = core x := Iris.ORA.core_op_core
theorem core_valid [IsTotal α] {x : α} (h : ✓ x) : ✓ core x := pcore_valid (pcore_eq_core x) h
theorem core_inc_self [IsTotal α] (x : α) : core x ≼ x := Iris.ORA.core_inc_self
theorem pcore_inc_self {x cx : α} (h : pcore x = some cx) : cx ≼ x := ⟨x, (pcore_op_left h).symm⟩

@[rocq_alias cris.exclusive_r]
theorem exclusive_r {x : α} [Exclusive x] (y : α) : ¬✓ (y • x) := by
  rw [comm]; exact exclusive_l y

@[rocq_alias cris.exclusive_opM]
theorem exclusive_opM {x : α} [Exclusive x] (my : Option α) : ✓ (x •? my) → my = none := by
  cases my with
  | none => intro _; rfl
  | some y => intro h; exact (exclusive_l _ h).elim

@[rocq_alias cris.exclusive_included]
theorem exclusive_included {x y : α} [Exclusive x] : x ≼ y → ✓ y → False
  | ⟨z, hz⟩, hv => by rw [hz] at hv; exact exclusive_l _ hv

theorem CoreId.of_pcore_eq_some {x y : α} (e : pcore x = some y) : CoreId y where
  core_id := pcore_idem e

@[rocq_alias cris.core_id_extract]
theorem core_id_extract {x y : α} [CoreId x] : x ≼ y → y = y • x := by
  rintro ⟨z, hz⟩
  rw [hz]
  -- Goal: x • z = (x • z) • x
  -- Strategy: (x • z) • x = x • (z • x) = x • (x • z) = (x • x) • z = x • z
  have h₁ : (x • z) • x = x • (z • x) := assoc.symm
  have h₂ : x • (z • x) = x • (x • z) := by
    rw [(show z • x = x • z from comm)]
  have h₃ : x • (x • z) = (x • x) • z := assoc
  have h₄ : (x • x) • z = x • z := by rw [← (core_id_dup x : x = x • x)]
  rw [h₁, h₂, h₃, h₄]
/-! ## Cancelable elements  -/

@[rocq_alias cris.cancelable_op]
instance cancelable_op {x y : α} [Cancelable x] [Cancelable y] : Cancelable (x • y) where
  cancelable {z z'} hv heq := by
    have hv' : ✓ x • (y • z) := by rw [assoc]; exact hv
    have heq' : x • (y • z) = x • (y • z') := by
      rw [assoc, heq, assoc]
    have : y • z = y • z' := cancelable hv' heq'
    have hvy : ✓ y • z := valid_op_right hv'
    exact cancelable hvy this

@[rocq_alias cris.exclusive_cancelable]
instance exclusive_cancelable {x : α} [Exclusive x] : Cancelable x where
  cancelable hv _ := (exclusive_l _ hv).elim

/-! ## Id-free elements  -/

@[rocq_alias cris.id_free_l]
theorem id_free_l {x : α} [IdFree x] (y : α) : ✓ x → ¬y • x = x := by
  intro hv heq
  refine id_free_r y hv ?_
  rw [comm]; exact heq

@[rocq_alias cris.id_free_op_r]
instance id_free_op_r {x y : α} [IdFree y] [Cancelable x] : IdFree (x • y) where
  id_free_r z hv hid := by
    have hid' : x • (y • z) = x • y := by rw [assoc]; exact hid
    have hv' : ✓ x • (y • z) := hid' ▸ hv
    have hvy : ✓ y := valid_op_left (valid_op_right hv')
    have : y • z = y := cancelable hv' hid'
    exact id_free_r z hvy this

@[rocq_alias cris.id_free_op_l]
instance id_free_op_l {x y : α} [IdFree x] [Cancelable y] : IdFree (x • y) where
  id_free_r z hv hid := by
    -- Use comm to switch x • y to y • x and apply id_free_op_r.
    have hxy : x • y = y • x := comm
    have hid_yx : (y • x) • z = y • x := hxy ▸ hid
    have hv_yx : ✓ y • x := hxy ▸ hv
    have inst : IdFree (y • x) := @id_free_op_r α _ y x _ _
    exact inst.id_free_r z hv_yx hid_yx

@[rocq_alias cris.exclusive_id_free]
instance exclusive_id_free {x : α} [Exclusive x] : IdFree x where
  id_free_r z hv hid := by
    have hne : ¬✓ x • z := exclusive_l (x := x) z
    apply hne
    rw [hid]; exact hv

end CMRA
/-! ## Properties about CMRAs with a unit element -/

namespace CMRA
variable {α : Type _} [UCMRA α]

@[rocq_alias cris.ucmra_unit_least]
theorem unit_least (x : α) : (unit : α) ≼ x := ⟨x, unit_left_id.symm⟩

@[rocq_alias cris.ucmra_unit_right_id]
theorem unit_right_id (x : α) : x • unit = x := comm.trans unit_left_id

@[rocq_alias cris.empty_cancelable]
instance empty_cancelable : Cancelable (unit : α) where
  cancelable {y z} _ heq := by
    rw [unit_left_id, unit_left_id] at heq
    exact heq

end CMRA
namespace CMRA

/-- Reduction of `pcore_op_mono` to ordinary monotonicity.  Mirrors the helper
in the Coq file. -/
theorem pcore_op_mono_of_core_mono {α : Type _} (op : α → α → α)
    (pcore : α → Option α)
    (h : ∀ (x y cx : α), (∃ z, y = op x z) → pcore x = some cx →
      ∃ cy, pcore y = some cy ∧ ∃ z, cy = op cx z)
    (x cx) (e : pcore x = some cx) (y) :
    ∃ cy, pcore (op x y) = some (op cx cy) := by
  obtain ⟨_, hcy, z, hz⟩ := h x (op x y) cx ⟨y, rfl⟩ e
  exact ⟨z, hz ▸ hcy⟩

end CMRA

/-! ## Properties about morphisms *)

A `CmraMorphism` between CMRAs preserves validity, the partial core, and the operation. -/

namespace CMRA

@[ext, rocq_alias cris.CmraMorphism]
structure Hom (α β : Type _) [CMRA α] [CMRA β] where
  f : α → β
  valid : ∀ {x : α}, ✓ x → ✓ f x
  pcore : ∀ x, (CMRA.pcore x).map f = CMRA.pcore (f x)
  op : ∀ x y, f (x • y) = f x • f y

@[inherit_doc]
infixr:25 " -D> " => Hom

instance [CMRA α] [CMRA β] : CoeFun (α -D> β) (fun _ => α → β) := ⟨fun F => F.f⟩

@[rocq_alias cris.cmra_morphism_id]
protected def Hom.id [CMRA α] : α -D> α where
  f := id
  valid h := h
  pcore x := by
    show (CMRA.pcore x).map id = CMRA.pcore x
    cases CMRA.pcore x <;> simp
  op _ _ := rfl

@[rocq_alias cris.cmra_morphism_compose]
protected def Hom.comp [CMRA α] [CMRA β] [CMRA γ] (g : β -D> γ) (f : α -D> β) :
    α -D> γ where
  f x := g.f (f.f x)
  valid := g.valid ∘ f.valid
  pcore x := by
    show (CMRA.pcore x).map (fun x => g.f (f.f x)) = CMRA.pcore (g.f (f.f x))
    have hf := f.pcore x
    have hg := g.pcore (f.f x)
    cases hcx : CMRA.pcore x with
    | none =>
      rw [hcx] at hf; simp at hf
      rw [← hf] at hg; simp at hg ⊢
      exact hg
    | some cx =>
      rw [hcx] at hf; simp at hf
      rw [← hf] at hg; simp at hg ⊢
      exact hg
  op x y := by
    show g.f (f.f (x • y)) = g.f (f.f x) • g.f (f.f y)
    rw [f.op, g.op]

@[rocq_alias cris.cmra_morphism_core]
theorem Hom.core_eq [CMRA α] [CMRA β] (f : α -D> β) (x : α) : f.f (core x) = core (f.f x) := by
  change f.f ((CMRA.pcore x).getD x) = (CMRA.pcore (f.f x)).getD (f.f x)
  have h := f.pcore x
  cases hcx : CMRA.pcore x with
  | none => rw [hcx] at h; simp at h; rw [← h]; rfl
  | some cx => rw [hcx] at h; simp at h; rw [← h]; rfl

@[rocq_alias cris.cmra_morphism_monotone]
theorem Hom.mono [CMRA α] [CMRA β] (f : α -D> β) {x y : α} : x ≼ y → f.f x ≼ f.f y
  | ⟨z, hz⟩ => ⟨f.f z, by rw [hz, f.op]⟩

end CMRA

/-! ## Transporting a CMRA equality -/

namespace CMRA

@[rocq_alias cris.cmra_transport]
def transport {α β : Type _} (h : α = β) (x : α) : β := h ▸ x


end CMRA

namespace OptionCMRA
export Iris.Option (some_op some_op_opM)
abbrev optCore [Iris.CMRA α] (x : Option α) := Iris.optionCore x
abbrev optOp [Iris.CMRA α] (x y : Option α) := Iris.optionOp x y
abbrev optValid [Iris.CMRA α] (x : Option α) := Iris.optionValid x
@[simp] theorem optOp_none_l [Iris.CMRA α] (x : Option α) : optOp none x = x := by cases x <;> rfl
@[simp] theorem optOp_none_r [Iris.CMRA α] (x : Option α) : optOp x none = x := by cases x <;> rfl
@[simp] theorem optOp_some_some [Iris.CMRA α] (x y : α) :
    optOp (some x) (some y) = some (x • y) := rfl
end OptionCMRA

namespace Prod
variable [Iris.CMRA α] [Iris.CMRA β]
abbrev pcore (x : α × β) := PCore.pcore x
theorem pcore_some_iff (x cx : α × β) : pcore x = some cx ↔
    PCore.pcore x.1 = some cx.1 ∧ PCore.pcore x.2 = some cx.2 := Iris.Prod.pcore_eq_some
theorem inc_iff (x y : α × β) : x ≼ y ↔ x.1 ≼ y.1 ∧ x.2 ≼ y.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    refine ⟨⟨z.1, ?_⟩, ⟨z.2, ?_⟩⟩
    · exact congrArg Prod.fst hz
    · exact congrArg Prod.snd hz
  · rintro ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩
    refine ⟨(z1, z2), ?_⟩
    cases x; cases y
    show (_, _) = (_, _)
    exact Prod.mk.injEq .. |>.mpr ⟨hz1, hz2⟩

theorem pair_valid (a : α) (b : β) : ✓ ((a, b) : α × β) ↔ ✓ a ∧ ✓ b := Iff.rfl

instance exclusive_left {a : α} {b : β} [CMRA.Exclusive a] : CMRA.Exclusive (a, b) where
  exclusive_l y hv := CMRA.exclusive_l (x := a) y.1 hv.1

end Prod


end Iris.Discrete
