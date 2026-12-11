/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.BaseLogic.UPred
public import CRIS.IrisSystem.BaseLogic.Derived
public import CRIS.IrisSystem.BaseLogic.Bi
public import CRIS.IrisSystem.Lib.Allocs
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.BigOp
public import CRIS.IrisCompat.Algebra.GMap
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.IrisCompat.Algebra.ProofModeClasses
public import Iris.BI
public import Iris.BI.BigOp
public import Iris.BI.Updates
public import Iris.ProofMode
public import Iris.ProofMode.Classes
public import Iris.Std.CoPset
public import CRIS.IrisCompat.Std.Fin
public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.Mapset
public import CRIS.IrisCompat.Std.Sets
meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.BI

/-!
# Resource ownership (CRIS-style, setoid-free)

Ports `theories/iris_system/own.v`.  Defines the resource-ownership
predicates `own γ a` (typeclass-resolved at index `inG_id`) and `Own a` (raw,
operating on the full `GRAUR`).
-/

variable {«Σ» : GRA}

/-! ## iRes_singleton

A resource that places `allocsFrag γ a` at the index `inG_id` (selected by
the `inG A Σ` instance) and `unit` everywhere else. -/

/-- Convert an `a : A` to `GRA.RA Σ inG_id` using the `inG_prf` cast.
`inG_prf : GRA.RA Σ inG_id = A`, so `inG_prf.symm : A = GRA.RA Σ inG_id`. -/
def iRes_cast {A : Type _} [CMRA A] [iA : inG A «Σ»] (a : A) : GRA.RA «Σ» iA.inG_id :=
  cast iA.inG_prf.symm a

@[rocq_alias cris.iRes_singleton]
def iRes_singleton {A : Type _} [CMRA A] [iA : inG A «Σ»] (γ : GName) (a : A) : GRAUR «Σ» :=
  fun i =>
    if h : iA.inG_id = i then
      h ▸ (allocsFrag γ (iRes_cast a) : AllocsUR GName (GRA.RA «Σ» iA.inG_id))
    else
      (Discrete.CMRA.unit : AllocsUR GName (GRA.RA «Σ» i))

/-! ## `own` and `Own` -/

@[rocq_alias own_def]
def own_def {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) (a : A) : iProp «Σ» :=
  UPred.ownM (iRes_singleton γ a)

@[rocq_alias own_aux]
opaque own_aux : Iris.Std.Seal (@own_def) := ⟨@own_def, rfl⟩

/-- `own γ a` is a fragment in the slot `inG_id` of the GRA, at ghost name `γ`. -/
@[rocq_alias cris.own]
def own {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) (a : A) : iProp «Σ» :=
  (@Iris.Std.«unseal» _ (@own_def) own_aux) γ a

@[rocq_alias own_eq]
def own_eq {A : Type _} [inst : CMRA A] [i : inG A «Σ»] :
    @own «Σ» A inst i = @own_def «Σ» A inst i := by
  funext γ a
  change (@Iris.Std.«unseal» _ (@own_def) own_aux) γ a = own_def γ a
  rw [Iris.Std.seal_eq own_aux]

@[rocq_alias Own_def]
def Own_def {«Σ» : GRA} (a : GRAUR «Σ») : iProp «Σ» :=
  UPred.ownM a

@[rocq_alias Own_aux]
opaque Own_aux : Iris.Std.Seal (@Own_def) := ⟨@Own_def, rfl⟩

/-- `Own r` is raw ownership of an arbitrary GRA element. -/
@[rocq_alias Own]
def Own {«Σ» : GRA} (a : GRAUR «Σ») : iProp «Σ» :=
  (@Iris.Std.«unseal» _ (@Own_def) Own_aux) a

@[rocq_alias Own_eq]
def Own_eq {«Σ» : GRA} : @Own «Σ» = @Own_def «Σ» := by
  funext a
  change (@Iris.Std.«unseal» _ (@Own_def) Own_aux) a = Own_def a
  rw [Iris.Std.seal_eq Own_aux]

/-- Setoid-free image of Rocq's `NonExpansive (@Own Σ)` instance. -/
@[rocq_alias Own_ne]
theorem Own_ne (a1 a2 : GRAUR «Σ») (Ha : a1 = a2) :
    (Own a1 : iProp «Σ») = Own a2 := by
  cases Ha
  rfl

/-- Setoid-free image of the transparent `Proper` adapter for `Own`. -/
@[rocq_alias Own_proper]
def Own_proper : ∀ a1 a2 : GRAUR «Σ», a1 = a2 →
    (Own a1 : iProp «Σ») = Own a2 :=
  Own_ne

@[rocq_alias Own_core_persistent]
instance Own_core_persistent (a : GRAUR «Σ») [CoreId a] :
    Persistent (Own a : iProp «Σ») := by
  rw [Own_eq]
  unfold Own_def
  exact UPred.ownM_persistent a

/-! ## Basic properties of `Own` -/

/-- Standard ownership of the unit element is always derivable. -/
@[rocq_alias Own_unit]
theorem Own_unit : ⊢@{iProp «Σ»} Own (Discrete.CMRA.unit : GRAUR «Σ») := by
  rw [Own_eq]
  unfold Own_def
  exact UPred.ownM_unit _

@[rocq_alias Own_op]
theorem Own_op (a b : GRAUR «Σ») :
    (Own (a • b) : iProp «Σ») = iprop(Own a ∗ Own b) := by
  rw [Own_eq]
  unfold Own_def
  exact UPred.ownM_op a b

@[rocq_alias Own_valid]
theorem Own_valid (a : GRAUR «Σ») : (Own a : iProp «Σ») ⊢ ⌜✓ a⌝ := by
  rw [Own_eq]
  unfold Own_def
  exact UPred.ownM_valid a

@[rocq_alias Own_extends]
theorem Own_extends (a b : GRAUR «Σ») (h : a ≼ b) :
    (Own b : iProp «Σ») ⊢ Own a := by
  rw [Own_eq]
  unfold Own_def
  intro x Hv Hown
  rw [UPred.ownM_apply] at Hown
  show (UPred.ownM a).holds x
  rw [UPred.ownM_apply]
  intro Hv'
  rcases Hown Hv' with ⟨z, hz⟩
  rcases h with ⟨c, hc⟩
  refine ⟨c • z, ?_⟩
  rw [hz, hc, Discrete.CMRA.assoc]

@[rocq_alias Own_Upd]
theorem Own_Upd {a b : GRAUR «Σ»} (UPD : a ~~>₀ b) :
    (Own a : iProp «Σ») ⊢ |==> Own b := by
  rw [Own_eq]
  unfold Own_def
  exact UPred.bupd_ownM_update a b UPD

@[rocq_alias Own_pure_soundness]
theorem Own_pure_soundness {a : GRAUR «Σ»} {P : Prop} (Hv : ✓ a)
    (h : (Own a : iProp «Σ») ⊢ ⌜P⌝) : P := by
  apply UPred.ownM_pure_soundness a P Hv
  rw [Own_eq] at h
  unfold Own_def at h
  exact h

@[rocq_alias Own_general_soundness]
theorem Own_general_soundness {a : GRAUR «Σ»} {P : iProp «Σ»} (Hv : ✓ a)
    (h : (Own a : iProp «Σ») ⊢ P) : P a := by
  apply UPred.ownM_general_soundness a P Hv
  rw [Own_eq] at h
  unfold Own_def at h
  exact h

/-- From `Own a ⊢ |==> Own b` and `✓ a`, derive `✓ b`.

Coq baseline: `theories/iris_system/own.v: Own_wand_valid`. -/
@[rocq_alias Own_wand_valid]
theorem Own_wand_valid {a1 a2 : GRAUR «Σ»}
    (WAND : (Own a1 : iProp «Σ») ⊢ iprop(|==> Own a2)) (VALID : ✓ a1) : ✓ a2 := by
  apply UPred.bupd_ownM_update_2 a1 a2 (UPD := ?_) VALID
  rw [Own_eq] at WAND
  unfold Own_def at WAND
  exact WAND

/-- The bupd splitting lemma: from `Own a ⊢ |==> P ∗ Q` we can extract two
sub-resources whose `Own` provides `P` and `Q` respectively, and whose
combined ownership comes from `Own a` via a bupd.

Coq baseline: `theories/iris_system/own.v: Own_bupd_split`. -/
@[rocq_alias Own_bupd_split]
theorem Own_bupd_split {a : GRAUR «Σ»} {P Q : iProp «Σ»}
    (IMPL : (Own a : iProp «Σ») ⊢ iprop(|==> (P ∗ Q))) (VALID : ✓ a) :
    ∃ a1 a2 : GRAUR «Σ»,
      ((Own a : iProp «Σ») ⊢ iprop(|==> (Own a1 ∗ Own a2))) ∧
      ((Own a1 : iProp «Σ») ⊢ P) ∧
      ((Own a2 : iProp «Σ») ⊢ Q) ∧
      ✓ (a1 • a2) := by
  rw [Own_eq] at IMPL
  unfold Own_def at IMPL
  obtain ⟨y, z, UPD, HP, HQ⟩ := UPred.bupd_ownM_update_3 a P Q IMPL VALID
  have SPLIT : (Own a : iProp «Σ») ⊢ iprop(|==> (Own y ∗ Own z)) := by
    rw [Own_eq]
    unfold Own_def
    exact UPD
  have VALID' : ✓ (y • z) := by
    apply Own_wand_valid (a1 := a) (a2 := y • z) (VALID := VALID)
    rw [Own_op]
    exact SPLIT
  refine ⟨y, z, SPLIT, ?_, ?_, VALID'⟩
  · rw [Own_eq]; unfold Own_def; exact HP
  · rw [Own_eq]; unfold Own_def; exact HQ

/-- The non-update splitting lemma: from `Own a ⊢ P ∗ Q` we can decompose
`a = a₁ • a₂` such that `Own a₁ ⊢ P` and `Own a₂ ⊢ Q`.

Coq baseline: `theories/iris_system/own.v: Own_split`. -/
@[rocq_alias Own_split]
theorem Own_split {a : GRAUR «Σ»} {P Q : iProp «Σ»}
    (IMPL : (Own a : iProp «Σ») ⊢ iprop(P ∗ Q)) (VALID : ✓ a) :
    ∃ a₁ a₂ : GRAUR «Σ», a = a₁ • a₂ ∧
      ((Own a₁ : iProp «Σ») ⊢ P) ∧ ((Own a₂ : iProp «Σ») ⊢ Q) := by
  rw [Own_eq] at IMPL
  unfold Own_def at IMPL
  -- IMPL is now Entails (UPred.ownM a) (UPred.sep P Q) (since iprop(P ∗ Q) = UPred.sep P Q)
  have hown_a : (UPred.ownM a).holds a := by
    rw [UPred.ownM_apply]; intro _; exact inc_refl a
  have hsep : (UPred.sep P Q).holds a := IMPL a VALID hown_a
  rw [UPred.sep_apply] at hsep
  rcases hsep VALID with ⟨a₁, a₂, hxeq, HP, HQ⟩
  refine ⟨a₁, a₂, hxeq, ?_, ?_⟩
  · rw [Own_eq]
    unfold Own_def
    intro x Hv Hown
    rw [UPred.ownM_apply] at Hown
    rcases Hown Hv with ⟨w, hw⟩
    rw [hw]
    exact P.mono HP ⟨w, rfl⟩
  · rw [Own_eq]
    unfold Own_def
    intro x Hv Hown
    rw [UPred.ownM_apply] at Hown
    rcases Hown Hv with ⟨w, hw⟩
    rw [hw]
    exact Q.mono HQ ⟨w, rfl⟩

/-- From `Own a ⊢ |==> ⌜P⌝` for valid `a`, derive `P`.

Coq baseline: `theories/iris_system/own.v: Own_bupd_pure_soundness`. -/
@[rocq_alias Own_bupd_pure_soundness]
theorem Own_bupd_pure_soundness {a : GRAUR «Σ»} {P : Prop} (VALID : ✓ a)
    (DERIV : (Own a : iProp «Σ») ⊢ iprop(|==> ⌜P⌝)) : P := by
  have SPLIT : (Own a : iProp «Σ») ⊢ iprop(|==> (⌜P⌝ ∗ emp)) :=
    DERIV.trans (BIUpdate.mono BI.sep_emp.2)
  obtain ⟨a1, a2, _, HPure, _, VALID'⟩ := Own_bupd_split SPLIT VALID
  exact Own_pure_soundness (valid_op_left VALID') HPure

/-- The core completeness lemma: if `Own a ⊢ □ P` for a valid `a`, then
`Own (core a) ⊢ □ P`.

Coq baseline: `theories/iris_system/own.v: own_core_completeness`. -/
@[rocq_alias own_core_completeness]
theorem own_core_completeness {a : GRAUR «Σ»} {P : iProp «Σ»} (VALID : ✓ a)
    (OWN : (Own a : iProp «Σ») ⊢ iprop(□ P)) :
    (Own (Discrete.CMRA.core a) : iProp «Σ») ⊢ iprop(□ P) := by
  -- For BIAffine, □ P ⊣⊢ <pers> P.  So OWN gives (<pers> P).holds a, which
  -- means P.holds (core a).  Then we can build a witness for Own (core a) ⊢ □ P.
  have hPersOwn : (Own a : iProp «Σ») ⊢ iprop(<pers> P) :=
    OWN.trans BI.intuitionistically_iff_persistently.mp
  have hPers : (UPred.persistently P).holds a := by
    apply UPred.ownM_general_soundness a (UPred.persistently P) VALID
    rw [Own_eq] at hPersOwn
    unfold Own_def at hPersOwn
    exact hPersOwn
  rw [UPred.persistently_apply] at hPers
  have hPa : P.holds (Discrete.CMRA.core a) := hPers VALID
  have hPersGoal : (Own (Discrete.CMRA.core a) : iProp «Σ») ⊢ iprop(<pers> P) := by
    intro x Hv Hown
    show (UPred.persistently P).holds x
    rw [UPred.persistently_apply]
    intro Hvx
    -- Hown : (Own (core a)).holds x; with `unfold Own; rw [UPred.ownM_apply]`,
    -- this gives core a ≼ x, so core a ≼ x. Then P.holds (core x) — we use
    -- that core a ≼ x and core_mono to get core a ≼ core x... actually,
    -- we need `core a ≼ core x`, which comes from `core_mono`.
    have Hown' : (UPred.ownM (Discrete.CMRA.core a)).holds x := by
      rw [Own_eq] at Hown
      unfold Own_def at Hown
      exact Hown
    rw [UPred.ownM_apply] at Hown'
    have Hinc := Hown' Hv
    -- Hinc : core a ≼ x
    -- core_mono : x ≼ y → core x ≼ core y. Apply to Hinc to get core (core a) ≼ core x.
    -- core_idem : core (core a) = core a. So core a ≼ core x.
    have Hinc2 : Discrete.CMRA.core a ≼ Discrete.CMRA.core x := by
      have h1 : Discrete.CMRA.core (Discrete.CMRA.core a) ≼ Discrete.CMRA.core x := core_mono Hinc
      rw [Discrete.CMRA.core_idem] at h1
      exact h1
    -- Now P.mono: P.holds (core a) → core a ≼ core x → P.holds (core x).
    exact P.mono hPa Hinc2
  exact hPersGoal.trans BI.intuitionistically_iff_persistently.mpr

/-- From `Own a ⊢ |==> Own b`, derive the underlying CMRA frame-preserving
update `a ~~>₀ b`.

Coq baseline: `theories/iris_system/own.v: Own_bupd_update`. -/
@[rocq_alias Own_bupd_update]
theorem Own_bupd_update {a b : GRAUR «Σ»}
    (UPD : (Own a : iProp «Σ») ⊢ iprop(|==> Own b)) : a ~~>₀ b := by
  rw [Own_eq] at UPD
  unfold Own_def at UPD
  intro mz Hv
  -- UPD is now Entails (UPred.ownM a) (UPred.bupd (UPred.ownM b))
  have hown_a : (UPred.ownM a).holds a := by
    rw [UPred.ownM_apply]; intro _; exact inc_refl a
  cases mz with
  | none =>
    -- Hv : ✓ (a •? none) = ✓ a, want : ✓ (b •? none) = ✓ b
    show ✓ b
    have Hva : ✓ a := Hv
    have hbupd : (UPred.bupd (UPred.ownM b)).holds a := UPD a Hva hown_a
    rw [UPred.bupd_apply] at hbupd
    rcases hbupd with ⟨x', H⟩
    have hu : ✓ (a • Discrete.CMRA.unit) := by rw [Discrete.CMRA.unit_right_id]; exact Hva
    rcases H Discrete.CMRA.unit hu with ⟨Hvx', Hown_b⟩
    rw [Discrete.CMRA.unit_right_id] at Hvx'
    have Hown_b' : (UPred.ownM b).holds x' := Hown_b
    rw [UPred.ownM_apply] at Hown_b'
    exact valid_of_included (Hown_b' Hvx') Hvx'
  | some z =>
    -- Hv : ✓ (a • z), want : ✓ (b • z)
    show ✓ (b • z)
    have Hvaz : ✓ (a • z) := Hv
    have Hva : ✓ a := valid_op_left Hvaz
    have hbupd : (UPred.bupd (UPred.ownM b)).holds a := UPD a Hva hown_a
    rw [UPred.bupd_apply] at hbupd
    rcases hbupd with ⟨x', H⟩
    rcases H z Hvaz with ⟨Hvx'z, Hown_b⟩
    have Hvx' : ✓ x' := valid_op_left Hvx'z
    have Hown_b' : (UPred.ownM b).holds x' := Hown_b
    rw [UPred.ownM_apply] at Hown_b'
    rcases Hown_b' Hvx' with ⟨c, hc⟩
    rw [hc] at Hvx'z
    -- Hvx'z : ✓ ((b • c) • z); convert to ✓ ((b • z) • c) and use valid_op_left
    have hperm : (b • c) • z = (b • z) • c := by
      rw [show (b • c) • z = b • (c • z) from Discrete.CMRA.assoc.symm]
      rw [show c • z = z • c from Discrete.CMRA.comm]
      rw [show b • (z • c) = (b • z) • c from Discrete.CMRA.assoc]
    rw [hperm] at Hvx'z
    exact valid_op_left Hvx'z

/-! ## CMRA-cast lemmas via `inG_heq`

These show that `iRes_cast` is a CMRA homomorphism on operation/validity.
The key is `inG_heq` from the `inG` typeclass, which witnesses that the
caller-supplied `[CMRA A]` instance is heterogeneously equal to the canonical
`GRA.instCMRA Σ inG_id`.  After `subst inG_prf` and `cases inG_heq`, the cast
trivially preserves the operation. -/

/-- A general-purpose lemma: `cast` is a CMRA homomorphism on operation,
provided the CMRA instances coincide via HEq. -/
private theorem cast_op_heq {α β : Type _} [iα : CMRA α] [iβ : CMRA β]
    (h : α = β) (hheq : HEq iα iβ) (x y : α) :
    cast h (x • y) = cast h x • cast h y := by
  subst h
  cases hheq
  rfl

private theorem cast_valid_heq {α β : Type _} [iα : CMRA α] [iβ : CMRA β]
    (h : α = β) (hheq : HEq iα iβ) (x : α) :
    ✓ (cast h x : β) ↔ ✓ x := by
  subst h
  cases hheq
  rfl

private theorem cast_coreId_heq {α β : Type _} [iα : CMRA α] [iβ : CMRA β]
    (h : α = β) (hheq : HEq iα iβ) (x : α) [hco : CoreId x] :
    CoreId (cast h x : β) := by
  subst h
  cases hheq
  exact hco

theorem iRes_cast_op {A : Type _} [CMRA A] [iA : inG A «Σ»] (a b : A) :
    (iRes_cast (a • b) : GRA.RA «Σ» iA.inG_id) =
    (iRes_cast a : GRA.RA «Σ» iA.inG_id) • iRes_cast b := by
  unfold iRes_cast
  exact cast_op_heq iA.inG_prf.symm iA.inG_heq.symm a b

theorem iRes_cast_valid {A : Type _} [CMRA A] [iA : inG A «Σ»] (a : A) :
    ✓ (iRes_cast a : GRA.RA «Σ» iA.inG_id) ↔ ✓ a := by
  unfold iRes_cast
  exact cast_valid_heq iA.inG_prf.symm iA.inG_heq.symm a

/-! ## Properties of `iRes_singleton` -/

/-- Setoid-free image of Rocq's `NonExpansive (@iRes_singleton … γ)`
instance. -/
@[rocq_alias cris.iRes_singleton_ne]
theorem iRes_singleton_ne {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) (a1 a2 : A) (Ha : a1 = a2) :
    iRes_singleton («Σ» := «Σ») γ a1 = iRes_singleton γ a2 := by
  cases Ha
  rfl

/-- Setoid-free image of the transparent `Proper` adapter. -/
@[rocq_alias iRes_singleton_proper]
def iRes_singleton_proper {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) : ∀ a1 a2 : A, a1 = a2 →
      iRes_singleton («Σ» := «Σ») γ a1 = iRes_singleton γ a2 :=
  iRes_singleton_ne γ

theorem iRes_singleton_apply_self {A : Type _} [CMRA A] [iA : inG A «Σ»]
    (γ : GName) (a : A) :
    iRes_singleton γ a iA.inG_id =
    (allocsFrag γ (iRes_cast a) : AllocsUR GName (GRA.RA «Σ» iA.inG_id)) := by
  show (if h : iA.inG_id = iA.inG_id then _ else _) = _
  simp only [↓reduceDIte]

theorem iRes_singleton_apply_ne {A : Type _} [CMRA A] [iA : inG A «Σ»]
    {γ : GName} {a : A} {i : gid «Σ»} (h : iA.inG_id ≠ i) :
    iRes_singleton γ a i = (Discrete.CMRA.unit : AllocsUR GName (GRA.RA «Σ» i)) := by
  show (if h : iA.inG_id = i then _ else _) = _
  rw [dite_eq_right h]

theorem iRes_singleton_op {A : Type _} [CMRA A] [iA : inG A «Σ»] (γ : GName) (a b : A) :
    iRes_singleton («Σ» := «Σ») γ (a • b) =
    iRes_singleton γ a • iRes_singleton («Σ» := «Σ») γ b := by
  funext i
  show iRes_singleton γ (a • b) i = iRes_singleton γ a i • iRes_singleton γ b i
  by_cases hi : iA.inG_id = i
  · subst hi
    rw [iRes_singleton_apply_self, iRes_singleton_apply_self, iRes_singleton_apply_self]
    rw [iRes_cast_op a b]
    rw [allocsFrag_op]
  · rw [iRes_singleton_apply_ne hi, iRes_singleton_apply_ne hi, iRes_singleton_apply_ne hi]
    show (Discrete.CMRA.unit : AllocsUR GName (GRA.RA «Σ» i)) =
         (Discrete.CMRA.unit : AllocsUR GName (GRA.RA «Σ» i)) • (Discrete.CMRA.unit : AllocsUR GName (GRA.RA «Σ» i))
    rw [Discrete.CMRA.unit_left_id]

theorem iRes_singleton_valid {A : Type _} [CMRA A] [iA : inG A «Σ»] (γ : GName) (a : A) :
    ✓ (iRes_singleton («Σ» := «Σ») γ a) → ✓ a := by
  intro hv
  have hidx := hv iA.inG_id
  rw [iRes_singleton_apply_self] at hidx
  have hcast : ✓ (iRes_cast a : GRA.RA «Σ» iA.inG_id) := (allocsFrag_valid _ _).mp hidx
  exact (iRes_cast_valid a).mp hcast

/-! ## Properties of `own` -/

/-- Setoid-free image of Rocq's `NonExpansive (@own … γ)` instance. -/
@[rocq_alias cris.own_ne]
theorem own_ne {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) (a1 a2 : A) (Ha : a1 = a2) :
    (own («Σ» := «Σ») γ a1 : iProp «Σ») = own γ a2 := by
  cases Ha
  rfl

/-- Setoid-free image of the transparent `Proper` adapter for `own`. -/
@[rocq_alias own_proper]
def own_proper {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) : ∀ a1 a2 : A, a1 = a2 →
      (own («Σ» := «Σ») γ a1 : iProp «Σ») = own γ a2 :=
  own_ne γ

@[rocq_alias cris.own_op]
theorem own_op {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) (a b : A) :
    (own γ (a • b) : iProp «Σ») = iprop(own γ a ∗ own γ b) := by
  rw [own_eq]
  unfold own_def
  show UPred.ownM _ = _
  rw [iRes_singleton_op]
  exact UPred.ownM_op _ _

@[rocq_alias cris.own_mono]
theorem own_mono {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) {a1 a2 : A}
    (Ha : a2 ≼ a1) :
    (own γ a1 : iProp «Σ») ⊢ own γ a2 := by
  rcases Ha with ⟨c, rfl⟩
  exact (BIBase.Entails.of_eq (own_op γ a2 c)).trans BI.sep_elim_left

/-- Setoid-free image of Rocq's reverse-inclusion `Proper` instance. -/
@[rocq_alias own_mono']
theorem own_mono' {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (a1 a2 : A) (Ha : a2 ≼ a1) :
    (own γ a1 : iProp «Σ») ⊢ own γ a2 :=
  own_mono γ Ha

@[rocq_alias cris.own_valid]
theorem own_valid {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) (a : A) :
    (own γ a : iProp «Σ») ⊢ ⌜✓ a⌝ := by
  rw [own_eq]
  unfold own_def
  intro x Hv Hown
  rw [UPred.ownM_apply] at Hown
  show (UPred.pure _).holds x
  rw [UPred.pure_apply]
  intro Hv'
  have hSing : ✓ (iRes_singleton («Σ» := «Σ») γ a) := by
    rcases Hown Hv' with ⟨z, hz⟩
    rw [hz] at Hv'
    exact valid_op_left Hv'
  exact iRes_singleton_valid γ a hSing

/-- Cast preserves frame-preserving updates. -/
theorem iRes_cast_update {A : Type _} [CMRA A] [iA : inG A «Σ»] {a a' : A} (UPD : a ~~>₀ a') :
    (iRes_cast a : GRA.RA «Σ» iA.inG_id) ~~>₀ iRes_cast a' := by
  unfold iRes_cast
  -- Generalize over the inG_id.
  obtain ⟨i, hp, hheq⟩ := iA
  subst hp
  cases hheq
  exact UPD

@[rocq_alias cris.own_update]
theorem own_update {A : Type _} [CMRA A] [iA : inG A «Σ»]
    (γ : GName) {a a' : A} (UPD : a ~~>₀ a') :
    (own γ a : iProp «Σ») ⊢ |==> own γ a' := by
  rw [own_eq]
  unfold own_def
  apply UPred.bupd_ownM_update
  apply discreteFunUpdate
  intro i
  by_cases hi : iA.inG_id = i
  · subst hi
    rw [iRes_singleton_apply_self, iRes_singleton_apply_self]
    apply allocsFrag_update
    exact iRes_cast_update UPD
  · rw [iRes_singleton_apply_ne hi, iRes_singleton_apply_ne hi]
    exact Update.id

/-- Two `own`s on the same `γ` combine into one. -/
@[rocq_alias cris.own_update_2]
theorem own_update_2 {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName)
    {a₁ a₂ a' : A} (UPD : a₁ • a₂ ~~>₀ a') :
    iprop(own γ a₁ ∗ own γ a₂ : iProp «Σ») ⊢ |==> own γ a' := by
  rw [show (iprop(own γ a₁ ∗ own γ a₂) : iProp «Σ») = own γ (a₁ • a₂) from
        (own_op γ a₁ a₂).symm]
  exact own_update γ UPD

/-- Three `own`s on the same `γ` combine into one. -/
@[rocq_alias cris.own_update_3]
theorem own_update_3 {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName)
    {a₁ a₂ a₃ a' : A} (UPD : (a₁ • a₂) • a₃ ~~>₀ a') :
    iprop((own γ a₁ ∗ own γ a₂) ∗ own γ a₃ : iProp «Σ») ⊢ |==> own γ a' := by
  rw [show (iprop((own γ a₁ ∗ own γ a₂) ∗ own γ a₃) : iProp «Σ»)
        = own γ ((a₁ • a₂) • a₃) from by
      rw [own_op γ (a₁ • a₂) a₃, own_op γ a₁ a₂]]
  exact own_update γ UPD

/-- From two ownerships at the same name, derive validity of their composition. -/
@[rocq_alias cris.own_valid_2]
theorem own_valid_2 {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) (a₁ a₂ : A) :
    iprop(own γ a₁ ∗ own γ a₂ : iProp «Σ») ⊢ ⌜✓ (a₁ • a₂)⌝ := by
  rw [own_eq]
  unfold own_def
  intro x Hv Hsep
  have Hsep' : (UPred.sep (UPred.ownM _) (UPred.ownM _) : UPred (GRAUR «Σ»)).holds x := Hsep
  rw [UPred.sep_apply] at Hsep'
  show (UPred.pure _).holds x
  rw [UPred.pure_apply]
  intro Hv'
  rcases Hsep' Hv with ⟨x1, x2, hx, Hown1, Hown2⟩
  have Hown1' : (UPred.ownM _).holds x1 := Hown1
  have Hown2' : (UPred.ownM _).holds x2 := Hown2
  rw [UPred.ownM_apply] at Hown1' Hown2'
  rw [hx] at Hv
  rcases Hown1' (valid_op_left Hv) with ⟨z1, hz1⟩
  rcases Hown2' (valid_op_right Hv) with ⟨z2, hz2⟩
  have hSing : ✓ (iRes_singleton («Σ» := «Σ») γ (a₁ • a₂)) := by
    rw [iRes_singleton_op]
    refine valid_of_included ⟨z1 • z2, ?_⟩ Hv
    rw [hz1, hz2]
    -- Show: (iRes γ a₁ • z1) • (iRes γ a₂ • z2)
    --     = (iRes γ a₁ • iRes γ a₂) • (z1 • z2)
    let r1 : GRAUR «Σ» := iRes_singleton γ a₁
    let r2 : GRAUR «Σ» := iRes_singleton γ a₂
    show (r1 • z1) • (r2 • z2) = (r1 • r2) • (z1 • z2)
    rw [show (r1 • z1) • (r2 • z2) = r1 • (z1 • (r2 • z2)) from Discrete.CMRA.assoc.symm,
        show z1 • (r2 • z2) = (z1 • r2) • z2 from Discrete.CMRA.assoc,
        show z1 • r2 = r2 • z1 from Discrete.CMRA.comm,
        show (r2 • z1) • z2 = r2 • (z1 • z2) from Discrete.CMRA.assoc.symm,
        show r1 • (r2 • (z1 • z2)) = (r1 • r2) • (z1 • z2) from Discrete.CMRA.assoc]
  exact iRes_singleton_valid γ (a₁ • a₂) hSing

/-- Three `own`s validity. -/
@[rocq_alias cris.own_valid_3]
theorem own_valid_3 {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) (a₁ a₂ a₃ : A) :
    iprop((own γ a₁ ∗ own γ a₂) ∗ own γ a₃ : iProp «Σ») ⊢ ⌜✓ ((a₁ • a₂) • a₃)⌝ := by
  rw [show (iprop((own γ a₁ ∗ own γ a₂) ∗ own γ a₃) : iProp «Σ»)
        = own γ ((a₁ • a₂) • a₃) from by
      rw [own_op γ (a₁ • a₂) a₃, own_op γ a₁ a₂]]
  exact own_valid γ ((a₁ • a₂) • a₃)

@[rocq_alias cris.iRes_singleton_core_id]
instance iRes_singleton_core_id {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) (a : A) [CoreId a] :
    CoreId (iRes_singleton («Σ» := «Σ») γ a) where
  core_id := by
    show some (fun i' => Discrete.CMRA.core (iRes_singleton («Σ» := «Σ») γ a i')) =
      some (iRes_singleton γ a)
    congr 1
    funext i'
    by_cases Hi : i.inG_id = i'
    · subst Hi
      rw [iRes_singleton_apply_self]
      have Hcast : CoreId (iRes_cast («Σ» := «Σ») a) :=
        cast_coreId_heq i.inG_prf.symm i.inG_heq.symm a
      have Hfrag : CoreId (allocsFrag γ (iRes_cast («Σ» := «Σ») a)) :=
        @allocsFrag_core_id _ _ _ _ _ (iRes_cast a) Hcast
      exact Discrete.CMRA.coreId_iff_core_eq_self.mp Hfrag
    · rw [iRes_singleton_apply_ne Hi]
      exact Discrete.CMRA.coreId_iff_core_eq_self.mp inferInstance

@[rocq_alias cris.own_core_persistent]
instance own_core_persistent {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (a : A) [CoreId a] : Persistent (own («Σ» := «Σ») γ a) := by
  rw [own_eq]
  unfold own_def
  exact UPred.ownM_persistent (iRes_singleton γ a)

@[rocq_alias cris.own_timeless]
instance own_timeless {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (a : A) : Timeless (own («Σ» := «Σ») γ a) :=
  UPred.upred_timeless _

/-! ## IntoSep / FromSep instances for `UPred.ownM`

This allows BI proof mode tactics like `icases` to destructure
`UPred.ownM (a • b)` into `UPred.ownM a ∗ UPred.ownM b`. -/

instance into_sep_UPred_ownM {M : Type _} [UCMRA M] (a b : M) :
    Iris.ProofMode.IntoSep (UPred.ownM (a • b)) (UPred.ownM a) (UPred.ownM b) where
  into_sep := by
    rw [UPred.ownM_op]
    exact .rfl

instance from_sep_UPred_ownM {M : Type _} [UCMRA M] (a b : M) :
    Iris.ProofMode.FromSep (UPred.ownM (a • b)) (UPred.ownM a) (UPred.ownM b) where
  from_sep := by
    rw [UPred.ownM_op]
    exact .rfl

/-! ## Proof-mode class instances for `own` -/

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.into_sep_own, instance]
theorem into_sep_own {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (a b1 b2 : A) [IsOp a b1 b2] :
    Iris.ProofMode.IntoSep (own γ a : iProp «Σ») (own γ b1) (own γ b2) :=
  { into_sep := by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      exact BIBase.Entails.of_eq (own_op γ b1 b2) }

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.into_and_own, instance]
theorem into_and_own {A : Type _} [CMRA A] [inG A «Σ»] (p : Bool)
    (γ : GName) (a b1 b2 : A) [IsOp a b1 b2] :
    Iris.ProofMode.IntoAnd p (own γ a : iProp «Σ») (own γ b1) (own γ b2) :=
  { into_and := BI.intuitionisticallyIf_mono <| by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      exact (BIBase.Entails.of_eq (own_op γ b1 b2)).trans BI.sep_and }

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.from_sep_own, instance]
theorem from_sep_own {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (a b1 b2 : A) [IsOp a b1 b2] :
    Iris.ProofMode.FromSep (own γ a : iProp «Σ») (own γ b1) (own γ b2) :=
  { from_sep := by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      exact BIBase.Entails.of_eq (own_op γ b1 b2).symm }

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.combine_sep_as_own, instance default - 10]
theorem combine_sep_as_own {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (a b1 b2 : A) [h : Iris.IsOp .merge a b1 b2] :
    Iris.ProofMode.CombineSepAs (own γ b1 : iProp «Σ») (own γ b2) (own γ a) :=
  { combine_sep_as := by
      rw [h.is_op]
      exact BIBase.Entails.of_eq (own_op γ b1 b2).symm }

/-- `CombineSepGives` for `own γ b₁ ∗ own γ b₂`: extracts `⌜✓ (b₁ • b₂)⌝`
    as a persistent fact.  Mirrors Coq's `combine_sep_gives_own`. -/
@[rocq_alias cris.combine_sep_gives_own]
instance combine_sep_gives_own {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (b1 b2 : A) :
    Iris.ProofMode.CombineSepGives (own γ b1 : iProp «Σ») (own γ b2)
        iprop(⌜✓ (b1 • b2)⌝) where
  combine_sep_gives := by
    rw [show (iprop(own γ b1 ∗ own γ b2) : iProp «Σ») = own γ (b1 • b2) from
          (own_op γ b1 b2).symm]
    exact (own_valid γ (b1 • b2)).trans
      (BI.persistently_intro (P := iprop(⌜✓ (b1 • b2)⌝)))

set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.from_and_own_persistent, instance]
theorem from_and_own_persistent {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (a b1 b2 : A) [IsOp a b1 b2]
    [Hb : TCOr (CoreId b1) (CoreId b2)] :
    Iris.ProofMode.FromAnd (own γ a : iProp «Σ») (own γ b1) (own γ b2) :=
  { from_and := by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      have Hop : iprop(own γ b1 ∗ own γ b2 : iProp «Σ») ⊢ own γ (b1 • b2) :=
        BIBase.Entails.of_eq (own_op γ b1 b2).symm
      cases Hb with
      | l => exact BI.persistent_and_sep_mp.trans Hop
      | r => exact BI.persistent_and_sep_mp.trans Hop }

/-! ## `own_cmra_sep_homomorphism` and `big_opL_own`

These mirror Coq's `own_cmra_sep_homomorphism` and `big_opL_own` from
`theories/iris_system/own.v`. -/

/-- `own γ` is a `WeakMonoidHomomorphism` from `(A, op)` to `(iProp Σ, sep)`.
    Mirrors Coq's `own_cmra_sep_homomorphism`. -/
@[rocq_alias cris.own_cmra_sep_homomorphism]
instance own_cmra_sep_homomorphism {A : Type _} [UCMRA A] [inG A «Σ»] (γ : GName) :
    Iris.Discrete.Algebra.WeakMonoidHomomorphism (Discrete.CMRA.op : A → A → A)
      (BI.sep : iProp «Σ» → iProp «Σ» → iProp «Σ»)
      (Discrete.CMRA.unit : A) (BI.emp : iProp «Σ») (own γ) where
  map_op := own_op γ _ _

/-- For non-empty lists, `own γ` distributes over the big operation.
    Mirrors Coq's `big_opL_own`. -/
@[rocq_alias cris.big_opL_own]
theorem big_opL_own {A : Type _} [UCMRA A] [inG A «Σ»] (γ : GName)
    {B : Type _} (f : Nat → B → A) (l : List B) (hne : l ≠ []) :
    (own γ (Iris.Algebra.bigOpL Discrete.CMRA.op f l) : iProp «Σ») =
      Iris.BI.bigSepL (fun k x => own γ (f k x)) l :=
  Iris.Discrete.Algebra.bigOpL_hom_weak (H := own_cmra_sep_homomorphism γ) f hne

@[rocq_alias cris.big_opM_own]
theorem big_opM_own {A : Type _} [UCMRA A] [inG A «Σ»]
    {K : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] [DecidableEq K]
    {B : Type _} (γ : GName) (g : K → B → A) (m : Iris.Std.GMap K B)
    (Hne : m ≠ ∅) :
    (own γ (Iris.Algebra.bigOpM Discrete.CMRA.op g m) : iProp «Σ») =
      Iris.BI.bigSepM (fun k x => own γ (g k x)) m := by
  refine Iris.Discrete.Algebra.bigOpL_hom_weak (H := own_cmra_sep_homomorphism γ)
    (fun _ (kv : K × B) => g kv.1 kv.2) ?_
  intro hempty
  apply Hne
  rw [← Iris.Std.LawfulFiniteMap.ofList_toList (m := m),
    show Iris.Std.LawfulFiniteMap.toList m = [] from hempty]
  rfl

@[rocq_alias cris.big_opS_own]
theorem big_opS_own {A : Type _} [UCMRA A] [inG A «Σ»]
    {B : Type _} [Ord B] [Std.TransOrd B] [Std.LawfulEqOrd B]
    (γ : GName) (g : B → A) (X : Iris.Std.GSet B) (Hne : X ≠ ∅) :
    (own γ (Iris.Algebra.bigOpS Discrete.CMRA.op g X) : iProp «Σ») =
      Iris.BI.bigSepS (fun x => own γ (g x)) X := by
  refine Iris.Discrete.Algebra.bigOpL_hom_weak (H := own_cmra_sep_homomorphism γ)
    (fun _ => g) ?_
  intro hempty
  apply Hne
  ext x
  simp [← Iris.Std.FiniteSet.mem_toList, hempty, Iris.Std.FiniteSet.toList_empty]

@[rocq_alias cris.big_opMS_own]
theorem big_opMS_own {A : Type _} [UCMRA A] [inG A «Σ»]
    {B : Type _} [Ord B] [Std.TransOrd B] [Std.LawfulEqOrd B]
    (γ : GName) (g : B → A) (X : Iris.Std.GMultiset B) (Hne : X ≠ ∅) :
    (own γ (Iris.Algebra.bigOpMS Discrete.CMRA.op g X) : iProp «Σ») =
      Iris.BI.bigSepMS (fun x => own γ (g x)) X :=
  Iris.Discrete.Algebra.bigOpL_hom_weak (H := own_cmra_sep_homomorphism γ)
    (fun _ => g) (Iris.Std.GMultiset.elements_ne_nil X Hne)

@[rocq_alias cris.own_cmra_sep_entails_homomorphism, instance]
theorem own_cmra_sep_entails_homomorphism {A : Type _} [UCMRA A]
    [inG A «Σ»] (γ : GName) :
    Iris.Discrete.Algebra.RelMonoidHomomorphism (Discrete.CMRA.op : A → A → A)
      (BI.sep : iProp «Σ» → iProp «Σ» → iProp «Σ»)
      (Discrete.CMRA.unit : A) (BI.emp : iProp «Σ»)
      (BIBase.Entails (PROP := iProp «Σ»)) (own γ) :=
  { map_op := BIBase.Entails.of_eq (own_op γ _ _)
    map_unit := BI.Affine.affine
    rel_refl := .rfl
    rel_trans := BIBase.Entails.trans
    op_mono := BI.sep_mono }

end CRIS

/-! ## CoPset auxiliary lemmas

Ports the parts of stdpp's `coPset.v` infrastructure that are needed for the
`own_admin` definition: splitting an infinite `CoPset` into two disjoint
infinite parts, plus the `pick`-on-infinite lemma. -/

namespace CoPset

open Iris.Std Iris.Std.LawfulSet

/-- The full `CoPset` is infinite. -/
theorem full_infinite : setInfinite (CoPset.full : CoPset) := by
  rw [← not_isFinite_setInfinite]
  intro h
  simp [isFinite, CoPset.full, CoPsetRaw.isFinite] at h

/-- `isFinite` for a `node`. -/
private theorem isFinite_node (b : Bool) (l r : CoPsetRaw) :
    CoPsetRaw.isFinite (CoPsetRaw.node b l r) =
    (CoPsetRaw.isFinite l && CoPsetRaw.isFinite r) := rfl

/-- If `splitLeft X` is finite, then so is `X` (raw). -/
private theorem leftRaw_finite (t : CoPsetRaw) :
    CoPsetRaw.isFinite (leftRaw t) = true → CoPsetRaw.isFinite t = true := by
  induction t with
  | leaf b => cases b <;> simp_all [leftRaw, CoPsetRaw.isFinite]
  | node b l r IHl IHr =>
    intro H
    simp only [leftRaw, isFinite_node', Bool.and_eq_true] at H
    simp only [isFinite_node, Bool.and_eq_true]
    exact ⟨IHl H.1, IHr H.2⟩

/-- If `splitRight X` is finite, then so is `X` (raw). -/
private theorem rightRaw_finite (t : CoPsetRaw) :
    CoPsetRaw.isFinite (rightRaw t) = true → CoPsetRaw.isFinite t = true := by
  induction t with
  | leaf b => cases b <;> simp_all [rightRaw, CoPsetRaw.isFinite]
  | node b l r IHl IHr =>
    intro H
    simp only [rightRaw, isFinite_node', Bool.and_eq_true] at H
    simp only [isFinite_node, Bool.and_eq_true]
    exact ⟨IHl H.1, IHr H.2⟩

/-- If `splitLeft X` is finite then so is `X`. -/
theorem splitLeft_finite_inv {X : CoPset} :
    isFinite (splitLeft X) → isFinite X := by
  cases X with
  | mk t _ => exact leftRaw_finite t

/-- If `splitRight X` is finite then so is `X`. -/
theorem splitRight_finite_inv {X : CoPset} :
    isFinite (splitRight X) → isFinite X := by
  cases X with
  | mk t _ => exact rightRaw_finite t

/-- The two split halves are disjoint (raw, pointwise). -/
private theorem leftRaw_rightRaw_disjoint (t : CoPsetRaw) (p : Pos) :
    ¬ (CoPsetRaw.ElemOf p (leftRaw t) ∧ CoPsetRaw.ElemOf p (rightRaw t)) := by
  induction t generalizing p with
  | leaf b =>
    cases b
    · simp [leftRaw, rightRaw, CoPsetRaw.ElemOf]
    · cases p <;> simp [leftRaw, rightRaw, CoPsetRaw.ElemOf]
  | node b l r IHl IHr =>
    cases p
    case xH =>
      cases b <;>
        simp [leftRaw, rightRaw, elem_of_node, CoPsetRaw.ElemOf]
    case xO p' =>
      simp only [leftRaw, rightRaw, elem_of_node, CoPsetRaw.ElemOf]
      exact IHl p'
    case xI p' =>
      simp only [leftRaw, rightRaw, elem_of_node, CoPsetRaw.ElemOf]
      exact IHr p'

/-- The two split halves union to the original (raw, pointwise). -/
private theorem leftRaw_rightRaw_union (t : CoPsetRaw) (p : Pos) :
    (CoPsetRaw.ElemOf p (leftRaw t) || CoPsetRaw.ElemOf p (rightRaw t)) =
    CoPsetRaw.ElemOf p t := by
  induction t generalizing p with
  | leaf b =>
    cases b
    · simp [leftRaw, rightRaw, CoPsetRaw.ElemOf]
    · cases p <;> simp [leftRaw, rightRaw, CoPsetRaw.ElemOf]
  | node b l r IHl IHr =>
    cases p
    case xH =>
      cases b <;>
        simp [leftRaw, rightRaw, elem_of_node, CoPsetRaw.ElemOf]
    case xO p' =>
      simp only [leftRaw, rightRaw, elem_of_node, CoPsetRaw.ElemOf]
      exact IHl p'
    case xI p' =>
      simp only [leftRaw, rightRaw, elem_of_node, CoPsetRaw.ElemOf]
      exact IHr p'

/-- The two split halves are disjoint (CoPset). -/
theorem splitLeft_splitRight_disjoint (X : CoPset) :
    splitLeft X ∩ splitRight X = (∅ : CoPset) := by
  ext p
  refine ⟨fun h => ?_, fun h => absurd h mem_empty⟩
  rcases X with ⟨t, _⟩
  have hd := leftRaw_rightRaw_disjoint t p
  rcases in_inter.mp h with ⟨h1, h2⟩
  exact False.elim (hd ⟨h1, h2⟩)

/-- The two split halves union to the original (CoPset). -/
theorem splitLeft_splitRight_union (X : CoPset) :
    splitLeft X ∪ splitRight X = X := by
  ext p
  rcases X with ⟨t, _⟩
  constructor
  · intro h
    rcases in_union.mp h with hl | hr
    · have hu := leftRaw_rightRaw_union t p
      show CoPsetRaw.ElemOf p t = true
      have hl' : CoPsetRaw.ElemOf p (leftRaw t) = true := hl
      rw [hl'] at hu
      simp at hu
      exact hu
    · have hu := leftRaw_rightRaw_union t p
      show CoPsetRaw.ElemOf p t = true
      have hr' : CoPsetRaw.ElemOf p (rightRaw t) = true := hr
      rw [hr'] at hu
      simp at hu
      exact hu
  · intro h
    have hu := leftRaw_rightRaw_union t p
    have ht : CoPsetRaw.ElemOf p t = true := h
    rw [← hu] at ht
    rw [Bool.or_eq_true] at ht
    rcases ht with hl | hr
    · exact in_union.mpr (.inl hl)
    · exact in_union.mpr (.inr hr)

/-- Splitting an infinite `CoPset` produces two disjoint infinite halves. -/
theorem split_infinite {X : CoPset} (hinf : setInfinite X) :
    ∃ X1 X2 : CoPset, X = X1 ∪ X2 ∧ X1 ∩ X2 = (∅ : CoPset) ∧
      setInfinite X1 ∧ setInfinite X2 := by
  refine ⟨splitLeft X, splitRight X, (splitLeft_splitRight_union X).symm,
          splitLeft_splitRight_disjoint X, ?_, ?_⟩
  · rw [← not_isFinite_setInfinite] at hinf ⊢
    intro h; exact hinf (splitLeft_finite_inv h)
  · rw [← not_isFinite_setInfinite] at hinf ⊢
    intro h; exact hinf (splitRight_finite_inv h)

/-- Picking an element of an infinite set. -/
theorem pick_elem_of {X : CoPset} (hinf : setInfinite X) : pick X ∈ X := by
  apply mem_pick
  intro hempty
  rw [hempty] at hinf
  exact (not_finite_infinite.mpr hinf) empty_finite

/-- An infinite set minus a singleton is still infinite. -/
theorem difference_singleton_infinite {X : CoPset} (hinf : setInfinite X) (p : Pos) :
    setInfinite (X \ ({p} : CoPset)) :=
  difference_infinite hinf singleton_finite

/-- Membership in `CoPset` is decidable. -/
instance decidableMem (p : Pos) (X : CoPset) : Decidable (p ∈ X) :=
  -- `p ∈ X` reduces to `CoPsetRaw.ElemOf p X.tree = true`, which is decidable.
  inferInstanceAs (Decidable (CoPsetRaw.ElemOf p X.tree = true))

end CoPset

namespace CRIS

open Iris Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.Std.LawfulSet Iris.BI

variable {«Σ» : GRA}

/-! ## `own_admin`: the admin token

The admin token records a CoPset of free ghost names that haven't been
allocated yet. Every index in the GRA gets the corresponding `allocsAuth`
covering this CoPset. From `own_admin` we can pull a fresh `own γ a` and
shrink the admin set. -/

/-- Helper: form the admin element at a CoPset. -/
def adminAt («Σ» : GRA) (X : CoPset) : GRAUR «Σ» :=
  fun i => allocsAuth (GRA.RA «Σ» i) (· ∈ X)

@[rocq_alias own_admin_def]
def own_admin_def («Σ» : GRA) : iProp «Σ» :=
  iprop(∃ X : CoPset, ⌜setInfinite X⌝ ∗ UPred.ownM (adminAt «Σ» X))

@[rocq_alias own_admin_aux]
opaque own_admin_aux : Iris.Std.Seal (@own_admin_def) := ⟨@own_admin_def, rfl⟩

/-- The admin "knows about" a co-finite set of unallocated ghost names. -/
@[rocq_alias own_admin]
def own_admin («Σ» : GRA) : iProp «Σ» :=
  (@Iris.Std.«unseal» _ (@own_admin_def) own_admin_aux) «Σ»

@[rocq_alias own_admin_eq]
def own_admin_eq : @own_admin = @own_admin_def := by
  funext «Σ»
  change (@Iris.Std.«unseal» _ (@own_admin_def) own_admin_aux) «Σ» = own_admin_def «Σ»
  rw [Iris.Std.seal_eq own_admin_aux]

/-- The "ground truth" admin element: every index, every ghost name except
the reserved `base_γ`. -/
@[rocq_alias ir_own_admin]
def ir_own_admin («Σ» : GRA) : GRAUR «Σ» :=
  adminAt «Σ» (CoPset.full \ ({base_γ} : CoPset))

/-- Every `Own ir_own_admin` realizes the abstract `own_admin`. -/
@[rocq_alias make_own_admin]
theorem make_own_admin :
    Own (ir_own_admin «Σ») ⊢ own_admin «Σ» := by
  rw [own_admin_eq, Own_eq]
  unfold own_admin_def ir_own_admin Own_def
  iintro Hown
  iexists (CoPset.full \ ({base_γ} : CoPset))
  isplitl []
  · ipure_intro
    exact CoPset.difference_singleton_infinite CoPset.full_infinite base_γ
  · iexact Hown

/-! ### `adminAt` lemmas -/

theorem adminAt_lookup («Σ» : GRA) (X : CoPset) (i : gid «Σ») :
    adminAt «Σ» X i = allocsAuth (GRA.RA «Σ» i) (· ∈ X) := rfl

/-- Updating an admin from a larger to a smaller set is just a CMRA update,
since each `allocsAuth` shrinks pointwise (unused slots dropped). -/
theorem adminAt_update_subset («Σ» : GRA) (X X' : CoPset) (h : X' ⊆ X) :
    adminAt «Σ» X ~~>₀ adminAt «Σ» X' := by
  apply discreteFunUpdate
  intro i
  rw [adminAt_lookup, adminAt_lookup]
  apply discreteFunUpdate
  intro k
  by_cases hk : k ∈ X'
  · -- if k ∈ X' ⊆ X, both sides agree.
    have hkX : k ∈ X := h k hk
    have h1 : allocsAuth (GRA.RA «Σ» i) (· ∈ X) k =
              some (Csum.inl (Excl.excl ())) := by
      simp [allocsAuth, hkX]
    have h2 : allocsAuth (GRA.RA «Σ» i) (· ∈ X') k =
              some (Csum.inl (Excl.excl ())) := by
      simp [allocsAuth, hk]
    rw [h1, h2]; exact Update.id
  · -- if k ∉ X', target is none.
    have h2 : allocsAuth (GRA.RA «Σ» i) (· ∈ X') k = none := by
      simp [allocsAuth, hk]
    rw [h2]
    by_cases hkX : k ∈ X
    · have h1 : allocsAuth (GRA.RA «Σ» i) (· ∈ X) k =
                some (Csum.inl (Excl.excl ())) := by
        simp [allocsAuth, hkX]
      rw [h1]
      exact Update.included (Discrete.CMRA.unit_least _)
    · have h1 : allocsAuth (GRA.RA «Σ» i) (· ∈ X) k = none := by
        simp [allocsAuth, hkX]
      rw [h1]; exact Update.id

/-- Subset of a difference: `X \ {γ} ⊆ X`. -/
private theorem diff_singleton_subset (X : CoPset) (γ : Pos) :
    (X \ ({γ} : CoPset)) ⊆ X := by
  intro k hk
  exact (CoPset.in_diff.mp hk).1

/-- The key allocation step: at the chosen index, `allocsAuth` shrinks plus a
new fragment appears. -/
theorem adminAt_allocate {A : Type _} [CMRA A] [iA : inG A «Σ»]
    {a : A} (hwf : ✓ a) (X : CoPset) {γ : GName}
    (hγ : γ ∈ X) :
    adminAt «Σ» X ~~>₀ adminAt «Σ» (X \ ({γ} : CoPset)) •
        iRes_singleton («Σ» := «Σ») γ a := by
  apply discreteFunUpdate
  intro i
  by_cases hi : iA.inG_id = i
  · subst hi
    -- At i = inG_id: allocsAuth(X) ~~>₀ allocsAuth(X\{γ}) • allocsFrag γ (cast a)
    show adminAt «Σ» X iA.inG_id ~~>₀
         (adminAt «Σ» (X \ ({γ} : CoPset)) iA.inG_id •
          iRes_singleton («Σ» := «Σ») γ a iA.inG_id)
    rw [iRes_singleton_apply_self γ a, adminAt_lookup, adminAt_lookup]
    apply allocsAuth_alloc
    · exact (iRes_cast_valid a).mpr hwf
    · intro k hk
      exact (CoPset.in_diff.mp hk).1
    · refine ⟨hγ, ?_⟩
      intro hk
      exact (CoPset.in_diff.mp hk).2 (CoPset.in_singleton.mpr rfl)
  · -- At i ≠ inG_id: allocsAuth(X) ~~>₀ allocsAuth(X\{γ}) • unit
    show adminAt «Σ» X i ~~>₀
         (adminAt «Σ» (X \ ({γ} : CoPset)) i •
          iRes_singleton («Σ» := «Σ») γ a i)
    rw [iRes_singleton_apply_ne hi]
    rw [Discrete.CMRA.unit_right_id]
    rw [adminAt_lookup, adminAt_lookup]
    apply discreteFunUpdate
    intro k
    by_cases hk : k ∈ (X \ ({γ} : CoPset))
    · have hkX : k ∈ X := (CoPset.in_diff.mp hk).1
      have h1 : allocsAuth (GRA.RA «Σ» i) (· ∈ X) k =
                some (Csum.inl (Excl.excl ())) := by
        simp [allocsAuth, hkX]
      have h2 : allocsAuth (GRA.RA «Σ» i) (· ∈ (X \ ({γ} : CoPset))) k =
                some (Csum.inl (Excl.excl ())) := by
        simp [allocsAuth, hk]
      rw [h1, h2]; exact Update.id
    · have h2 : allocsAuth (GRA.RA «Σ» i) (· ∈ (X \ ({γ} : CoPset))) k = none := by
        simp [allocsAuth, hk]
      rw [h2]
      by_cases hkX : k ∈ X
      · have h1 : allocsAuth (GRA.RA «Σ» i) (· ∈ X) k =
                  some (Csum.inl (Excl.excl ())) := by
          simp [allocsAuth, hkX]
        rw [h1]
        exact Update.included (Discrete.CMRA.unit_least _)
      · have h1 : allocsAuth (GRA.RA «Σ» i) (· ∈ X) k = none := by
          simp [allocsAuth, hkX]
        rw [h1]; exact Update.id

/-! ### `own_admin_alloc_gen` and `own_admin_split` -/

/-- From `own_admin` we can pull a fresh `own γ a` and shrink the admin set. -/
@[rocq_alias own_admin_alloc_gen]
theorem own_admin_alloc_gen {A : Type _} [CMRA A] [iA : inG A «Σ»] {a : A}
    (hwf : ✓ a) :
    own_admin «Σ» ⊢ |==> (own_admin «Σ» ∗ ∃ γ : GName, own γ a) := by
  rw [own_admin_eq]
  unfold own_admin_def
  iintro Hadm
  icases Hadm as (X) Hbody
  icases Hbody with ⟨HI, Hadmin⟩
  ipure HI
  have Hupd : (UPred.ownM (adminAt «Σ» X) : iProp «Σ») ⊢
                |==> iprop(UPred.ownM (adminAt «Σ» (X \ ({CoPset.pick X} : CoPset)))
                            ∗ UPred.ownM
                              (iRes_singleton («Σ» := «Σ») (CoPset.pick X) a)) := by
    have h := UPred.bupd_ownM_update (adminAt «Σ» X)
        (adminAt «Σ» (X \ ({CoPset.pick X} : CoPset)) •
          iRes_singleton («Σ» := «Σ») (CoPset.pick X) a)
        (adminAt_allocate hwf X (CoPset.pick_elem_of HI))
    rw [UPred.ownM_op] at h
    exact h
  imod Hupd $$ Hadmin with ⟨Hadmin, Hown⟩
  imodintro
  isplitl [Hadmin]
  · iexists (X \ ({CoPset.pick X} : CoPset))
    isplitl []
    · ipure_intro; exact CoPset.difference_singleton_infinite HI (CoPset.pick X)
    · iexact Hadmin
  · rw [own_eq]
    unfold own_def
    iexists (CoPset.pick X)
    iexact Hown

/-- The admin token can be split. -/
@[rocq_alias own_admin_split]
theorem own_admin_split :
    own_admin «Σ» ⊢ own_admin «Σ» ∗ own_admin «Σ» := by
  rw [own_admin_eq]
  unfold own_admin_def
  iintro Hadm
  icases Hadm as (X) Hbody
  icases Hbody with ⟨HI, Hadmin⟩
  ipure HI
  obtain ⟨X1, X2, hUnion, hDisj, hInf1, hInf2⟩ := CoPset.split_infinite HI
  have hAdmEq : adminAt «Σ» X = adminAt «Σ» X1 • adminAt «Σ» X2 := by
    funext i
    show allocsAuth (GRA.RA «Σ» i) (· ∈ X) =
         allocsAuth (GRA.RA «Σ» i) (· ∈ X1) • allocsAuth (GRA.RA «Σ» i) (· ∈ X2)
    apply allocsAuth_split_2
    · intro k
      constructor
      · intro hkX
        rw [hUnion] at hkX
        rcases CoPset.in_union.mp hkX with hk1 | hk2
        · exact .inl hk1
        · exact .inr hk2
      · intro h
        rcases h with hk1 | hk2
        · rw [hUnion]; exact CoPset.in_union.mpr (.inl hk1)
        · rw [hUnion]; exact CoPset.in_union.mpr (.inr hk2)
    · intro k ⟨hk1, hk2⟩
      have : k ∈ X1 ∩ X2 := CoPset.in_inter.mpr ⟨hk1, hk2⟩
      rw [hDisj] at this
      exact CoPset.mem_empty this
  ieval (rewrite [hAdmEq]) in Hadmin
  icases Hadmin with ⟨Hadmin1, Hadmin2⟩
  isplitl [Hadmin1]
  · iexists X1
    isplitl []
    · ipure_intro; exact hInf1
    · iexact Hadmin1
  · iexists X2
    isplitl []
    · ipure_intro; exact hInf2
    · iexact Hadmin2

/-! ## `own_bupd`: a lightweight bupd with `own_admin` baked in

This is the modality used in CRIS to write allocation lemmas.  The
notation `o=>` introduces this modality, and `o==∗` is the wand form. -/

/-- The CRIS-specific basic update modality, baked with `own_admin`. -/
@[rocq_alias own_bupd]
def own_bupd (P : iProp «Σ») : iProp «Σ» :=
  iprop(own_admin «Σ» ==∗ own_admin «Σ» ∗ P)

@[rocq_alias own_bupd_intro]
theorem own_bupd_intro (P : iProp «Σ») : P ⊢ own_bupd P := by
  unfold own_bupd
  iintro HP
  iintro Hadm
  imodintro
  isplitl [Hadm]
  · iexact Hadm
  · iexact HP

@[rocq_alias own_bupd_mono]
theorem own_bupd_mono {P Q : iProp «Σ»} (HPQ : P ⊢ Q) :
    own_bupd P ⊢ own_bupd Q := by
  unfold own_bupd
  iintro Hupd
  iintro Hadm
  imod Hupd $$ Hadm with ⟨Hadm, HP⟩
  imodintro
  isplitl [Hadm]
  · iexact Hadm
  · iapply HPQ; iexact HP

@[rocq_alias own_bupd_trans]
theorem own_bupd_trans (P : iProp «Σ») :
    own_bupd (own_bupd P) ⊢ own_bupd P := by
  unfold own_bupd
  iintro Hupd
  iintro Hadm
  imod Hupd $$ Hadm with ⟨Hadm, Hupd2⟩
  iapply Hupd2
  iexact Hadm

@[rocq_alias own_bupd_frame_r]
theorem own_bupd_frame_r {P R : iProp «Σ»} :
    iprop(own_bupd P ∗ R) ⊢ own_bupd iprop(P ∗ R) := by
  unfold own_bupd
  iintro ⟨Hupd, HR⟩
  iintro Hadm
  imod Hupd $$ Hadm with ⟨Hadm, HP⟩
  imodintro
  isplitl [Hadm]
  · iexact Hadm
  · isplitl [HP]
    · iexact HP
    · iexact HR

@[rocq_alias uPred_bupd_mixin_own_bupd]
opaque uPred_bupd_mixin_own_bupd :
    Iris.BIUpdateMixin (iProp «Σ») (own_bupd («Σ» := «Σ»)) := {
  intro := own_bupd_intro _
  mono := own_bupd_mono
  trans := own_bupd_trans _
  frame_r := own_bupd_frame_r
}

/-- The alternative `BIUpdate` bundle is deliberately not registered as an
instance, matching the Rocq baseline. -/
@[rocq_alias uPred_bi_bupd_own, reducible]
def uPred_bi_bupd_own : Iris.BIUpdate (iProp «Σ») :=
  Iris.BIUpdate.ofMixin (own_bupd («Σ» := «Σ»)) uPred_bupd_mixin_own_bupd

@[rocq_alias own_bupd_unseal]
theorem own_bupd_unseal :
    @Iris.BUpd.bupd (iProp «Σ») uPred_bi_bupd_own.toBUpd =
      own_bupd («Σ» := «Σ») := rfl

/-! ### Notations: `o=>` and `o==∗` -/

scoped syntax "o=> " term:40 : term
scoped syntax:25 term:26 " o==∗ " term:25 : term

scoped macro_rules
  | `(iprop(o=> $P)) => ``(own_bupd iprop($P))
  | `(iprop($P o==∗ $Q)) => ``(iprop($P -∗ o=> iprop($Q)))

/-! ### `BIUpdate`-style mixin for `own_bupd`

We don't register an instance for `BIUpdate` — that would clash with the
standard `BIUpdate (iProp Σ)` for the regular `BUpd`.  Instead we keep
`own_bupd` as a separate definition with its own laws. -/

/-! ### `ElimModal` instance for `|==>` inside `own_bupd`

Coq baseline: `theories/iris_system/own.v: elim_modal_base_own`.
This lets `imod` (Coq: `iMod`) eliminate a regular `|==>` modality inside
an `own_bupd` goal: `□?p (|==> P) ∗ (P -∗ own_bupd Q) ⊢ own_bupd Q`.

The proof mirrors Coq:
1. Drop `□?p` via `intuitionisticallyIf_elim`.
2. Unfold `own_bupd` and `wand_intro` to bring `own_admin` into context.
3. Reassociate, frame the bupd, and chain via `BIUpdate.mono ∘ BIUpdate.trans`.
4. Apply the wand twice (P then own_admin) via `wand_elim_left`. -/
@[rocq_alias elim_modal_base_own]
instance elim_modal_base_own (b : Bool) (P Q : iProp «Σ») :
    Iris.ProofMode.ElimModal True b io false (iprop(|==> P) : iProp «Σ») P
        (own_bupd Q) (own_bupd Q) where
  elim_modal _ :=
    (BI.sep_mono_left (P := iprop(□?b (|==> P))) (P' := iprop(|==> P))
        (Q := iprop((P : iProp «Σ») -∗ own_bupd Q))
        BI.intuitionisticallyIf_elim).trans <| by
      -- Goal: (|==> P) ∗ (P -∗ own_bupd Q) ⊢ own_bupd Q
      unfold own_bupd
      apply BI.wand_intro
      -- ((|==> P) ∗ (P -∗ own_admin -∗ |==> own_admin ∗ Q)) ∗ own_admin
      --   ⊢ |==> own_admin ∗ Q
      refine (BI.sep_assoc (P := iprop(|==> P))
                (Q := iprop(P -∗ own_admin «Σ» -∗ |==> (own_admin «Σ» ∗ Q)))
                (R := own_admin «Σ»)).mp.trans ?_
      refine (Iris.bupd_frame_right (P := P)
                (Q := iprop((P -∗ own_admin «Σ» -∗ |==> (own_admin «Σ» ∗ Q)) ∗
                            own_admin «Σ»))).trans ?_
      refine (BIUpdate.mono (P := iprop(P ∗ ((P -∗ own_admin «Σ» -∗ |==> (own_admin «Σ» ∗ Q))
                                              ∗ own_admin «Σ»)))
                            (Q := iprop(|==> (own_admin «Σ» ∗ Q))) ?_).trans BIUpdate.trans
      refine (BI.sep_assoc (P := P)
                (Q := iprop(P -∗ own_admin «Σ» -∗ |==> (own_admin «Σ» ∗ Q)))
                (R := own_admin «Σ»)).mpr.trans ?_
      refine (BI.sep_mono_left (P := iprop(P ∗ (P -∗ own_admin «Σ» -∗ |==> (own_admin «Σ» ∗ Q))))
                (P' := iprop(own_admin «Σ» -∗ |==> (own_admin «Σ» ∗ Q)))
                (Q := own_admin «Σ»)
                BI.wand_elim_right).trans ?_
      exact BI.wand_elim_left

/-- `ElimModal` instance for `own_bupd P` inside `own_bupd Q`: enables `imod`
    to compose `own_bupd`s.  Witnesses
    `□?p (own_bupd P) ∗ (P -∗ own_bupd Q) ⊢ own_bupd Q`. -/
@[rocq_alias elim_modal_own_bupd_own_bupd]
instance elim_modal_own_bupd_own_bupd (b : Bool) (P Q : iProp «Σ») :
    Iris.ProofMode.ElimModal True b io false (own_bupd P : iProp «Σ») P
        (own_bupd Q) (own_bupd Q) where
  elim_modal _ := by
    refine BIBase.Entails.trans
      (BI.sep_mono_left (P := iprop(□?b (own_bupd P))) (P' := iprop(own_bupd P))
        (Q := iprop((P : iProp «Σ») -∗ own_bupd Q))
        BI.intuitionisticallyIf_elim) ?_
    -- Goal: own_bupd P ∗ (P -∗ own_bupd Q) ⊢ own_bupd Q
    refine BIBase.Entails.trans
      (own_bupd_frame_r (P := P) (R := iprop((P : iProp «Σ») -∗ own_bupd Q))) ?_
    -- Goal: own_bupd (P ∗ (P -∗ own_bupd Q)) ⊢ own_bupd Q
    refine BIBase.Entails.trans
      (own_bupd_mono (P := iprop(P ∗ ((P : iProp «Σ») -∗ own_bupd Q)))
                     (Q := own_bupd Q) BI.wand_elim_right) ?_
    -- Goal: own_bupd (own_bupd Q) ⊢ own_bupd Q
    exact own_bupd_trans Q

@[rocq_alias cris.elim_acc_bupd]
instance elim_acc_own_bupd {X : Type _} (α β : X → iProp «Σ»)
    (mγ : X → Option (iProp «Σ»)) (Q : iProp «Σ») :
    Iris.ProofMode.ElimAcc (X := X) True (own_bupd («Σ» := «Σ»))
      (own_bupd («Σ» := «Σ»)) α β mγ
      (own_bupd («Σ» := «Σ») Q)
      (fun x => own_bupd («Σ» := «Σ») iprop(β x ∗
        ((mγ x).getD BI.emp -∗ own_bupd («Σ» := «Σ») Q))) where
  elim_acc := fun _ => by
    unfold Iris.ProofMode.accessor
    iintro Hinner Hacc
    imod Hacc with Hacc
    icases Hacc with ⟨%x, Hα, Hclose⟩
    ihave Hinnerx := Hinner $$ %x
    imod Hinnerx $$ Hα with ⟨Hβ, Hfin⟩
    imod Hclose $$ Hβ with Hγ
    iapply Hfin
    iexact Hγ

/-! ### Allocation lemmas using `o=>` -/

@[rocq_alias own_admin_alloc]
theorem own_admin_alloc : ⊢@{iProp «Σ»} own_bupd (own_admin «Σ») := by
  unfold own_bupd
  iintro Hadm
  imodintro
  iapply own_admin_split
  iexact Hadm

@[rocq_alias cris.own_alloc]
theorem own_alloc {A : Type _} [CMRA A] [iA : inG A «Σ»] {a : A}
    (hwf : ✓ a) : ⊢@{iProp «Σ»} own_bupd (∃ γ : GName, own γ a) := by
  unfold own_bupd
  iintro Hadm
  iapply own_admin_alloc_gen hwf
  iexact Hadm

/-! ### Soundness lemmas -/

/-- General soundness for `own_admin` over arbitrary propositions. -/
@[rocq_alias own_admin_soundness_gen]
theorem own_admin_soundness_gen {P : Prop}
    (h : (Own ((fun i : gid «Σ» =>
              allocsAuth (GRA.RA «Σ» i) (fun _ => True)) : GRAUR «Σ») : iProp «Σ») ⊢
         ⌜P⌝) : P := by
  apply UPred.ownM_pure_soundness (initial «Σ») P (initial_valid «Σ»)
  rw [Own_eq] at h
  unfold Own_def at h
  exact h

/-! ## Additional `own` lemmas -/

/-- Validity holds on the right of an ownership. -/
@[rocq_alias cris.own_valid_r]
theorem own_valid_r {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) (a : A) :
    (own γ a : iProp «Σ») ⊢ iprop(own γ a ∗ ⌜✓ a⌝) := by
  rw [own_eq]
  unfold own_def
  intro x Hv Hown
  rw [UPred.ownM_apply] at Hown
  show (UPred.sep (UPred.ownM (iRes_singleton γ a)) (UPred.pure _)).holds x
  rw [UPred.sep_apply]
  intro Hv'
  refine ⟨x, Discrete.CMRA.unit, ?_, ?_, ?_⟩
  · rw [Discrete.CMRA.unit_right_id]
  · show (UPred.ownM (iRes_singleton γ a)).holds x
    rw [UPred.ownM_apply]
    intro _
    exact Hown Hv'
  · change (UPred.pure (✓ a)).holds Discrete.CMRA.unit
    rw [UPred.pure_apply]
    intro _
    have hValid := own_valid γ a x Hv
    rw [own_eq] at hValid
    unfold own_def at hValid
    have hown : (UPred.ownM (iRes_singleton γ a)).holds x := by
      rw [UPred.ownM_apply]; exact Hown
    have hPure := hValid hown
    change (UPred.pure (✓ a)).holds x at hPure
    rw [UPred.pure_apply] at hPure
    exact hPure Hv'

/-- Validity holds on the left of an ownership. -/
@[rocq_alias cris.own_valid_l]
theorem own_valid_l {A : Type _} [CMRA A] [inG A «Σ»] (γ : GName) (a : A) :
    (own γ a : iProp «Σ») ⊢ iprop(⌜✓ a⌝ ∗ own γ a) := by
  rw [own_eq]
  unfold own_def
  intro x Hv Hown
  rw [UPred.ownM_apply] at Hown
  show (UPred.sep (UPred.pure _) (UPred.ownM (iRes_singleton γ a))).holds x
  rw [UPred.sep_apply]
  intro Hv'
  refine ⟨Discrete.CMRA.unit, x, ?_, ?_, ?_⟩
  · rw [Discrete.CMRA.unit_left_id]
  · change (UPred.pure (✓ a)).holds Discrete.CMRA.unit
    rw [UPred.pure_apply]
    intro _
    have hValid := own_valid γ a x Hv
    rw [own_eq] at hValid
    unfold own_def at hValid
    have hown : (UPred.ownM (iRes_singleton γ a)).holds x := by
      rw [UPred.ownM_apply]; exact Hown
    have hPure := hValid hown
    change (UPred.pure (✓ a)).holds x at hPure
    rw [UPred.pure_apply] at hPure
    exact hPure Hv'
  · show (UPred.ownM (iRes_singleton γ a)).holds x
    rw [UPred.ownM_apply]
    intro _; exact Hown Hv'

/-! ## Additional `Own` lemmas -/

/-- General completeness for Own. -/
@[rocq_alias Own_general_completeness]
theorem Own_general_completeness {a : GRAUR «Σ»} {P : iProp «Σ»}
    (HOLDS : P a) : (Own a : iProp «Σ») ⊢ P := by
  rw [Own_eq]
  unfold Own_def
  intro x Hv Hown
  rw [UPred.ownM_apply] at Hown
  rcases Hown Hv with ⟨z, hz⟩
  rw [hz]
  exact P.mono HOLDS ⟨z, rfl⟩

/-- A pointwise entailment principle: if every `Own res` proves it, the entailment holds. -/
@[rocq_alias entails_pointwise]
theorem entails_pointwise (P Q : iProp «Σ») :
    (∀ res : GRAUR «Σ», ✓ res →
      ((Own res : iProp «Σ») ⊢ P) → ((Own res : iProp «Σ») ⊢ Q)) →
    P ⊢ Q := by
  intro H res VALID HP
  exact Own_general_soundness VALID
    (H res VALID (Own_general_completeness HP))

/-! ## `own` distributes over big-ops

These mirror the Coq `iris.base_logic.lib.own` lemmas
`big_opL_own_1`/`big_opM_own_1` (one-directional, non-empty
not required because `iProp Σ` is BIAffine here so `own γ unit ⊢ emp`
holds trivially via `True`-collapse). -/

@[rocq_alias cris.big_opL_own_1]
theorem big_opL_own_1 {A : Type _} [UCMRA A] [inG A «Σ»] (γ : GName)
    {B : Type _} (f : Nat → B → A) (l : List B) :
    (own γ (Iris.Algebra.bigOpL Discrete.CMRA.op f l) : iProp «Σ») ⊢
      Iris.BI.bigSepL (fun k x => own γ (f k x)) l :=
  Iris.Discrete.Algebra.bigOpL_rel_hom
    (H := own_cmra_sep_entails_homomorphism γ) f l

@[rocq_alias cris.big_opM_own_1]
theorem big_opM_own_1 {A : Type _} [UCMRA A] [inG A «Σ»] (γ : GName)
    {K : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {B : Type _} (g : K → B → A) (m : Iris.Std.GMap K B) :
    (own γ (Iris.Algebra.bigOpM Discrete.CMRA.op g m) : iProp «Σ») ⊢
      Iris.BI.bigSepM (fun k x => own γ (g k x)) m :=
  Iris.Discrete.Algebra.bigOpL_rel_hom (H := own_cmra_sep_entails_homomorphism γ)
    (fun _ (kv : K × B) => g kv.1 kv.2) (Iris.Std.FiniteMap.toList m)

@[rocq_alias cris.big_opS_own_1]
theorem big_opS_own_1 {A : Type _} [UCMRA A] [inG A «Σ»] (γ : GName)
    {B : Type _} [Ord B] [Std.TransOrd B] [Std.LawfulEqOrd B]
    (g : B → A) (X : Iris.Std.GSet B) :
    (own γ (Iris.Algebra.bigOpS Discrete.CMRA.op g X) : iProp «Σ») ⊢
      Iris.BI.bigSepS (fun x => own γ (g x)) X :=
  Iris.Discrete.Algebra.bigOpL_rel_hom (H := own_cmra_sep_entails_homomorphism γ)
    (fun _ => g) (Iris.Std.FiniteSet.toList X)

@[rocq_alias cris.big_opMS_own_1]
theorem big_opMS_own_1 {A : Type _} [UCMRA A] [inG A «Σ»] (γ : GName)
    {B : Type _} [Ord B] [Std.TransOrd B] [Std.LawfulEqOrd B]
    (g : B → A) (X : Iris.Std.GMultiset B) :
    (own γ (Iris.Algebra.bigOpMS Discrete.CMRA.op g X) : iProp «Σ») ⊢
      Iris.BI.bigSepMS (fun x => own γ (g x)) X :=
  Iris.Discrete.Algebra.bigOpL_rel_hom (H := own_cmra_sep_entails_homomorphism γ)
    (fun _ => g) (Iris.Std.GMultiset.elements X)

/-! ## Projection of an `own` fragment from a global resource -/

@[rocq_alias cris.iRes_project]
def iRes_project {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) (x : GRAUR «Σ») : Option A :=
  match x i.inG_id γ with
  | some (Csum.inr a) => some (cast i.inG_prf a)
  | _ => none

/-- Setoid-free image of Rocq's local `NonExpansive (iRes_project γ)`
instance. -/
@[rocq_alias cris.iRes_project_ne]
theorem iRes_project_ne {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) (x1 x2 : GRAUR «Σ») (Hx : x1 = x2) :
    iRes_project (A := A) («Σ» := «Σ») γ x1 =
      iRes_project (A := A) («Σ» := «Σ») γ x2 := by
  cases Hx
  rfl

@[rocq_alias cris.iRes_project_singleton]
theorem iRes_project_singleton {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) (a : A) :
    iRes_project (A := A) («Σ» := «Σ») γ (iRes_singleton γ a) = some a := by
  unfold iRes_project
  rw [iRes_singleton_apply_self, allocsFrag_apply_self]
  unfold iRes_cast
  exact congrArg some (cast_cast i.inG_prf.symm i.inG_prf a)

@[rocq_alias cris.iRes_project_below]
theorem iRes_project_below {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) (z : GRAUR «Σ») (c : A)
    (Hc : iRes_project (A := A) («Σ» := «Σ») γ z = some c) :
    iRes_singleton γ c ≼ z := by
  unfold iRes_project at Hc
  cases Hγ : z i.inG_id γ with
  | none => simp [Hγ] at Hc
  | some r =>
      cases r with
      | inl e => simp [Hγ] at Hc
      | invalid => simp [Hγ] at Hc
      | inr a =>
          simp only [Hγ, Option.some.injEq] at Hc
          subst c
          let y : GRAUR «Σ» :=
            Discrete.discreteFunInsert i.inG_id
              (Discrete.discreteFunInsert γ none (z i.inG_id)) z
          refine ⟨y, ?_⟩
          funext j
          by_cases Hj : i.inG_id = j
          · subst j
            rw [discreteFunLookupOp, iRes_singleton_apply_self]
            unfold y
            rw [discreteFunLookupInsert]
            funext γ'
            by_cases Hγ' : γ = γ'
            · subst γ'
              rw [allocsUR_lookup_op, allocsFrag_apply_self,
                discreteFunLookupInsert, Hγ]
              have hcast : iRes_cast (cast i.inG_prf a) = a :=
                cast_cast i.inG_prf i.inG_prf.symm a
              rw [hcast]
              rfl
            · rw [allocsUR_lookup_op, allocsFrag_apply_ne _ Hγ',
                discreteFunLookupInsert_ne _ _ Hγ']
              rfl
          · rw [discreteFunLookupOp, iRes_singleton_apply_ne Hj]
            unfold y
            rw [discreteFunLookupInsert_ne _ _ Hj]
            exact Discrete.CMRA.unit_left_id.symm

@[rocq_alias iRes_singleton_included_project]
theorem iRes_singleton_included_project {A : Type _} [CMRA A]
    [i : inG A «Σ»] (γ : GName) (x : GRAUR «Σ») (a : A)
    (Hx : ✓ x) (Hin : iRes_singleton γ a ≼ x) :
    ∃ c, iRes_project (A := A) («Σ» := «Σ») γ x = some c ∧
      (some a : Option A) ≼ some c := by
  have Hin_i : iRes_singleton γ a i.inG_id ≼ x i.inG_id :=
    discreteFunIncludedSpec1 (iRes_singleton γ a) x i.inG_id Hin
  have Hin_γ : iRes_singleton γ a i.inG_id γ ≼ x i.inG_id γ :=
    discreteFunIncludedSpec1 (iRes_singleton γ a i.inG_id)
      (x i.inG_id) γ Hin_i
  rw [iRes_singleton_apply_self, allocsFrag_apply_self] at Hin_γ
  cases Hγ : x i.inG_id γ with
  | none =>
      rw [Hγ] at Hin_γ
      rcases Hin_γ with ⟨r, Hr⟩
      cases r <;> cases Hr
  | some r =>
      cases r with
      | inl e =>
          rw [Hγ] at Hin_γ
          have Hinc :
              (Csum.inr (iRes_cast a) : Csum (Excl Unit) (GRA.RA «Σ» i.inG_id)) ≼
                Csum.inl e := by
            rcases (Iris.Discrete.GMap.Some_included.mp Hin_γ) with Heq | Hinc
            · cases Heq
            · exact Hinc
          rcases Csum.included.mp Hinc with Hinvalid | Hinl | Hinr
          · cases Hinvalid
          · rcases Hinl with ⟨a1, a2, Ha1, _⟩
            cases Ha1
          · rcases Hinr with ⟨b1, b2, _, Hb2, _⟩
            cases Hb2
      | invalid =>
          have Hxγ := Hx i.inG_id γ
          rw [Hγ] at Hxγ
          exact Hxγ.elim
      | inr b =>
          rw [Hγ] at Hin_γ
          refine ⟨cast i.inG_prf b, ?_, ?_⟩
          · unfold iRes_project
            rw [Hγ]
          · rcases (Iris.Discrete.GMap.Some_included.mp Hin_γ) with Heq | HincC
            · apply Iris.Discrete.GMap.Some_included.mpr
              left
              have HeqB : iRes_cast a = b := Csum.inr.inj Heq
              rw [← HeqB]
              unfold iRes_cast
              exact (cast_cast i.inG_prf.symm i.inG_prf a).symm
            · apply Iris.Discrete.GMap.Some_included.mpr
              right
              have Hinc : iRes_cast a ≼ b :=
                (Csum.inr_included (α := Excl Unit)).mp HincC
              rcases Hinc with ⟨d, Hd⟩
              refine ⟨cast i.inG_prf d, ?_⟩
              rw [Hd]
              rw [cast_op_heq i.inG_prf i.inG_heq]
              have hcast : cast i.inG_prf (iRes_cast a) = a := by
                unfold iRes_cast
                exact cast_cast i.inG_prf.symm i.inG_prf a
              rw [hcast]

@[rocq_alias cris.own_forall]
theorem own_forall {A B : Type _} [CMRA A] [i : inG A «Σ»]
    [Inhabited B] (γ : GName) (f : B → A) :
    (iprop(∀ b, own γ (f b)) : iProp «Σ») ⊢
      iprop(∃ c, own γ c ∗
        ⌜∀ b, (some (f b) : Option A) ≼ some c⌝) := by
  intro x Hx Hown
  change (UPred.sForall (fun P : iProp «Σ» =>
    ∃ b, (own γ (f b) : iProp «Σ») = P)).holds x at Hown
  have Hown_b (b : B) : (own γ (f b) : iProp «Σ»).holds x :=
    Hown _ ⟨b, rfl⟩
  have Hin_b (b : B) : iRes_singleton γ (f b) ≼ x := by
    have Hown_b' := Hown_b b
    rw [own_eq] at Hown_b'
    unfold own_def at Hown_b'
    rw [UPred.ownM_apply] at Hown_b'
    exact Hown_b' Hx
  rcases iRes_singleton_included_project γ x (f default) Hx
      (Hin_b default) with ⟨c, Hc, _⟩
  change (UPred.sExists (fun P : iProp «Σ» =>
    ∃ c, UPred.sep (own γ c)
      (UPred.pure (∀ b, (some (f b) : Option A) ≼ some c)) = P)).holds x
  intro _
  refine ⟨UPred.sep (own γ c)
    (UPred.pure (∀ b, (some (f b) : Option A) ≼ some c)), ⟨c, rfl⟩, ?_⟩
  show (UPred.sep (own γ c) (UPred.pure _)).holds x
  rw [UPred.sep_apply]
  intro _
  rcases iRes_project_below γ x c Hc with ⟨y, Hy⟩
  refine ⟨iRes_singleton γ c, y, Hy, ?_, ?_⟩
  · rw [own_eq]
    unfold own_def
    rw [UPred.ownM_apply]
    intro _
    exact Discrete.CMRA.inc_refl _
  · rw [UPred.pure_apply]
    intro _ b
    rcases iRes_singleton_included_project γ x (f b) Hx (Hin_b b) with
      ⟨c', Hc', Hincl⟩
    rw [Hc] at Hc'
    cases Hc'
    exact Hincl

@[rocq_alias cris.own_forall_total]
theorem own_forall_total {A B : Type _} [CMRA A] [Discrete.CMRA.IsTotal A]
    [i : inG A «Σ»] [Inhabited B] (γ : GName) (f : B → A) :
    (iprop(∀ b, own γ (f b)) : iProp «Σ») ⊢
      iprop(∃ c, own γ c ∗ ⌜∀ b, f b ≼ c⌝) := by
  iintro Hown
  ihave Hres := own_forall γ f $$ Hown
  icases Hres with ⟨%c, Hown, %Hincl⟩
  iexists c
  isplitl [Hown]
  · iexact Hown
  · ipure_intro
    intro b
    exact Iris.Discrete.GMap.Some_included_total.mp (Hincl b)

@[rocq_alias cris.own_and]
theorem own_and {A : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) (a1 a2 : A) :
    (iprop(own γ a1 ∧ own γ a2) : iProp «Σ») ⊢
      iprop(∃ c, own γ c ∗
        ⌜(some a1 : Option A) ≼ some c ∧
          (some a2 : Option A) ≼ some c⌝) := by
  iintro Hown
  ihave Hforall : iprop(∀ (b : Bool),
      own γ (if b then a1 else a2)) $$ [Hown]
  · iintro %b
    cases b with
    | false =>
        simp only [Bool.false_eq_true, if_false]
        iapply (BI.and_elim_r (P := own γ a1) (Q := own γ a2)) $$ Hown
    | true =>
        simp only [if_true]
        iapply (BI.and_elim_l (P := own γ a1) (Q := own γ a2)) $$ Hown
  ihave Hres := own_forall γ (fun b : Bool => if b then a1 else a2) $$ Hforall
  icases Hres with ⟨%c, Hown, %Hincl⟩
  iexists c
  isplitl [Hown]
  · iexact Hown
  · ipure_intro
    exact ⟨Hincl true, Hincl false⟩

@[rocq_alias cris.own_and_total]
theorem own_and_total {A : Type _} [CMRA A] [Discrete.CMRA.IsTotal A]
    [i : inG A «Σ»] (γ : GName) (a1 a2 : A) :
    (iprop(own γ a1 ∧ own γ a2) : iProp «Σ») ⊢
      iprop(∃ c, own γ c ∗ ⌜a1 ≼ c ∧ a2 ≼ c⌝) := by
  iintro Hown
  ihave Hres := own_and γ a1 a2 $$ Hown
  icases Hres with ⟨%c, Hown, %Hincl⟩
  iexists c
  isplitl [Hown]
  · iexact Hown
  · ipure_intro
    exact ⟨Iris.Discrete.GMap.Some_included_total.mp Hincl.1,
      Iris.Discrete.GMap.Some_included_total.mp Hincl.2⟩

@[rocq_alias cris.own_forall_pred]
theorem own_forall_pred {A B : Type _} [CMRA A] [i : inG A «Σ»]
    (γ : GName) (φ : B → Prop) (f : B → A) :
    (∃ b, φ b) →
    (iprop(∀ b, ⌜φ b⌝ -∗ own γ (f b)) : iProp «Σ») ⊢
      iprop(∃ c, own γ c ∗
        ⌜∀ b, φ b → (some (f b) : Option A) ≼ some c⌝) := by
  rintro ⟨b0, pb0⟩
  letI : Inhabited {b // φ b} := ⟨⟨b0, pb0⟩⟩
  iintro Hown
  ihave Hown' : iprop(∀ (b : {b // φ b}),
      own γ (f b.1)) $$ [Hown]
  · iintro %b
    iapply Hown $$ %(b.1)
    ipure_intro
    exact b.2
  ihave Hres := own_forall γ (fun b : {b // φ b} => f b.1) $$ Hown'
  icases Hres with ⟨%c, Hown, %Hincl⟩
  iexists c
  isplitl [Hown]
  · iexact Hown
  · ipure_intro
    intro b pb
    exact Hincl ⟨b, pb⟩

@[rocq_alias cris.own_forall_pred_total]
theorem own_forall_pred_total {A B : Type _} [CMRA A] [Discrete.CMRA.IsTotal A]
    [i : inG A «Σ»] (γ : GName) (φ : B → Prop) (f : B → A) :
    (∃ b, φ b) →
    (iprop(∀ b, ⌜φ b⌝ -∗ own γ (f b)) : iProp «Σ») ⊢
      iprop(∃ c, own γ c ∗ ⌜∀ b, φ b → f b ≼ c⌝) := by
  intro Hinh
  iintro Hown
  ihave Hres := own_forall_pred γ φ f Hinh $$ Hown
  icases Hres with ⟨%c, Hown, %Hincl⟩
  iexists c
  isplitl [Hown]
  · iexact Hown
  · ipure_intro
    intro b Hb
    exact Iris.Discrete.GMap.Some_included_total.mp (Hincl b Hb)

@[rocq_alias cris.own_and_discrete_total]
theorem own_and_discrete_total {A : Type _} [CMRA A] [Discrete.CMRA.IsTotal A]
    [i : inG A «Σ»] (γ : GName) (a1 a2 c : A) :
    (∀ c', ✓ c' → a1 ≼ c' → a2 ≼ c' → c ≼ c') →
    (iprop(own γ a1 ∧ own γ a2) : iProp «Σ») ⊢ own γ c := by
  intro Hvalid
  iintro Hown
  ihave Hres := own_and_total γ a1 a2 $$ Hown
  icases Hres with ⟨%c', Hown, %Hincl⟩
  ihave %Hcvalid := own_valid γ c' $$ Hown
  iapply own_mono γ (Hvalid c' Hcvalid Hincl.1 Hincl.2)
  iexact Hown

@[rocq_alias cris.own_and_discrete_total_False]
theorem own_and_discrete_total_False {A : Type _} [CMRA A]
    [Discrete.CMRA.IsTotal A] [i : inG A «Σ»] (γ : GName) (a1 a2 : A) :
    (∀ c', ✓ c' → a1 ≼ c' → a2 ≼ c' → False) →
    (iprop(own γ a1 ∧ own γ a2) : iProp «Σ») ⊢ False := by
  intro Hvalid
  iintro Hown
  ihave Hres := own_and_total γ a1 a2 $$ Hown
  icases Hres with ⟨%c, Hown, %Hincl⟩
  ihave %Hcvalid := own_valid γ c $$ Hown
  ipure_intro
  exact Hvalid c Hcvalid Hincl.1 Hincl.2

/-! ## `own_bupd` soundness

The Coq baseline defines a `BiBUpd (iProp Σ)` instance based on `own_bupd`
(named `uPred_bi_bupd_own`) so that the standard BUpd notations and proof-mode
mixins can also be used at this alternative bupd.  In Lean, `BIUpdate` is a
typeclass and we already have a standard instance for the plain `bupd`; we
keep the four laws (`own_bupd_intro`, `own_bupd_mono`, `own_bupd_trans`,
`own_bupd_frame_r`) as standalone theorems matching the bundle Coq calls
`uPred_bupd_mixin_own_bupd`. -/

private theorem adminAt_full_eq_initial :
    adminAt «Σ» CoPset.full = initial «Σ» := by
  funext i
  show allocsAuth (GRA.RA «Σ» i) (· ∈ CoPset.full) =
       allocsAuth (GRA.RA «Σ» i) (fun _ => True)
  congr 1
  funext _
  exact propext ⟨fun _ => trivial, fun _ => CoPset.mem_full⟩

private theorem Own_initial_to_own_admin :
    (Own (initial «Σ») : iProp «Σ») ⊢ own_admin «Σ» := by
  rw [own_admin_eq]
  unfold own_admin_def
  iintro Hown
  iexists CoPset.full
  isplitl []
  · ipure_intro; exact CoPset.full_infinite
  · rw [adminAt_full_eq_initial]
    ieval (rewrite [Own_eq]; unfold Own_def) in Hown
    iexact Hown

/-- The "absolute" soundness for `own_bupd ⌜P⌝`: `(⊢ own_bupd ⌜P⌝) → P`.

Coq baseline: `theories/iris_system/own.v: own_admin_soundness`.

The Coq proof:
1. Reduce to `Own (initial Σ) ⊢ ⌜P⌝` via `own_admin_soundness_gen`.
2. Build `OA : own_admin` from `O : Own (initial Σ)`.
3. Apply `Hp` to `OA`: get `H : |==> own_admin ∗ ⌜P⌝`.
4. `iApply (bupd_plainly ⌜P⌝)`: change goal to `|==> ■ ⌜P⌝`.
5. `iMod H as [_ %HP]`: extract `HP : P`, leaving goal `■ ⌜P⌝`.
6. `iModIntro` and close.

The Lean port follows the same structure, using:
- `Own_initial_to_own_admin` for step 2.
- Direct wand application + `unit_left_id` for step 3.
- `BI.bupd_elim : (|==> P) ⊢ P` (when `[Plain P]`) for steps 4-6, since
  `Plain ⌜P⌝` is automatically derivable. -/
@[rocq_alias own_admin_soundness]
theorem own_admin_soundness {P : Prop}
    (Hp : ⊢@{iProp «Σ»} own_bupd iprop(⌜P⌝)) : P := by
  -- Step 1 (Coq: apply own_admin_soundness_gen).
  apply own_admin_soundness_gen
  -- Goal: Own (initial Σ) ⊢ ⌜P⌝.  Compose:
  --   Own (init Σ) ⊢ own_admin Σ                        (Own_initial_to_own_admin)
  --   own_admin Σ ⊢ |==> own_admin Σ ∗ ⌜P⌝              (from Hp via wand)
  --   |==> own_admin Σ ∗ ⌜P⌝ ⊢ |==> ⌜P⌝                 (sep_elim_right + bupd_mono)
  --   |==> ⌜P⌝ ⊢ ⌜P⌝                                    (BI.bupd_elim, since Plain ⌜P⌝)
  have step12 : (own_admin «Σ» : iProp «Σ») ⊢ iprop(|==> (own_admin «Σ» ∗ ⌜P⌝)) := by
    intro x Hv Hadm
    have hpu : (own_bupd (iprop(⌜P⌝)) : iProp «Σ»).holds Discrete.CMRA.unit :=
      Hp Discrete.CMRA.unit Discrete.CMRA.unit_valid (by
        change UPred.emp.holds (Discrete.CMRA.unit : GRAUR «Σ»)
        unfold UPred.emp
        rw [UPred.pure_apply]
        intro _
        trivial)
    -- own_bupd ⌜P⌝ at unit = (own_admin -∗ |==> own_admin ∗ ⌜P⌝) at unit.
    have hwand : (UPred.wand (own_admin «Σ»)
                   (UPred.bupd (UPred.sep (own_admin «Σ») (UPred.pure P)))).holds
                 (Discrete.CMRA.unit : GRAUR «Σ») := by
      have := hpu; unfold own_bupd at this; exact this
    rw [UPred.wand_apply] at hwand
    -- Apply the wand at frame x with own_admin.holds x.
    have hVxu : ✓ ((Discrete.CMRA.unit : GRAUR «Σ») • x) := by
      rw [show (Discrete.CMRA.unit : GRAUR «Σ») • x = x from Discrete.CMRA.unit_left_id]; exact Hv
    have hres := hwand x hVxu Hadm
    rw [show (Discrete.CMRA.unit : GRAUR «Σ») • x = x from Discrete.CMRA.unit_left_id] at hres
    exact hres
  have step3 : iprop(|==> (own_admin «Σ» ∗ ⌜P⌝) : iProp «Σ») ⊢ iprop(|==> ⌜P⌝) :=
    BIUpdate.mono BI.sep_elim_right
  -- Compose all four steps into a single chain.
  exact Own_initial_to_own_admin.trans (step12.trans (step3.trans CRIS.bupd_elim_plain))

/-! ## `Own` proof-mode instances -/

set_option synthInstance.checkSynthOrder false in
@[rocq_alias into_sep_Own, instance]
theorem into_sep_Own (a b1 b2 : GRAUR «Σ») [IsOp a b1 b2] :
    Iris.ProofMode.IntoSep (Own a : iProp «Σ») (Own b1) (Own b2) :=
  { into_sep := by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      exact BIBase.Entails.of_eq (Own_op b1 b2) }

set_option synthInstance.checkSynthOrder false in
@[rocq_alias into_and_Own, instance]
theorem into_and_Own (p : Bool) (a b1 b2 : GRAUR «Σ») [IsOp a b1 b2] :
    Iris.ProofMode.IntoAnd p (Own a : iProp «Σ») (Own b1) (Own b2) :=
  { into_and := BI.intuitionisticallyIf_mono <| by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      exact (BIBase.Entails.of_eq (Own_op b1 b2)).trans BI.sep_and }

set_option synthInstance.checkSynthOrder false in
@[rocq_alias from_sep_Own, instance]
theorem from_sep_Own (a b1 b2 : GRAUR «Σ») [IsOp a b1 b2] :
    Iris.ProofMode.FromSep (Own a : iProp «Σ») (Own b1) (Own b2) :=
  { from_sep := by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      exact BIBase.Entails.of_eq (Own_op b1 b2).symm }

set_option synthInstance.checkSynthOrder false in
@[rocq_alias combine_sep_as_Own, instance default - 10]
theorem combine_sep_as_Own (a b1 b2 : GRAUR «Σ») [h : Iris.IsOp .merge a b1 b2] :
    Iris.ProofMode.CombineSepAs (Own b1 : iProp «Σ») (Own b2) (Own a) :=
  { combine_sep_as := by
      rw [h.is_op]
      exact BIBase.Entails.of_eq (Own_op b1 b2).symm }

/-- `CombineSepGives` for `Own a ∗ Own b`: extracts `⌜✓ (a • b)⌝`.
    Mirrors Coq's `combine_sep_gives_Own`. -/
@[rocq_alias combine_sep_gives_Own]
instance combine_sep_gives_Own (b1 b2 : GRAUR «Σ») :
    Iris.ProofMode.CombineSepGives (Own b1 : iProp «Σ») (Own b2)
        iprop(⌜✓ (b1 • b2)⌝) where
  combine_sep_gives := by
    rw [show (iprop(Own b1 ∗ Own b2) : iProp «Σ») = Own (b1 • b2) from
      (Own_op b1 b2).symm]
    exact (Own_valid (b1 • b2)).trans
      (BI.persistently_intro (P := iprop(⌜✓ (b1 • b2)⌝)))

set_option synthInstance.checkSynthOrder false in
@[rocq_alias from_and_Own_persistent, instance]
theorem from_and_Own_persistent (a b1 b2 : GRAUR «Σ») [IsOp a b1 b2]
    [Hb : TCOr (CoreId b1) (CoreId b2)] :
    Iris.ProofMode.FromAnd (Own a : iProp «Σ») (Own b1) (Own b2) :=
  { from_and := by
      rw [IsOp.is_op (a := a) (b1 := b1) (b2 := b2)]
      have Hop : iprop(Own b1 ∗ Own b2 : iProp «Σ») ⊢ Own (b1 • b2) :=
        BIBase.Entails.of_eq (Own_op b1 b2).symm
      cases Hb with
      | l => exact BI.persistent_and_sep_mp.trans Hop
      | r => exact BI.persistent_and_sep_mp.trans Hop }

end CRIS
