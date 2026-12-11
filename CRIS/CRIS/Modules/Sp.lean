/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.Fn
public import CRIS.Modules.FSpec
public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.PartialMap
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Specification map (CRIS port)

Lean port of `theories/modules/Sp.v`.  Provides a finite map from function
names to relational specs, packaged with a Boolean flag.

```coq
Definition specmap `{Σ: GRA} : Type := (gmap fname fspec_rel) * bool.
```

The Boolean flag is used downstream to record whether the spec map is
"closed" (cancellation-related); the order on `specmap` is the
component-wise order on the underlying gmap × bool. -/

namespace CRIS

open Iris Iris.Discrete BI Iris.Std

/-! ## specmap -/

/-- Coq's `specmap`: a map from `fname` to `fspec_rel`, paired with a
Boolean flag.  Its universe follows the universe of the underlying `GRA`. -/
@[reducible, rocq_alias specmap]
def specmap.{g} («Σ» : GRA.{g+1}) : Type (g+1) :=
  GMap fname (fspec_rel.{g} «Σ») × Bool

/-! ## fn_has_spec_in

Coq:
```coq
Variant fn_has_spec_in `{Σ : GRA} (sp : specmap) (f : string) (fsp : fspec) : Prop :=
| fn_has_spec_in_intro fsp2
    (SPEC: sp.1 !! funid f = fsp_some fsp2)
    (WEAK : ⊢ fspec_imply fsp2 fsp).
```
-/

/-- A function name has a spec entry in `sp` that's stronger than `fsp`. -/
@[rocq_alias fn_has_spec_in]
inductive fn_has_spec_in {«Σ» : GRA.{g+1}} (sp : specmap.{g} «Σ») (f : String)
    (fsp : fspec.{g} «Σ») : Prop where
  | fn_has_spec_in_intro (fsp2 : fspec_rel.{g} «Σ»)
      (SPEC : Iris.Std.PartialMap.get? sp.1 (fname.funid f) = fsp_some fsp2)
      (WEAK : ⊢ fspec_imply fsp2 (fspec_to_rel fsp))

/-! ## gmap_to_specmap coercion

Coq:
```coq
Definition gmap_to_specmap `{Σ: GRA} (m : gmap fname fspec_rel) : specmap := (m, false).
#[warnings="-uniform-inheritance"]
Coercion gmap_to_specmap : gmap >-> specmap.
```
-/

/-- Coercion from a plain gmap to a specmap (with `false` Boolean tag). -/
@[rocq_alias gmap_to_specmap]
def gmap_to_specmap {«Σ» : GRA.{g+1}} (m : GMap fname (fspec_rel.{g} «Σ»)) :
    specmap.{g} «Σ» :=
  (m, false)

instance instCoeGMapSpecmap {«Σ» : GRA.{g+1}} :
    CoeHead (GMap fname (fspec_rel.{g} «Σ»)) (specmap.{g} «Σ») where
  coe := gmap_to_specmap

/-! ## Set-like instances on specmap -/

/-- The empty specmap: empty gmap with `false` flag.

```coq
Global Instance specmap_empty `{Σ: GRA} : Empty specmap := (∅, false).
```
-/
@[rocq_alias specmap_empty]
instance specmap_empty («Σ» : GRA.{g+1}) : EmptyCollection (specmap.{g} «Σ») where
  emptyCollection := (∅, false)

/-- Union of two specmaps: union the gmaps, OR the flags.

```coq
Global Instance specmap_union `{Σ: GRA} : Union specmap :=
  λ sp sp', (sp.1 ∪ sp'.1, sp.2 || sp'.2).
```
-/
@[rocq_alias specmap_union]
instance specmap_union («Σ» : GRA.{g+1}) : Union (specmap.{g} «Σ») where
  union sp sp' := (sp.1 ∪ sp'.1, sp.2 || sp'.2)

/-- Subset relation on specmaps: `sp ⊆ sp'` iff the gmap is a submap and
the boolean implication holds.

```coq
Global Instance specmap_subseteq `{Σ: GRA} : SubsetEq specmap :=
  λ sp sp', sp.1 ⊆ sp'.1 ∧ (sp.2 → sp'.2).
```
-/
@[rocq_alias specmap_subseteq]
instance specmap_subseteq («Σ» : GRA.{g+1}) : HasSubset (specmap.{g} «Σ») where
  Subset sp sp' := sp.1 ⊆ sp'.1 ∧ (sp.2 = true → sp'.2 = true)

/-- Reflexivity of the specmap subset.

```coq
Global Instance specmap_subseteq_reflexive `{Σ: GRA} : Reflexive (specmap_subseteq).
Proof. intros []. split; et. Qed.
```
-/
@[rocq_alias specmap_subseteq_reflexive]
theorem specmap_subseteq_reflexive («Σ» : GRA.{g+1}) :
    ∀ sp : specmap.{g} «Σ», sp ⊆ sp := by
  intro sp
  obtain ⟨_, _⟩ := sp
  refine ⟨?_, ?_⟩
  · intro _ _ h; exact h
  · intro h; exact h

/-- Transitivity of the specmap subset.

```coq
Global Instance specmap_subseteq_transitive `{Σ: GRA} : Transitive (specmap_subseteq).
Proof. intros [] [] [] [] []. ss. split; et. etrans; et. Qed.
```
-/
@[rocq_alias specmap_subseteq_transitive]
theorem specmap_subseteq_transitive («Σ» : GRA.{g+1}) :
    ∀ sp1 sp2 sp3 : specmap.{g} «Σ», sp1 ⊆ sp2 → sp2 ⊆ sp3 → sp1 ⊆ sp3 := by
  intro _ _ _ h12 h23
  obtain ⟨h1, h2⟩ := h12
  obtain ⟨h3, h4⟩ := h23
  refine ⟨?_, ?_⟩
  · intro k v hk; exact h3 k v (h1 k v hk)
  · intro h; exact h4 (h2 h)

end CRIS
