/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Common.Events
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Function specifications (CRIS port)

Lean port of `theories/modules/FSpec.v`.  Defines function specifications
(`fspec`), a relational form (`fspec_rel`), and a number of standard
combinators (`fspec_trivial`, `fspec_bot`, `fspec_top`, `fbody`,
`fbody_trivial`, `fbody_ub`, `fbody_nb`, `fspec_simple`,
`fspec_simple_typ`, `fspec_virtual`, `fspec_virtual_typ`, `fspec_physical`,
`to_physical`, `fspec_flat`, `fspec_imply`, `add_fspec`, `fspec_winv`).

**Deferred:** the notations `[ x ; y ; .. ; z ]` and the `meta0`..`meta19`
indexing notations are deferred until the surrounding `cris_scope`
infrastructure is wired through Lean's notation system.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.ProofMode

/-! ## Function specifications -/

/-- Coq's `fspec`: a function specification consists of a metadata type
`meta`, a precondition relating the virtual and concrete arguments to a
proposition, and a postcondition relating the virtual and concrete
results to a proposition.

```coq
Record fspec `{Σ : GRA} : Type := fspec_mk {
  meta : Type;
  precond : meta → Any.t → Any.t → iProp Σ;
  postcond : meta → Any.t → Any.t → iProp Σ;
}.
```
-/
@[rocq_alias fspec]
structure fspec.{g, m} («Σ» : GRA.{g+1}) : Type (max (g+1) (m+1)) where
  /-- The metadata type. -/
  «meta» : Type m
  /-- Precondition relating virtual/concrete arguments. -/
  precond : «meta» → Any.t.{g} → Any.t.{g} → iProp «Σ»
  /-- Postcondition relating virtual/concrete results. -/
  postcond : «meta» → Any.t.{g} → Any.t.{g} → iProp «Σ»

@[rocq_alias fspec_mk]
abbrev fspec_mk {«Σ» : GRA.{g+1}} {«meta» : Type m}
    (precond : «meta» → Any.t.{g} → Any.t.{g} → iProp «Σ»)
    (postcond : «meta» → Any.t.{g} → Any.t.{g} → iProp «Σ») : fspec.{g, m} «Σ» :=
  { «meta» := «meta», precond := precond, postcond := postcond }

-- Coq: `Global Arguments precond : simpl never.`
-- In Lean we leave the projections at default reducibility; the analogous
-- effect (preventing `simp` from unfolding the projection) is achieved via
-- `simp only [...]` discipline at use sites.

/-- Relational form of `fspec`: a relation on (precondition, postcondition)
pairs.  This is more expressive than `fspec` because the relation can
quantify existentially over the metadata index.

```coq
Definition fspec_rel `{Σ : GRA} : Type :=
  (Any.t → Any.t → iProp Σ) → (Any.t → Any.t → iProp Σ) → Prop.
```
-/
@[rocq_alias fspec_rel]
def fspec_rel.{g} («Σ» : GRA.{g+1}) : Type (g+1) :=
  (Any.t.{g} → Any.t.{g} → iProp «Σ») →
    (Any.t.{g} → Any.t.{g} → iProp «Σ») → Prop

/-- A bundle wrapping an `fspec_rel` together with concrete pre/postcondition
witnesses related by the `fspec_rel`. -/
@[rocq_alias FSpec]
structure FSpec.{g} («Σ» : GRA.{g+1}) (fsp : fspec_rel.{g} «Σ») : Type (g+1) where
  /-- The concrete precondition. -/
  Precond : Any.t.{g} → Any.t.{g} → iProp «Σ»
  /-- The concrete postcondition. -/
  Postcond : Any.t.{g} → Any.t.{g} → iProp «Σ»
  /-- Witness that `fsp` relates the concrete pair. -/
  related : fsp Precond Postcond

@[rocq_alias FSpec_mk]
abbrev FSpec_mk {«Σ» : GRA.{g+1}} {fsp : fspec_rel.{g} «Σ»}
    (Precond Postcond : Any.t.{g} → Any.t.{g} → iProp «Σ»)
    (related : fsp Precond Postcond) : FSpec.{g} «Σ» fsp :=
  { Precond := Precond, Postcond := Postcond, related := related }

/-- Coq's `idx_to_rel`: the relation produced by an `I`-indexed family of
preconditions and postconditions.

```coq
Definition idx_to_rel {I A B} fP fQ := λ (P : A) (Q : B), ∃ x: I, P = fP x ∧ Q = fQ x.
```
-/
@[rocq_alias idx_to_rel]
def idx_to_rel {I A B : Type _} (fP : I → A) (fQ : I → B) (P : A) (Q : B) : Prop :=
  ∃ x : I, P = fP x ∧ Q = fQ x

section fspec

variable {«Σ» : GRA.{g+1}}

/-- Lift an `fspec` to its relational form by indexing over `meta`. -/
@[rocq_alias fspec_to_rel]
def fspec_to_rel (fsp : fspec.{g} «Σ») : fspec_rel.{g} «Σ» :=
  idx_to_rel fsp.precond fsp.postcond

/-- Coercion `fspec → fspec_rel`. -/
instance : CoeHead (fspec.{g} «Σ») (fspec_rel.{g} «Σ») where
  coe fsp := fspec_to_rel fsp

/-- Optional `fspec_rel`: no spec attached. -/
@[rocq_alias fsp_none]
def fsp_none : Option (fspec_rel.{g} «Σ») := none

/-- Optional `fspec_rel`: a spec is attached. -/
@[rocq_alias fsp_some]
def fsp_some (fsp : fspec_rel.{g} «Σ») : Option (fspec_rel.{g} «Σ») := some fsp

/-- The `fspec_rel` derived from `fspec` is satisfied by the `precond`/`postcond`
pair at any meta index `x`.

```coq
Lemma fspec_to_rel_satisfy (fsp : fspec) x :
  fspec_to_rel fsp (fsp.(precond) x) (fsp.(postcond) x).
Proof. by eexists. Qed.
```
-/
@[rocq_alias fspec_to_rel_satisfy]
theorem fspec_to_rel_satisfy (fsp : fspec.{g} «Σ») (x : fsp.«meta») :
    fspec_to_rel fsp (fsp.precond x) (fsp.postcond x) := by
  refine ⟨x, ?_, ?_⟩ <;> rfl

/-- The trivial spec: pre/postconditions are `varg = arg`/`vret = ret`.

```coq
Definition fspec_trivial : fspec :=
  @fspec_mk _ unit
    (λ _ varg arg, ⌜varg = arg⌝%I)
    (λ _ vret ret, ⌜vret = ret⌝%I).
```
-/
@[rocq_alias fspec_trivial]
def fspec_trivial : fspec.{g, g} «Σ» :=
  fspec_mk («meta» := PUnit)
    (fun _ varg arg => iprop(⌜varg = arg⌝))
    (fun _ vret ret => iprop(⌜vret = ret⌝))

/-- The bottom spec (strongest): precondition `True`, postcondition `False`.

```coq
Definition fspec_bot : fspec :=
  @fspec_mk _ unit
    (λ _ varg arg, True%I)
    (λ _ vret ret, False%I).
```
-/
@[rocq_alias fspec_bot]
def fspec_bot : fspec.{g, g} «Σ» :=
  fspec_mk («meta» := PUnit)
    (fun _ _ _ => iprop(True))
    (fun _ _ _ => iprop(False))

/-- The top spec (weakest): no realisable precondition.

```coq
Definition fspec_top : fspec :=
  @fspec_mk _ False
    (λ _ varg arg, False%I)
    (λ _ vret ret, True%I).
```
-/
@[rocq_alias fspec_top]
def fspec_top : fspec.{g, g} «Σ» :=
  fspec_mk («meta» := PEmpty.{g+1})
    (fun _ _ _ => iprop(False))
    (fun _ _ _ => iprop(True))

end fspec

section fbody

/-- Function bodies over the CRIS event signature.

```coq
Definition fbody `{Σ : GRA} : Type := Any.t → itree crisE Any.t.
```
-/
@[rocq_alias fbody]
abbrev fbody.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  Any.t.{g} → Citree.{g} (crisE.{g} «Σ») Any.t.{g}

variable {«Σ» : GRA.{g+1}}

@[rocq_alias fbody_trivial]
def fbody_trivial {«Σ» : GRA.{g+1}} : fbody.{g} «Σ» :=
  fun _ =>
    trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
      Any.t.{g} (coreE.Choose Any.t.{g})

@[rocq_alias fbody_ub]
def fbody_ub {«Σ» : GRA.{g+1}} : fbody.{g} «Σ» :=
  fun _ => triggerUB (E := crisE.{g} «Σ») (A := Any.t.{g})

@[rocq_alias fbody_nb]
def fbody_nb {«Σ» : GRA.{g+1}} : fbody.{g} «Σ» :=
  fun _ => triggerNB (E := crisE.{g} «Σ») (A := Any.t.{g})

end fbody

section fspec

variable {«Σ» : GRA.{g+1}}

/-- Convenience constructor: a spec built from a pure pair of unary
predicates on virtual values.

```coq
Definition fspec_simple {X} (PQ : X → (Any.t → iProp Σ) * (Any.t → iProp Σ)) : fspec :=
  fspec_mk
    (λ x varg arg, ⌜varg = arg⌝ ∗ (PQ x).1 varg)%I
    (λ x vret ret, ⌜vret = ret⌝ ∗ (PQ x).2 vret)%I.
```
-/
@[rocq_alias fspec_simple]
def fspec_simple {X : Type m}
    (PQ : X → (Any.t.{g} → iProp «Σ») × (Any.t.{g} → iProp «Σ»)) :
    fspec.{g,m} «Σ» :=
  fspec_mk («meta» := X)
    (fun x varg arg => iprop(⌜varg = arg⌝ ∗ (PQ x).1 varg))
    (fun x vret ret => iprop(⌜vret = ret⌝ ∗ (PQ x).2 vret))

end fspec

/-! ## fspec_simple_typ

`fntyp_t` is imported from `CRIS.Common.Events`, matching the Coq dependency on
`Events.v`. -/

section fspec_typ

variable {«Σ» : GRA.{g+1}}

/-- A typed variant of `fspec_simple` that requires both arguments and
results to be `↑`-encoded values of the typed function signature.

```coq
Definition fspec_simple_typ {A R} (ft: fntyp_t A R) {X}
    (PQ : X → (A → iProp Σ) * (R → iProp Σ)) : fspec :=
  fspec_simple (λ x, (λ a, ∃ v, ⌜a = v↑⌝ ∗ (PQ x).1 v,
                      λ r, ∃ v, ⌜r = v↑⌝ ∗ (PQ x).2 v))%I.
```
-/
@[rocq_alias fspec_simple_typ]
def fspec_simple_typ {A R : Type g} (_ft : fntyp_t A R)
    {X : Type m}
    (PQ : X → (A → iProp «Σ») × (R → iProp «Σ»)) : fspec.{g,m} «Σ» :=
  fspec_simple (X := X) (fun x =>
    ((fun a => iprop(∃ v : A, ⌜a = (v↑)⌝ ∗ (PQ x).1 v)),
     (fun r => iprop(∃ v : R, ⌜r = (v↑)⌝ ∗ (PQ x).2 v))))

/-- Virtual-spec constructor: pre/postconditions over virtual-encoded
values, related to concrete `Any.t` arguments via `↑`.

```coq
Definition fspec_virtual
    {M VA VR : Type}
    (DPQ : M → (VA → Any.t → iProp Σ) * (VR → Any.t → iProp Σ)) :=
  fspec_mk
    (λ x varg arg, (∃ (va : VA), ⌜varg = va↑⌝ ∗ (DPQ x).1 va arg)%I)
    (λ x vret ret, (∃ (vr : VR), ⌜vret = vr↑⌝ ∗ (DPQ x).2 vr ret)%I).
```
-/
@[rocq_alias fspec_virtual]
def fspec_virtual {M : Type m} {VA VR : Type g}
    (DPQ : M → (VA → Any.t.{g} → iProp «Σ») × (VR → Any.t.{g} → iProp «Σ»)) :
    fspec.{g,m} «Σ» :=
  fspec_mk («meta» := M)
    (fun x varg arg => iprop(∃ va : VA, ⌜varg = (va↑)⌝ ∗ (DPQ x).1 va arg))
    (fun x vret ret => iprop(∃ vr : VR, ⌜vret = (vr↑)⌝ ∗ (DPQ x).2 vr ret))

/-- Typed virtual-spec constructor: pre/postconditions decompose both
the virtual side (typed) and the concrete side (also typed).

```coq
Definition fspec_virtual_typ {A R} (ft: fntyp_t A R)
    {M VA VR : Type}
    (DPQ : M → (VA → A → iProp Σ) * (VR → R → iProp Σ)) :=
    fspec_mk
    (λ x varg arg, (∃ (va : VA) pa, ⌜varg = va↑ ∧ arg = pa↑⌝ ∗ (DPQ x).1 va pa)%I)
    (λ x vret ret, (∃ (vr : VR) pr, ⌜vret = vr↑ ∧ ret = pr↑⌝ ∗ (DPQ x).2 vr pr)%I).
```
-/
@[rocq_alias fspec_virtual_typ]
def fspec_virtual_typ {A R : Type g} (_ft : fntyp_t A R)
    {M : Type m} {VA VR : Type g}
    (DPQ : M → (VA → A → iProp «Σ») × (VR → R → iProp «Σ»)) : fspec.{g,m} «Σ» :=
  fspec_mk («meta» := M)
    (fun x varg arg =>
      iprop(∃ va : VA, ∃ pa : A, ⌜varg = (va↑) ∧ arg = (pa↑)⌝ ∗ (DPQ x).1 va pa))
    (fun x vret ret =>
      iprop(∃ vr : VR, ∃ pr : R, ⌜vret = (vr↑) ∧ ret = (pr↑)⌝ ∗ (DPQ x).2 vr pr))

/-- A spec is *physical* if both pre/postconditions force the virtual and
concrete arguments/results to coincide.

```coq
Definition fspec_physical (fsp : fspec) : Prop :=
  (∀ x va a, fsp.(precond) x va a ⊢ ⌜va = a⌝%I) ∧
  (∀ x vr r, fsp.(postcond) x vr r ⊢ ⌜vr = r⌝%I).
```
-/
@[rocq_alias fspec_physical]
def fspec_physical (fsp : fspec.{g} «Σ») : Prop :=
  (∀ x va a, fsp.precond x va a ⊢ iprop(⌜va = a⌝)) ∧
  (∀ x vr r, fsp.postcond x vr r ⊢ iprop(⌜vr = r⌝))

/-- Relational version of `fspec_physical`.

```coq
Definition fspec_rel_physical (fsp : fspec_rel) : Prop :=
  ∀ P Q, fsp P Q →
    (∀ varg arg, P varg arg ⊢ ⌜varg = arg⌝) ∧ (∀ vret ret, Q vret ret ⊢ ⌜vret = ret⌝).
```
-/
@[rocq_alias fspec_rel_physical]
def fspec_rel_physical (fsp : fspec_rel.{g} «Σ») : Prop :=
  ∀ P Q, fsp P Q →
    (∀ varg arg, P varg arg ⊢ iprop(⌜varg = arg⌝)) ∧
    (∀ vret ret, Q vret ret ⊢ iprop(⌜vret = ret⌝))

/-- Force a spec to be physical by adding `va = a` / `vr = r` to the
pre/postconditions.

```coq
Definition to_physical (fsp : fspec) : fspec :=
  fspec_mk (λ x va a, ⌜va=a⌝ ∗ fsp.(precond) x va a)%I
           (λ x vr r, ⌜vr=r⌝ ∗ fsp.(postcond) x vr r)%I.
```
-/
@[rocq_alias to_physical]
def to_physical (fsp : fspec.{g} «Σ») : fspec.{g} «Σ» :=
  fspec_mk («meta» := fsp.«meta»)
    (fun x va a => iprop(⌜va = a⌝ ∗ fsp.precond x va a))
    (fun x vr r => iprop(⌜vr = r⌝ ∗ fsp.postcond x vr r))

end fspec_typ

section fspec_flat_imply

variable {«Σ» : GRA.{g+1}}

/-- Flatten an optional `fspec_rel`: use the trivial spec if no spec is given.

```coq
Definition fspec_flat (fspo : option fspec_rel) : fspec_rel :=
  or_else fspo fspec_trivial.
```
-/
@[rocq_alias fspec_flat]
def fspec_flat (fspo : Option (fspec_rel.{g} «Σ»)) : fspec_rel.{g} «Σ» :=
  or_else fspo (fspec_to_rel fspec_trivial)

/-- `fspec_imply fsp0 fsp1` says that `fsp0` is a strictly stronger spec
than `fsp1` (in the consequence-rule sense).

```coq
Definition fspec_imply (fsp0 fsp1 : fspec_rel) : iProp Σ :=
  ∀ P1 Q1, ⌜fsp1 P1 Q1⌝ →
    ∀ varg arg, P1 varg arg o==∗
      ∃ P0 Q0, ⌜fsp0 P0 Q0⌝ ∧ P0 varg arg ∗ ∀ vret ret, Q0 vret ret o==∗ Q1 vret ret.
```
-/
@[rocq_alias fspec_imply]
def fspec_imply (fsp0 fsp1 : fspec_rel.{g} «Σ») : iProp «Σ» :=
  iprop(∀ (P1 Q1 : Any.t.{g} → Any.t.{g} → iProp «Σ»),
    ⌜fsp1 P1 Q1⌝ →
      ∀ varg arg, P1 varg arg o==∗
        ∃ P0 Q0 : Any.t.{g} → Any.t.{g} → iProp «Σ»,
          ⌜fsp0 P0 Q0⌝ ∧
            P0 varg arg ∗ ∀ vret ret, Q0 vret ret o==∗ Q1 vret ret)

/-- `fspec_bot` is stronger than every spec.

```coq
Lemma fspec_bot_strongest fsp : ⊢ fspec_imply fspec_bot fsp.
Proof.
  iIntros (P1 Q1) "PQ1 %varg %arg P1"; iExists _, _; iModIntro; iSplit; first (iExists tt; ss).
  iSplit; first done; iIntros (??) "[]".
Qed.
```
-/
@[rocq_alias fspec_bot_strongest]
theorem fspec_bot_strongest (fsp : fspec_rel.{g} «Σ») :
    ⊢ fspec_imply (fspec_to_rel fspec_bot) fsp := by
  unfold fspec_imply
  iintro %P1
  iintro %Q1
  iintro %_hRel
  iintro %varg
  iintro %arg
  iintro _HP1
  iapply own_bupd_intro
  iexists (fun _ _ => iprop(True))
  iexists (fun _ _ => iprop(False))
  isplit
  · ipure_intro
    show fspec_to_rel fspec_bot _ _
    refine ⟨PUnit.unit, ?_, ?_⟩ <;> rfl
  ·
    isplit
    · ipure_intro; trivial
    · iintro %vret
      iintro %ret
      iintro HQ
      icases HQ with %h
      exact h.elim

/-- `fspec_top` is weaker than every spec.

```coq
Lemma fspec_top_weakest fsp : ⊢ fspec_imply fsp fspec_top.
Proof. by iIntros (??) "[% %]". Qed.
```
-/
@[rocq_alias fspec_top_weakest]
theorem fspec_top_weakest (fsp : fspec_rel.{g} «Σ») :
    ⊢ fspec_imply fsp (fspec_to_rel fspec_top) := by
  unfold fspec_imply
  iintro %P1
  iintro %Q1
  iintro %hRel
  obtain ⟨x, _, _⟩ := hRel
  exact x.elim

/-- Reflexivity of `fspec_imply`.

```coq
Lemma fspec_imply_refl fsp : ⊢ fspec_imply fsp fsp.
Proof using. iIntros (??) "% % % P"; iExists _, _; iModIntro; iSplit; eauto with iFrame. Qed.
```
-/
@[rocq_alias fspec_imply_refl]
theorem fspec_imply_refl (fsp : fspec_rel.{g} «Σ») :
    ⊢ fspec_imply fsp fsp := by
  unfold fspec_imply
  iintro %P1
  iintro %Q1
  iintro %hRel
  iintro %varg
  iintro %arg
  iintro HP
  iapply own_bupd_intro
  iexists P1
  iexists Q1
  isplit
  · ipure_intro; exact hRel
  · isplitl [HP]
    · iexact HP
    · iintro %vret
      iintro %ret
      iintro HQ
      iapply own_bupd_intro
      iexact HQ

/-- Disjoint-union of two specs.

```coq
Definition add_fspec (sp1 sp2: fspec) : fspec := {|
  meta := (meta sp1) + (meta sp2);
  precond := λ m, match m with inl m => precond sp1 m | inr m => precond sp2 m end;
  postcond := λ m, match m with inl m => postcond sp1 m | inr m => postcond sp2 m end
|}.
```
-/
@[rocq_alias add_fspec]
def add_fspec (sp1 sp2 : fspec.{g} «Σ») : fspec.{g} «Σ» where
  «meta» := sp1.«meta» ⊕ sp2.«meta»
  precond := fun m =>
    match m with
    | .inl m => sp1.precond m
    | .inr m => sp2.precond m
  postcond := fun m =>
    match m with
    | .inl m => sp1.postcond m
    | .inr m => sp2.postcond m

end fspec_flat_imply

/-! ## fspec_winv

```coq
Definition fspec_winv `{!crisG Γ Σ α β τ _S _I} (E : coPset) (fsp : fspec) : fspec :=
  fspec_mk
    (λ x varg arg, winv (E, E) ∗ precond fsp x varg arg)%I
    (λ x vret ret, winv (E, E) ∗ postcond fsp x vret ret)%I.
```
-/
@[rocq_alias fspec_winv]
noncomputable def fspec_winv {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [iG : invGS Γ «Σ» α]
    (E : CoPset) (fsp : fspec.{g} «Σ») : fspec.{g} «Σ» :=
  fspec_mk («meta» := fsp.«meta»)
    (fun x varg arg => iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (iG := iG) (E, E) ∗ fsp.precond x varg arg))
    (fun x vret ret => iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (iG := iG) (E, E) ∗ fsp.postcond x vret ret))

end CRIS
