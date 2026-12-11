/-
Copyright (c) 2026 Iris-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Agree
public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Csum
public import CRIS.IrisCompat.Algebra.Excl
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.LeibnizSet
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.Lib.SAT
public import CRIS.IrisSystem.Algebra.Functions
public import CRIS.IrisSystem.Algebra.ULift
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.BaseLogic.UPred
public import CRIS.IrisSystem.BaseLogic.Bi
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.Precise
public import CRIS.IrisSystem.SProp
public import CRIS.IrisSystem.Lib.Allocs
public import Iris.BI
public import Iris.BI.BigOp
public import Iris.BI.Updates
public import Iris.ProofMode
public import Iris.Std.CoPset
public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.Mapset
public import Iris.Std.Namespaces
public import Iris.Std.Positives
meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS
open Iris Iris.Discrete Iris.Std BI Iris.Discrete.CMRA

/-! ## Local instance: `Decidable (p ∈ X)` for `X : CoPset` -/

instance coPsetDecMem (X : CoPset) (p : Pos) : Decidable (p ∈ X) := by
  show Decidable (p ∈ X.tree)
  show Decidable (CoPsetRaw.ElemOf p X.tree = true)
  infer_instance

noncomputable section

/-!
# Invariants (CRIS-style, setoid-free)

Ports `theories/iris_system/invariants.v`.

The Coq fork's invariants are built over the CRIS-specific
**level-stratified syntactic propositions** `GTerm.t α n` (defined in
`sProp.v` via the `GAT` typeclass system) together with a semantic
interpretation `⟦p⟧ : iProp Σ`.  This is what allows invariants to be
"impredicative-looking" in a non-step-indexed setting: an invariant at
level `n` stores a `GTerm.t α n` whose value can only mention resources
at level `< n`, breaking the obvious self-reference.

The Coq baseline parameterises the section by `α : GAT.t` (the GAT
carrying the syntactic propositions) and obtains the semantic
interpretation as a `GATIntp.t (iProp Σ) α` typeclass instance, so
`⟦p⟧` desugars to `GTermSem.t n p`.  This Lean port mirrors that:

* `α : GAT.t.{0}` — the GAT carrying syntactic propositions.
  `GTerm.t α n` is the family of level-`n` propositions.
* `[β : GATIntp.t (iProp Σ) α]` — the semantic interpretation,
  with `GTermSem.t (β := β) n p` as the canonical evaluator (the
  Lean analogue of Coq's `⟦p⟧`).

This file ports the resource-level structure of `invariants.v`
(`InvSetRA`, `OwnIRA`, `OwnERA`, `invGpreS`/`invGS`, `ownI`, `ownD`,
`ownE`, `ownIReserve`, `wsatAuth`) plus the full `wsat`/`inv`/`fupd`
chain.  See `PORT-STATUS.md` for the per-lemma status.
-/

variable {«Σ» : GRA}

/-- The discrete OFE carrier used by invariant agreement at level `n`.
Lean's `Agree` only needs the carrier type here, so the Leibniz OFE wrapper
from Rocq is represented by the definitionally equal `GTerm.t` carrier. -/
@[rocq_alias SynO]
abbrev SynO.{u} (α : GAT.t.{u}) (n : Nat) : Type u := GTerm.t α n

/-! ## Underlying resource algebras

The CRIS Coq fork defines:
```coq
Definition InvSetRA n : ucmra :=
  allocsUR positive (@prodR (optionUR (exclR unit)) (agreeR (SynO n))).
Definition ownIRA : ucmra := discrete_funUR InvSetRA.
Definition ownERA : ucmra := coPset_disjUR.
```

The "stratified" carrier `SynO n = GTerm.t α n` is here a parameter.
-/

/-- The "invariant slot" carrier value at level `n`.

In CRIS this is a pair `(option (Excl unit), Agree (GTerm.t α n))`:
the first component tracks "ownership of the slot" (Excl unit means the
invariant body is currently being held by a fiber) and the second
component records the agreed-upon proposition. -/
@[rocq_alias InvSetRAPayload]
abbrev InvSetRAPayload.{u} (α : GAT.t.{u}) (n : Nat) : Type u :=
  Option (Excl Unit) × Discrete.Agree (SynO α n)

/-- The level-`n` invariant resource algebra. -/
@[rocq_alias InvSetRA]
abbrev InvSetRA.{u} (α : GAT.t.{u}) (n : Nat) : Type u :=
  AllocsUR Pos (InvSetRAPayload α n)

/-- The full invariant resource algebra: a discrete function over levels. -/
@[rocq_alias ownIRA]
abbrev OwnIRA.{u} (α : GAT.t.{u}) : Type u :=
  (n : Nat) → InvSetRA α n

/-- The "enabled namespaces" resource algebra: disjoint-union `coPset`,
universe-lifted via `ULift.{u, 0}` so it can occupy a slot of an
arbitrary-universe `Σ : GRA.{u}`.  This matches the documented
universe-propagation strategy in `PORT-STATUS.md` (Coq's `ownERA :=
coPset_disjUR` is at `Type 0`; in Lean we lift it to fit `GRA.{u}`).

The `ULift` wrapper is a thin one-field constructor — `(⟨E⟩ : OwnERA.{u})`
wraps a `DisjointLeibnizSet CoPset` value, and `.down` unwraps. -/
@[rocq_alias ownERA]
abbrev OwnERA.{u} : Type u :=
  ULift.{u, 0} (DisjointLeibnizSet CoPset)

namespace OwnERA

/-- Smart constructor for an `OwnERA.{u}` valid token.  Mirrors
`DisjointLeibnizSet.valid E` at universe `u`. -/
@[reducible]
def valid.{u} (E : CoPset) : OwnERA.{u} := ⟨DisjointLeibnizSet.valid E⟩

/-- Lifted `disj_op_union`: under disjointness, the lifted union equals
the lifted op. -/
theorem disj_op_union.{u} {X Y : CoPset} (Hdisj : X ## Y) :
    (OwnERA.valid X : OwnERA.{u}) • OwnERA.valid Y = OwnERA.valid (X ∪ Y) := by
  show ULift.up (DisjointLeibnizSet.valid X • DisjointLeibnizSet.valid Y) = _
  rw [DisjointLeibnizSet.disj_op_union Hdisj]

/-- Lifted `valid_op_iff_disj`: validity at `OwnERA.{u}` is determined by
disjointness of the underlying coPsets. -/
theorem valid_op_iff_disj.{u} {X Y : CoPset} :
    ✓ ((OwnERA.valid X : OwnERA.{u}) • OwnERA.valid Y) ↔ X ## Y := by
  show ✓ (DisjointLeibnizSet.valid X • DisjointLeibnizSet.valid Y) ↔ _
  exact DisjointLeibnizSet.valid_op_iff_disj

end OwnERA

instance (α : GAT.t.{u}) (n : Nat) : UCMRA (InvSetRA α n) := inferInstance
instance (α : GAT.t.{u}) : UCMRA (OwnIRA α) := inferInstance
instance : UCMRA OwnERA.{u} := inferInstance

/-! ## `invGpreS` / `invGS`

The CRIS Coq fork uses:
```coq
Class invGpreS := {
  #[local] invGpreS_E :: inG ownERA Γ;
  #[local] invGpreS_I :: inG ownIRA Σ;
}.

Class invGS := {
  invG : invGpreS;
  enabled_name : gname;
  invariant_name : gname;
}.
```

As in Coq, `ownERA` lives in the local `Γ : HRA` and is lifted to the
semantic `Σ : GRA` through `subHG Γ Σ`; `ownIRA` lives directly in `Σ`.
-/

/-- The "pre" form of the invariant ghost-state class: only declares the
    `inG` instances, without picking specific ghost names. -/
@[rocq_alias cris.invGpreS]
class invGpreS.{u} (Γ : HRA.{u}) («Σ» : GRA.{u}) (α : GAT.t.{u}) where
  invGpreS_E : inG OwnERA.{u} Γ.toGRA
  invGpreS_I : inG (OwnIRA α) «Σ»

/-- The full invariant ghost-state class: `invGpreS` plus chosen ghost
    names for the enabled-namespace token and the invariant bookkeeping. -/
@[rocq_alias invGS]
class invGS.{u} (Γ : outParam (HRA.{u})) («Σ» : GRA.{u}) (α : GAT.t.{u})
    extends invGpreS Γ «Σ» α where
  enabled_name : GName
  invariant_name : GName

/-! ## Pre-allocated GRA bundles for the invariant resources

The Coq fork uses:
```coq
Definition invΓ : HRA := #[ownERA].
Definition invΣ : GRA := #[ownIRA].

Global Instance subG_invGpreS : subG invΣ Σ → subG invΓ Γ → invGpreS.
Proof using. solve_inG. Defined.
```

We expose the Coq-baseline singleton bundles `invΣ : GRA` and `invΓ : HRA`
and provide `subG_invGpreS : subG invΣ Σ → subG invΓ Γ → invGpreS`. -/

/-- The pre-allocated GRA singleton holding `OwnIRA α` (the invariant
    bookkeeping side).  Mirrors Coq's `invΣ : GRA := #[ownIRA]`. -/
@[reducible, rocq_alias «invΣ»]
def «invΣ».{u} (α : GAT.t.{u}) : GRA.{u} where
  len := 1
  lookup _ := ⟨OwnIRA α, inferInstance⟩

/-- The pre-allocated HRA singleton holding `OwnERA.{u}` (the namespace-token
    side).  Mirrors Coq's `invΓ : HRA := #[ownERA]`. -/
@[reducible, rocq_alias invΓ]
def invΓ.{u} : HRA.{u} where
  len := 1
  lookup _ := ⟨OwnERA.{u}, inferInstance⟩

/-- GRA projection of `invΓ`, kept for compatibility with earlier Lean notes. -/
@[reducible]
def «invΣ_E».{u} : GRA.{u} := (invΓ.{u}).toGRA

/-- The standard `subG_invGpreS` instance lifting two `subG`s into
    `invGpreS`.  Coq:
    `subG_invGpreS : subG invΣ Σ → subG invΓ Γ → invGpreS`. -/
@[rocq_alias subG_invGpreS]
instance subG_invGpreS.{u} (Γ : HRA.{u}) («Σ» : GRA.{u}) (α : GAT.t.{u})
    [hI : subG («invΣ» α) «Σ»] [hE : subG (invΓ.{u}).toGRA Γ.toGRA] :
    invGpreS Γ «Σ» α where
  invGpreS_E := by
    obtain ⟨j, hd⟩ := hE.subG_in 0
    refine { inG_id := j, inG_prf := ?_, inG_heq := ?_ }
    · exact (congrArg DRA.RA hd).symm
    · have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
        intros d d' h; cases h; rfl
      exact (hcmra hd).symm
  invGpreS_I := by
    obtain ⟨j, hd⟩ := hI.subG_in 0
    refine { inG_id := j, inG_prf := ?_, inG_heq := ?_ }
    · exact (congrArg DRA.RA hd).symm
    · have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
        intros d d' h; cases h; rfl
      exact (hcmra hd).symm

/-! ## Resource-level invariant predicates -/

universe u

variable [α : GAT.t.{u}]

/-- The invariant carrier value: a singleton fragment at index `i`,
    storing only the agreed proposition (no exclusive token). -/
@[rocq_alias ownIR]
def ownIR {n : Nat} (i : Pos) (p : GTerm.t α n) : OwnIRA α :=
  fun n' =>
    if h : n = n' then
      h ▸ (allocsFrag i ((none, Agree.toAgree p) : InvSetRAPayload α n) :
        InvSetRA α n)
    else
      (Discrete.CMRA.unit : InvSetRA α n')

variable {Γ : HRA.{u}} {«Σ» : GRA.{u}} [hsub : subHG Γ «Σ»]
variable [iG : invGS Γ «Σ» α]

/-- Ownership of an invariant. -/
@[rocq_alias cris.ownI]
def ownI {n : Nat} (i : Pos) (p : GTerm.t α n) : iProp «Σ» :=
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  own («Σ» := «Σ») iG.invariant_name (ownIR i p)

/-- `ownIR i p` is core-id (the underlying agreement is core-id and
    everywhere else we have unit). -/
instance ownIR_coreId {n : Nat} (i : Pos) (p : GTerm.t α n) :
    Discrete.CMRA.CoreId (ownIR i p) where
  core_id := by
    show Discrete.CMRA.pcore (ownIR i p) = some (ownIR i p)
    show some (fun n' => Discrete.CMRA.core (ownIR i p n')) =
      some (ownIR i p)
    congr 1
    funext n'
    unfold ownIR
    by_cases h : n = n'
    · subst h
      have hCore : Discrete.CMRA.CoreId (allocsFrag i ((none, Agree.toAgree p) :
                    InvSetRAPayload α n) : InvSetRA α n) :=
        allocsFrag_core_id i _
      simp only [dite_eq_left rfl]
      exact Discrete.CMRA.coreId_iff_core_eq_self.mp hCore
    · simp only [dite_eq_right h]
      exact Iris.ORA.core_eq_self (x := (Discrete.CMRA.unit : InvSetRA α n'))

/-- `ownI i p` is persistent: `ownIR i p` is core-id, hence so is `own γ ...`. -/
@[rocq_alias cris.ownI_persistent]
instance ownI_persistent {n : Nat} (i : Pos) (p : GTerm.t α n) :
    Iris.BI.Persistent (ownI (iG := iG) i p) := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  unfold ownI
  exact own_core_persistent iG.invariant_name (ownIR i p)

/-- The "authority" reserving the namespaces in `X` at level `n`. -/
@[rocq_alias ownI_reserveR]
def ownIReserveR (n : Nat) (X : CoPset) : OwnIRA α :=
  fun n' =>
    if h : n = n' then
      h ▸ (allocsAuth (InvSetRAPayload α n) (fun i => i ∈ X) : InvSetRA α n)
    else
      (Discrete.CMRA.unit : InvSetRA α n')

/-- The reservation predicate: own the level-`n` authority covering `X`. -/
@[rocq_alias ownI_reserve]
def ownIReserve (n : Nat) (X : CoPset) : iProp «Σ» :=
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  own («Σ» := «Σ») iG.invariant_name (ownIReserveR n X)

/-- The "currently held" invariant token: an `Excl unit` paired with the
    agreed proposition. -/
@[rocq_alias ownDR]
def ownDR {n : Nat} (i : Pos) (p : GTerm.t α n) : OwnIRA α :=
  fun n' =>
    if h : n = n' then
      h ▸ (allocsFrag i ((some (Excl.excl ()), Agree.toAgree p) :
        InvSetRAPayload α n) : InvSetRA α n)
    else
      (Discrete.CMRA.unit : InvSetRA α n')

@[rocq_alias cris.ownD]
def ownD {n : Nat} (i : Pos) (p : GTerm.t α n) : iProp «Σ» :=
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  own («Σ» := «Σ») iG.invariant_name (ownDR i p)

/-- The "wsat authority" at base level `b`: at every level `n ≥ b`,
    reserve the namespaces in `X`. -/
@[rocq_alias wsat_authR]
def wsatAuthR (b : Nat) (X : CoPset) : OwnIRA α :=
  fun n => if n < b then (Discrete.CMRA.unit : InvSetRA α n)
           else (allocsAuth (InvSetRAPayload α n) (fun i => i ∈ X) :
             InvSetRA α n)

/-- The wsat-authority predicate. -/
@[rocq_alias wsat_auth]
def wsatAuth (b : Nat) (X : CoPset) : iProp «Σ» :=
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  own («Σ» := «Σ») iG.invariant_name (wsatAuthR b X)

/-- The enabled-namespace token. -/
@[rocq_alias cris.ownE]
def ownE (E : CoPset) : iProp «Σ» :=
  let _ : inG OwnERA Γ.toGRA := iG.toinvGpreS.invGpreS_E
  let _ : inG OwnERA «Σ» := in_subG_general Γ «Σ» (M := OwnERA)
  own («Σ» := «Σ») iG.enabled_name (OwnERA.valid E : OwnERA)

/-! ## Basic ownership lemmas -/

/-- `wsatAuthR n X` is always valid. -/
@[rocq_alias wsat_authR_valid]
theorem wsatAuthR_valid (b : Nat) (X : CoPset) :
    ✓ (wsatAuthR b X) := by
  intro n
  unfold wsatAuthR
  by_cases h : n < b
  · simp [h]
    exact Discrete.CMRA.unit_valid
  · simp [h]
    exact allocsAuth_valid (A := InvSetRAPayload α n) (fun i => i ∈ X)

/-- `ownE` distributes over disjoint union: when `E1 ## E2`,
    `ownE (E1 ∪ E2) ⊣⊢ ownE E1 ∗ ownE E2`. -/
@[rocq_alias cris.ownE_op]
theorem ownE_op (E1 E2 : CoPset) (Hdisj : E1 ## E2) :
    (ownE (E1 ∪ E2) : iProp «Σ») =
    UPred.sep (ownE E1) (ownE E2) := by
  unfold ownE
  let _ : inG OwnERA Γ.toGRA := iG.toinvGpreS.invGpreS_E
  let _ : inG OwnERA «Σ» := in_subG_general Γ «Σ» (M := OwnERA)
  rw [show (OwnERA.valid (E1 ∪ E2) : OwnERA) =
        OwnERA.valid E1 • OwnERA.valid E2 from
        (OwnERA.disj_op_union Hdisj).symm]
  exact own_op _ _ _

/-- Owning two `ownE` is only valid if the sets are disjoint. -/
@[rocq_alias ownE_exploit]
theorem ownE_exploit (E1 E2 : CoPset) :
    iprop(ownE E1 ∗ ownE E2 : iProp «Σ») ⊢ ⌜E1 ## E2⌝ := by
  let _ : inG OwnERA Γ.toGRA := iG.toinvGpreS.invGpreS_E
  let _ : inG OwnERA «Σ» := in_subG_general Γ «Σ» (M := OwnERA)
  have hown :
      iprop(ownE E1 ∗ ownE E2 : iProp «Σ») ⊢
        ⌜✓ ((OwnERA.valid E1 : OwnERA.{u}) •
          OwnERA.valid E2)⌝ :=
    own_valid_2 («Σ» := «Σ») (A := OwnERA.{u}) iG.enabled_name
      (OwnERA.valid E1) (OwnERA.valid E2)
  intro x Hv Hsep
  show (UPred.pure _).holds x
  rw [UPred.pure_apply]
  intro Hv'
  have h := hown x Hv Hsep
  change (UPred.pure _).holds x at h
  rw [UPred.pure_apply] at h
  exact (OwnERA.valid_op_iff_disj.{u}).mp (h Hv')

/-! ## More predicate-level lemmas -/

/-- `ownE` is monotone over inclusion: a larger set yields a smaller token plus
    a wand back to the larger one. -/
@[rocq_alias ownE_subset]
theorem ownE_subset (E1 E2 : CoPset) (Hsub : E1 ⊆ E2) :
    (ownE E2 : iProp «Σ») ⊢ ownE E1 ∗ (ownE E1 -∗ ownE E2) := by
  have hUnion : E1 ∪ (E2 \ E1) = E2 := Iris.Std.LawfulSet.subset_union_diff Hsub
  have hDisj : E1 ## (E2 \ E1) := Iris.Std.LawfulSet.disjoint_diff_right
  have hOpEq : (ownE E2 : iProp «Σ») =
               iprop(ownE E1 ∗ ownE (E2 \ E1)) := by
    show ownE E2 = UPred.sep (ownE E1) (ownE (E2 \ E1))
    rw [show (ownE E2 : iProp «Σ») = ownE (E1 ∪ (E2 \ E1)) by rw [hUnion]]
    exact ownE_op E1 (E2 \ E1) hDisj
  rw [hOpEq]
  iintro ⟨H1, H2⟩
  isplitl [H1]
  · iexact H1
  · iintro H1'
    isplitl [H1']
    · iexact H1'
    · iexact H2

/-- `ownD` implies `ownI` (with `ownD` retained, since `ownI`'s "agreed"
    component is core-id). -/
@[rocq_alias ownD_ownI]
theorem ownD_ownI {n : Nat} (i : Pos) (p : GTerm.t α n) :
    (ownD i p : iProp «Σ») ⊢ ownI i p ∗ ownD i p := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  -- Resource-level: `ownDR i p = ownIR i p • ownDR i p` because the agreement
  -- factor is core-idempotent (`Agree.idemp`) and the option-Excl factor has
  -- `none` as its left identity.
  have hEq :
      (ownDR i p : OwnIRA α) =
      (ownIR i p : OwnIRA α) • (ownDR i p : OwnIRA α) := by
    funext n'
    rw [Iris.Discrete.discreteFunLookupOp]
    unfold ownDR ownIR
    by_cases hn : n = n'
    · subst hn
      simp only [dite_eq_left rfl]
      show (allocsFrag i ((some (Excl.excl ()), Agree.toAgree p) :
              InvSetRAPayload α n) : InvSetRA α n) =
            (allocsFrag i ((none, Agree.toAgree p) : InvSetRAPayload α n) :
              InvSetRA α n) •
            (allocsFrag i ((some (Excl.excl ()), Agree.toAgree p) :
              InvSetRAPayload α n) : InvSetRA α n)
      rw [allocsFrag_op]
      show _ = allocsFrag i (
        (((none : Option (Excl Unit))) • (some (Excl.excl ()) : Option (Excl Unit)) ),
        ((Agree.toAgree p) • (Agree.toAgree p)))
      have hLeftId : (none : Option (Excl Unit)) • (some (Excl.excl ()) : Option (Excl Unit)) =
                     some (Excl.excl ()) := rfl
      rw [hLeftId, Iris.Discrete.Agree.agree_idemp]
    · simp only [dite_eq_right hn]
      exact Discrete.CMRA.unit_left_id.symm
  -- Goal: ownD ⊢ ownI ∗ ownD.
  -- Use the resource equality to rewrite ownD into ownI ∗ ownD.
  show (own iG.invariant_name (ownDR i p) : iProp «Σ») ⊢
       (own iG.invariant_name (ownIR i p)) ∗
       (own iG.invariant_name (ownDR i p))
  conv => lhs; rw [hEq]
  rw [own_op]

/-- `ownI_reserve` splits over a disjoint union. -/
@[rocq_alias ownI_reserve_split]
theorem ownI_reserve_split (X Y : CoPset) {n : Nat} (Hdisj : X ## Y) :
    (ownIReserve n (X ∪ Y) : iProp «Σ») =
    UPred.sep (ownIReserve n X) (ownIReserve n Y) := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  have hEq :
      (ownIReserveR n (X ∪ Y) : OwnIRA α) =
      (ownIReserveR n X : OwnIRA α) • (ownIReserveR n Y : OwnIRA α) := by
    funext n'
    rw [Iris.Discrete.discreteFunLookupOp]
    unfold ownIReserveR
    by_cases hn : n = n'
    · subst hn
      simp only [dite_eq_left rfl]
      apply allocsAuth_split_2
      · intro k
        constructor
        · intro hk
          rcases CoPset.in_union.mp hk with hkX | hkY
          · exact .inl hkX
          · exact .inr hkY
        · intro h
          rcases h with hkX | hkY
          · exact CoPset.in_union.mpr (.inl hkX)
          · exact CoPset.in_union.mpr (.inr hkY)
      · rintro k ⟨hkX, hkY⟩
        exact Hdisj k ⟨hkX, hkY⟩
    · simp only [dite_eq_right hn]
      rw [Discrete.CMRA.unit_right_id]
  unfold ownIReserve
  rw [hEq]
  exact own_op _ _ _

/-- The resource-level update underlying `ownI_reserve_pick`: pick a fresh
    name from `Y` and convert a level-`n` `ownI_reserve X` into a smaller
    `ownI_reserve` plus a fresh `ownD`. -/
theorem ownI_reserve_pickR (X Y : CoPset) {n : Nat} (p : GTerm.t α n)
    (Hinf : setInfinite Y) (Hsub : Y ⊆ X) :
    (ownIReserveR n X : OwnIRA α) ~~>₀
      (ownIReserveR n (X \ ({CoPset.pick Y} : CoPset)) : OwnIRA α) •
      (ownDR (CoPset.pick Y) p : OwnIRA α) := by
  have HpickY : CoPset.pick Y ∈ Y := by
    apply CoPset.mem_pick
    intro hYempty
    rw [hYempty] at Hinf
    have h := Hinf []
    obtain ⟨x, hx, _⟩ := h
    exact CoPset.mem_empty hx
  have HpickX : CoPset.pick Y ∈ X := Hsub _ HpickY
  apply Iris.Discrete.discreteFunUpdate
  intro n'
  rw [Iris.Discrete.discreteFunLookupOp]
  unfold ownIReserveR ownDR
  by_cases hn : n = n'
  · subst hn
    simp only [dite_eq_left rfl]
    show (allocsAuth (InvSetRAPayload α n) (· ∈ X) : InvSetRA α n) ~~>₀
          (allocsAuth (InvSetRAPayload α n) (· ∈ X \ ({CoPset.pick Y} : CoPset)) :
            InvSetRA α n) •
          (allocsFrag (CoPset.pick Y) (some (Excl.excl ()), Agree.toAgree p) :
            InvSetRA α n)
    apply allocsAuth_alloc
    · exact ⟨trivial, Iris.Agree.toAgree_valid⟩
    · intro k hk
      exact (CoPset.in_diff.mp hk).1
    · refine ⟨HpickX, ?_⟩
      intro hk
      exact (CoPset.in_diff.mp hk).2 (CoPset.in_singleton.mpr rfl)
  · simp only [dite_eq_right hn]
    rw [Discrete.CMRA.unit_right_id]
    exact Update.id

/-- `wsat_auth` splits over a disjoint union of namespace sets. -/
@[rocq_alias wsat_auth_split]
theorem wsat_auth_split (X Y : CoPset) (n : Nat) (Hdisj : X ## Y) :
    (wsatAuth n (X ∪ Y) : iProp «Σ») =
    iprop(wsatAuth n X ∗ wsatAuth n Y) := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  have hEq :
      (wsatAuthR n (X ∪ Y) : OwnIRA α) =
      (wsatAuthR n X : OwnIRA α) • (wsatAuthR n Y : OwnIRA α) := by
    funext n'
    rw [Iris.Discrete.discreteFunLookupOp]
    unfold wsatAuthR
    by_cases hn : n' < n
    · simp only [ite_eq_left hn]
      rw [Discrete.CMRA.unit_right_id]
    · simp only [ite_eq_right hn]
      apply allocsAuth_split_2
      · intro k
        constructor
        · intro hk
          rcases CoPset.in_union.mp hk with hkX | hkY
          · exact .inl hkX
          · exact .inr hkY
        · intro h
          rcases h with hkX | hkY
          · exact CoPset.in_union.mpr (.inl hkX)
          · exact CoPset.in_union.mpr (.inr hkY)
      · rintro k ⟨hkX, hkY⟩
        exact Hdisj k ⟨hkX, hkY⟩
  show wsatAuth n (X ∪ Y) = UPred.sep _ _
  unfold wsatAuth
  rw [hEq]
  exact own_op _ _ _

/-- `wsat_auth` merges into a union: by following the Coq proof that uses
    `X = (X ∖ Y) ∪ (X ∩ Y)` and `X ∪ Y = (X ∖ Y) ∪ Y`, both with
    disjoint splits.  The leftover `wsat_auth (X ∩ Y)` is discarded by
    affineness. -/
@[rocq_alias wsat_auth_merge]
theorem wsat_auth_merge (n : Nat) (X Y : CoPset) :
    iprop(wsatAuth n X ∗ wsatAuth n Y : iProp «Σ») ⊢
      wsatAuth n (X ∪ Y) := by
  -- Step 1: X = (X ∖ Y) ∪ (X ∩ Y), with disjoint parts.
  have hX_decomp : X = (X \ Y) ∪ (X ∩ Y) := by
    ext k; rw [CoPset.in_union, CoPset.in_diff, CoPset.in_inter]
    constructor
    · intro hk; by_cases hY : k ∈ Y
      · exact .inr ⟨hk, hY⟩
      · exact .inl ⟨hk, hY⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hXdiff_disj_inter : (X \ Y) ## (X ∩ Y) := by
    rintro k ⟨h1, h2⟩
    rw [CoPset.in_diff] at h1
    rw [CoPset.in_inter] at h2
    exact h1.2 h2.2
  -- Step 2: X ∪ Y = (X ∖ Y) ∪ Y, with disjoint parts.
  have hXuY_decomp : X ∪ Y = (X \ Y) ∪ Y := by
    ext k; rw [CoPset.in_union, CoPset.in_union, CoPset.in_diff]
    constructor
    · rintro (hkX | hkY)
      · by_cases hY : k ∈ Y
        · exact .inr hY
        · exact .inl ⟨hkX, hY⟩
      · exact .inr hkY
    · rintro (⟨hkX, _⟩ | hkY)
      · exact .inl hkX
      · exact .inr hkY
  have hXdiff_disj_Y : (X \ Y) ## Y := by
    rintro k ⟨h1, h2⟩
    rw [CoPset.in_diff] at h1
    exact h1.2 h2
  -- Now: rewrite LHS of the goal using hX_decomp and split.
  rw [show (wsatAuth n X : iProp «Σ») = wsatAuth n ((X \ Y) ∪ (X ∩ Y))
        by rw [← hX_decomp]]
  rw [wsat_auth_split (X \ Y) (X ∩ Y) n hXdiff_disj_inter]
  -- Rewrite RHS using hXuY_decomp.
  rw [show (wsatAuth n (X ∪ Y) : iProp «Σ») = wsatAuth n ((X \ Y) ∪ Y)
        by rw [← hXuY_decomp]]
  rw [wsat_auth_split (X \ Y) Y n hXdiff_disj_Y]
  iintro ⟨⟨W1, _W2⟩, W⟩
  isplitl [W1]
  · iexact W1
  · iexact W

/-! ## Resource-level updates for `wsat_auth` -/

/-- Step from `wsat_authR n X` to `wsat_authR (S n) X • ownI_reserveR n X`. -/
@[rocq_alias wsat_authR_S]
theorem wsatAuthR_S (n : Nat) (X : CoPset) :
    (wsatAuthR n X : OwnIRA α) ~~>₀
    (wsatAuthR (n + 1) X : OwnIRA α) • (ownIReserveR n X : OwnIRA α) := by
  apply Iris.Discrete.discreteFunUpdate
  intro n'
  rw [Iris.Discrete.discreteFunLookupOp]
  unfold wsatAuthR ownIReserveR
  by_cases hLT : n' < n + 1
  · by_cases hLT' : n' < n
    · simp only [ite_eq_left hLT, ite_eq_left hLT']
      have hNe : ¬ (n = n') := by omega
      simp only [dite_eq_right hNe]
      rw [Discrete.CMRA.unit_right_id]
      exact Update.id
    · simp only [ite_eq_left hLT, ite_eq_right hLT']
      have hEq : n = n' := by omega
      subst hEq
      simp only [dite_eq_left rfl]
      rw [Discrete.CMRA.unit_left_id]
      exact Update.id
  · have hLT' : ¬ n' < n := by omega
    simp only [ite_eq_right hLT, ite_eq_right hLT']
    have hNe : ¬ (n = n') := by omega
    simp only [dite_eq_right hNe]
    rw [Discrete.CMRA.unit_right_id]
    exact Update.id

/-! ## `wsat`, `wsatl`, `wsats`, `inv`, `winv` and related lemmas

These mention the GAT interpretation `⟦p⟧ : iProp Σ` of stratified
propositions.  In Coq, this comes from `@GATIntp.t (iPropI Σ) α`; in Lean
it is supplied as the `[β : GATIntp.t (iProp Σ) α]` instance below, with
the canonical evaluator `GTermSem.t (β := β) n p`. -/

variable [β : GATIntp.t (iProp «Σ») α]

/-! The Rocq development records the elementary `gset_to_coPset` laws
locally.  Lean's corresponding conversion is the generic
`Iris.Std.set_to_coPset`. -/

@[rocq_alias gset_to_coPset_union]
theorem gset_to_coPset_union (X Y : GSet Pos) :
    set_to_coPset (X ∪ Y) = set_to_coPset X ∪ set_to_coPset Y := by
  ext i
  simp only [mem_set_to_coPset, Iris.Std.LawfulSet.mem_union]

@[rocq_alias gset_to_coPset_empty]
theorem gset_to_coPset_empty :
    set_to_coPset (∅ : GSet Pos) = ∅ := by
  ext i
  simp only [mem_set_to_coPset, Iris.Std.LawfulSet.mem_empty]

@[rocq_alias gset_to_coPset_singleton]
theorem gset_to_coPset_singleton (i : Pos) :
    set_to_coPset ({i} : GSet Pos) = ({i} : CoPset) := by
  ext j
  simp only [mem_set_to_coPset, Iris.Std.LawfulSet.mem_singleton]

/-- A helper: convert the keys of a `GMap Pos V` into a `CoPset`. -/
@[reducible]
def gmap_dom_coPset {V : Type _} (m : Iris.Std.GMap Pos V) : CoPset :=
  Iris.Std.LawfulSet.ofList (m.toList.map (·.1))

theorem mem_gmap_dom_coPset {V : Type _} (m : Iris.Std.GMap Pos V) (i : Pos) :
    i ∈ gmap_dom_coPset m ↔ ∃ v, Iris.Std.PartialMap.get? m i = some v := by
  unfold gmap_dom_coPset
  rw [show (i ∈ (Iris.Std.LawfulSet.ofList (m.toList.map (·.1)) : CoPset)) ↔
      i ∈ (m.toList.map (·.1)) from Iris.Std.LawfulSet.mem_ofList.symm]
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, hMem, rfl⟩
    exact ⟨v, Iris.Std.LawfulFiniteMap.toList_get.mp hMem⟩
  · rintro ⟨v, hGet⟩
    refine ⟨(i, v), ?_, rfl⟩
    exact Iris.Std.LawfulFiniteMap.toList_get.mpr hGet

/-- `gmap_dom_coPset` is always finite. -/
theorem gmap_dom_coPset_finite {V : Type _} (m : Iris.Std.GMap Pos V) :
    Iris.Std.LawfulSet.setFinite (S := CoPset) (gmap_dom_coPset m) := by
  refine ⟨m.toList.map (·.1), fun x hx => ?_⟩
  exact (Iris.Std.LawfulSet.mem_ofList (S := CoPset)).mpr hx

/-- `gmap_dom_coPset` of an empty map is empty. -/
theorem gmap_dom_coPset_empty {V : Type _} :
    (gmap_dom_coPset (∅ : Iris.Std.GMap Pos V) : CoPset) = ∅ := by
  ext k; constructor
  · intro hk
    rw [mem_gmap_dom_coPset] at hk
    obtain ⟨v, hv⟩ := hk
    rw [Iris.Std.GMap.lookup_gmap_empty] at hv; cases hv
  · intro hk; exact absurd hk (Iris.Std.LawfulSet.mem_empty)

/-- `gmap_dom_coPset` of an insert is the singleton-union with the original. -/
theorem gmap_dom_coPset_insert {V : Type _} (m : Iris.Std.GMap Pos V) (i : Pos) (v : V) :
    (gmap_dom_coPset (Iris.Std.PartialMap.insert m i v) : CoPset) =
      ({i} : CoPset) ∪ gmap_dom_coPset m := by
  ext k
  rw [Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_singleton,
      mem_gmap_dom_coPset, mem_gmap_dom_coPset]
  constructor
  · rintro ⟨v', hv'⟩
    by_cases hk : i = k
    · exact .inl hk.symm
    · right
      rw [Iris.Std.GMap.lookup_gmap_insert_ne hk] at hv'
      exact ⟨v', hv'⟩
  · rintro (rfl | ⟨v', hv'⟩)
    · exact ⟨v, Iris.Std.GMap.lookup_gmap_insert⟩
    · by_cases hki : i = k
      · subst hki
        exact ⟨v, Iris.Std.GMap.lookup_gmap_insert⟩
      · rw [Iris.Std.GMap.lookup_gmap_insert_ne hki]
        exact ⟨v', hv'⟩

/-- The conjunction over an invariant-set: each entry contributes either an
    invariant body (with `ownD`) or the corresponding `ownE` token. -/
@[rocq_alias inv_satall]
def invSatall {n : Nat} (I : Iris.Std.GMap Pos (GTerm.t α n)) : iProp «Σ» :=
  iprop([∗map] i ↦ p ∈ I,
    ownI i p ∗ ((GTermSem.t n p ∗ ownD i p) ∨ ownE ({i} : CoPset)))

/-- World satisfaction at level `n` over the namespace set `X`. -/
@[rocq_alias cris.wsat]
def wsat (n : Nat) (X : CoPset) : iProp «Σ» :=
  iprop(∃ I : Iris.Std.GMap Pos (GTerm.t α n),
    ⌜gmap_dom_coPset I ⊆ X⌝ ∗ invSatall I ∗
    ownIReserve n (X \ gmap_dom_coPset I))

/-- World satisfaction up to (but not including) level `n`. -/
@[rocq_alias wsatl]
def wsatl (n : Nat) (X : CoPset) : iProp «Σ» :=
  iprop([∗list] x ∈ List.range n, wsat x X)

/-- World satisfaction with explicit auth-tracking up to level `n`. -/
@[rocq_alias wsats]
def wsats (n : Nat) (E : CoPset) : iProp «Σ» :=
  iprop(wsatAuth n E ∗ wsatl n E)

/-! ## Basic `wsat`/`inv_satall` lemmas -/

/-- The base case: `wsat n X` follows from `ownI_reserve n X`. -/
@[rocq_alias wsat_init]
theorem wsat_init (n : Nat) (X : CoPset) :
    (ownIReserve n X : iProp «Σ») ⊢ wsat n X := by
  iintro Hown
  unfold wsat
  iexists (∅ : Iris.Std.GMap Pos (GTerm.t α n))
  isplitl []
  · ipure_intro
    intro k hk
    -- gmap_dom_coPset ∅ is empty, so this is vacuous
    have : ¬ (k ∈ (gmap_dom_coPset (∅ : Iris.Std.GMap Pos (GTerm.t α n)) : CoPset)) := by
      intro hKey
      rw [mem_gmap_dom_coPset] at hKey
      obtain ⟨v, hv⟩ := hKey
      rw [Iris.Std.GMap.lookup_gmap_empty] at hv
      cases hv
    exact absurd hk this
  · isplitl []
    · -- invSatall over empty map is emp
      unfold invSatall
      show iprop(BIBase.emp) ⊢ iprop([∗map] i ↦ p ∈ (∅ : Iris.Std.GMap Pos (GTerm.t α n)),
        ownI i p ∗ ((GTermSem.t n p ∗ ownD i p) ∨ ownE ({i} : CoPset)))
      exact (Iris.BI.BigSepM.bigSepM_empty (Φ := fun i p =>
        iprop(ownI i p ∗ ((GTermSem.t n p ∗ ownD i p) ∨
          ownE ({i} : CoPset))))).2
    · -- Goal: ownIReserve n (X \ gmap_dom_coPset ∅) — and dom is ∅, so X \ ∅ = X.
      have hKey : (gmap_dom_coPset (∅ : Iris.Std.GMap Pos (GTerm.t α n)) : CoPset) = ∅ := by
        ext k; constructor
        · intro hk
          rw [mem_gmap_dom_coPset] at hk
          obtain ⟨v, hv⟩ := hk
          rw [Iris.Std.GMap.lookup_gmap_empty] at hv; cases hv
        · intro hk; exact absurd hk (Iris.Std.LawfulSet.mem_empty)
      rw [hKey]
      have hDiffEmpty : X \ (∅ : CoPset) = X := by
        ext k; rw [CoPset.in_diff]
        constructor
        · exact (·.1)
        · intro hk; exact ⟨hk, Iris.Std.LawfulSet.mem_empty⟩
      rw [hDiffEmpty]
      iexact Hown

/-- `inv_satall` splits over disjoint maps. -/
@[rocq_alias inv_satall_split]
theorem inv_satall_split {n : Nat} (X Y : Iris.Std.GMap Pos (GTerm.t α n))
    (Hdisj : Iris.Std.PartialMap.disjoint X Y) :
    (invSatall (X ∪ Y) : iProp «Σ») ⊣⊢
    iprop(invSatall X ∗ invSatall Y) := by
  unfold invSatall
  exact Iris.BI.BigSepM.bigSepM_union (Φ := fun i p =>
    iprop(ownI i p ∗ ((GTermSem.t n p ∗ ownD i p) ∨
      ownE ({i} : CoPset)))) Hdisj

/-! ## `ownI_reserve_pick`: BI-level allocation of a fresh invariant slot -/

/-- Pick a fresh name from `Y ⊆ X` to obtain a smaller `ownI_reserve` plus a
    fresh `ownD`. -/
@[rocq_alias ownI_reserve_pick]
theorem ownI_reserve_pick (X Y : CoPset) {n : Nat} (p : GTerm.t α n)
    (Hinf : setInfinite Y) (Hsub : Y ⊆ X) :
    (ownIReserve n X : iProp «Σ») ⊢
      iprop(|==> ∃ i : Pos, ⌜i ∈ Y⌝ ∗
        ownIReserve n (X \ ({i} : CoPset)) ∗ ownD i p) := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  have HpickY : CoPset.pick Y ∈ Y := by
    apply CoPset.mem_pick
    intro hYempty
    have h := Hinf []
    obtain ⟨x, hx, _⟩ := h
    rw [hYempty] at hx
    exact (Iris.Std.LawfulSet.mem_empty (S := CoPset)) hx
  have hRupd : (ownIReserveR n X : OwnIRA α) ~~>₀
                  (ownIReserveR n (X \ ({CoPset.pick Y} : CoPset)) : OwnIRA α) •
                  (ownDR (CoPset.pick Y) p : OwnIRA α) :=
    ownI_reserve_pickR X Y p Hinf Hsub
  have hUpd : (own iG.invariant_name (ownIReserveR n X) : iProp «Σ») ⊢
              iprop(|==> own iG.invariant_name
                ((ownIReserveR n (X \ ({CoPset.pick Y} : CoPset)) : OwnIRA α) •
                  (ownDR (CoPset.pick Y) p : OwnIRA α))) :=
    own_update («Σ» := «Σ») iG.invariant_name hRupd
  iintro Hown
  iunfold ownIReserve at Hown
  imod hUpd $$ Hown with Hown
  ihave Hown := (BIBase.Entails.of_eq (own_op iG.invariant_name
    (ownIReserveR n (X \ ({CoPset.pick Y} : CoPset)))
    (ownDR (CoPset.pick Y) p))) $$ Hown
  icases Hown with ⟨HR, HD⟩
  imodintro
  iexists (CoPset.pick Y)
  isplitl []
  · ipure_intro; exact HpickY
  · isplitl [HR]
    · iunfold ownIReserve
      iexact HR
    · iunfold ownD
      iexact HD

/-! ## `wsat_ownI_alloc`: allocation lemmas for invariants -/

/-- Allocation form of `ownI_reserve_pick`: starting from a `wsat n X`, we
    get a fresh invariant slot at some `i ∈ Y` for the proposition `p`,
    plus a wand to recover `wsat n X` after providing the body `GTermSem.t n p`. -/
@[rocq_alias wsat_ownI_alloc_gen]
theorem wsat_ownI_alloc_gen {n : Nat} (X Y : CoPset) (p : GTerm.t α n)
    (Hinf : setInfinite Y) (Hsub : Y ⊆ X) :
    (wsat n X : iProp «Σ») ⊢
      iprop(|==> ((∃ i : Pos, ⌜i ∈ Y⌝ ∗ ownI i p) ∗
        (GTermSem.t n p -∗ wsat n X))) := by
  iintro HW
  iunfold wsat in HW
  icases HW with ⟨%I, %HI, IS, IR⟩
  -- Y \ gmap_dom_coPset I is infinite (since Y is infinite, dom I is finite).
  have HfinI : Iris.Std.LawfulSet.setFinite (S := CoPset) (gmap_dom_coPset I) :=
    gmap_dom_coPset_finite I
  have HinfYI : Iris.Std.LawfulSet.setInfinite (S := CoPset) (Y \ gmap_dom_coPset I) :=
    Iris.Std.LawfulSet.difference_infinite Hinf HfinI
  have HsubYI : (Y \ gmap_dom_coPset I) ⊆ (X \ gmap_dom_coPset I) := by
    intro k hk
    rw [CoPset.in_diff] at hk ⊢
    exact ⟨Hsub _ hk.1, hk.2⟩
  -- Pick a fresh i ∈ Y \ dom I with ownIReserve and ownD.
  imod (ownI_reserve_pick (X \ gmap_dom_coPset I)
        (Y \ gmap_dom_coPset I) p HinfYI HsubYI) $$ IR with ⟨%i, %Hi, IR, D⟩
  have HiInY : i ∈ Y := (CoPset.in_diff.mp Hi).1
  have HiNotInDomI : i ∉ gmap_dom_coPset I := (CoPset.in_diff.mp Hi).2
  -- ownD i p ⊢ ownI i p ∗ ownD i p (where ownI is core-id).
  icases (ownD_ownI i p) $$ D with ⟨#OwnI, D⟩
  imodintro
  isplitl []
  · iexists i
    isplitl []
    · ipure_intro; exact HiInY
    · iexact OwnI
  · iintro P
    iunfold wsat
    iexists (Iris.Std.PartialMap.insert I i p)
    -- Lookup the inserted entry to use bigSepM_insert.
    have HiNotInI : (Iris.Std.PartialMap.get? I i : Option (GTerm.t α n)) = none := by
      rcases h : Iris.Std.PartialMap.get? I i with _ | v
      · rfl
      · exfalso; exact HiNotInDomI ((mem_gmap_dom_coPset I i).mpr ⟨v, h⟩)
    have hDomEq : (gmap_dom_coPset (Iris.Std.PartialMap.insert I i p) : CoPset) =
                  ({i} : CoPset) ∪ gmap_dom_coPset I :=
      gmap_dom_coPset_insert I i p
    have hSubInsert :
        (gmap_dom_coPset (Iris.Std.PartialMap.insert I i p) : CoPset) ⊆ X := by
      rw [hDomEq]
      intro k hk
      rcases CoPset.in_union.mp hk with hkS | hkD
      · rw [CoPset.in_singleton] at hkS; subst hkS
        exact Hsub _ HiInY
      · exact HI _ hkD
    have hDiffEq :
        ((X \ gmap_dom_coPset I) \ ({i} : CoPset) : CoPset) =
        X \ gmap_dom_coPset (Iris.Std.PartialMap.insert I i p) := by
      rw [hDomEq]
      ext k
      rw [CoPset.in_diff, CoPset.in_diff, CoPset.in_diff,
          CoPset.in_union, CoPset.in_singleton]
      grind
    isplitl []
    · ipure_intro; exact hSubInsert
    isplitl [IS P D]
    · -- invSatall (insert I i p) ⊣⊢ Φ i p ∗ invSatall I  by bigSepM_insert
      iunfold invSatall
      iunfold invSatall in IS
      iapply (Iris.BI.BigSepM.bigSepM_insert (Φ := fun k v =>
            iprop(ownI k v ∗ ((GTermSem.t n v ∗ ownD k v) ∨
              ownE ({k} : CoPset)))) HiNotInI).2
      isplitl [P D]
      · isplitl []
        · iexact OwnI
        · ileft
          isplitl [P]
          · iexact P
          · iexact D
      · iexact IS
    · -- ownIReserve n (X \ dom (insert I i p))
      rw [← hDiffEq]
      iexact IR

/-- Variant: allocate and consume `GTermSem.t n p`. -/
@[rocq_alias wsat_ownI_alloc]
theorem wsat_ownI_alloc {n : Nat} (X Y : CoPset) (p : GTerm.t α n)
    (Hinf : setInfinite Y) (Hsub : Y ⊆ X) :
    (iprop(wsat n X ∗ GTermSem.t n p) : iProp «Σ») ⊢
      iprop(|==> ((∃ i : Pos, ⌜i ∈ Y⌝ ∗ ownI i p) ∗
        wsat n X)) := by
  iintro ⟨HW, HP⟩
  imod (wsat_ownI_alloc_gen X Y p Hinf Hsub) $$ HW with ⟨Hown, HClose⟩
  imodintro
  isplitl [Hown]
  · iexact Hown
  · iapply HClose; iexact HP

/-! ## `wsat_ownI_open` / `wsat_ownI_close`

These mirror the Coq proofs in `theories/iris_system/invariants.v`, which
use `iCombine ... gives %h` to extract resource validity.  We replicate
that pattern via private `*_disjoint`/`*_eq`/`*_invalid` helpers that
collect the resource-level reasoning, then drive the BI proof with the
proof-mode tactics. -/

/-- Resource-level helper: `ownI i p ∗ ownIReserve n X ⊢ ⌜i ∉ X⌝`.
    Mirrors the Coq `iCombine "I" "IR" gives %WF` followed by
    `apply allocs_both_valid`. -/
private theorem ownI_ownIReserve_disjoint (i : Pos) {n : Nat} (p : GTerm.t α n)
    (X : CoPset) :
    (iprop(ownI i p ∗ ownIReserve n X) : iProp «Σ») ⊢ ⌜i ∉ X⌝ := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») iG.invariant_name
      (ownIR i p) (ownIReserveR n X)) ?_
  apply pure_mono
  intro hv
  have hvn := hv n
  rw [Iris.Discrete.discreteFunLookupOp] at hvn
  -- Compute (ownIR i p) n = allocsFrag i ... and similarly for ownIReserveR.
  have hI : (ownIR i p) n =
              (allocsFrag i ((none, Agree.toAgree p) : InvSetRAPayload α n) :
                InvSetRA α n) := by unfold ownIR; exact dite_eq_left rfl
  have hR : (ownIReserveR n X) n =
              (allocsAuth (InvSetRAPayload α n) (fun i => i ∈ X) :
                InvSetRA α n) := by unfold ownIReserveR; exact dite_eq_left rfl
  rw [hI, hR] at hvn
  rw [show (allocsFrag i ((none, Agree.toAgree p) : InvSetRAPayload α n) :
            InvSetRA α n) •
            (allocsAuth (InvSetRAPayload α n) (fun i => i ∈ X)) =
          allocsAuth (InvSetRAPayload α n) (fun i => i ∈ X) •
          allocsFrag i ((none, Agree.toAgree p) : InvSetRAPayload α n)
      from Discrete.CMRA.comm] at hvn
  exact (allocsBoth_valid i ((none, Agree.toAgree p) : InvSetRAPayload α n)
      hvn).1

/-- Resource-level helper: `ownD i p ∗ ownIReserve n X ⊢ ⌜i ∉ X⌝`. -/
private theorem ownD_ownIReserve_disjoint (i : Pos) {n : Nat} (p : GTerm.t α n)
    (X : CoPset) :
    (iprop(ownD i p ∗ ownIReserve n X) : iProp «Σ») ⊢ ⌜i ∉ X⌝ := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») iG.invariant_name
      (ownDR i p) (ownIReserveR n X)) ?_
  apply pure_mono
  intro hv
  have hvn := hv n
  rw [Iris.Discrete.discreteFunLookupOp] at hvn
  have hD : (ownDR i p) n =
              (allocsFrag i ((some (Excl.excl ()), Agree.toAgree p) :
                InvSetRAPayload α n) : InvSetRA α n) := by
    unfold ownDR; exact dite_eq_left rfl
  have hR : (ownIReserveR n X) n =
              (allocsAuth (InvSetRAPayload α n) (fun i => i ∈ X) :
                InvSetRA α n) := by unfold ownIReserveR; exact dite_eq_left rfl
  rw [hD, hR] at hvn
  rw [show (allocsFrag i ((some (Excl.excl ()), Agree.toAgree p) :
            InvSetRAPayload α n) : InvSetRA α n) •
            (allocsAuth (InvSetRAPayload α n) (fun i => i ∈ X)) =
          allocsAuth (InvSetRAPayload α n) (fun i => i ∈ X) •
          allocsFrag i ((some (Excl.excl ()), Agree.toAgree p) :
            InvSetRAPayload α n)
      from Discrete.CMRA.comm] at hvn
  exact (allocsBoth_valid i ((some (Excl.excl ()), Agree.toAgree p) :
      InvSetRAPayload α n) hvn).1

/-- Resource-level helper: `ownI i p ∗ ownD i q ⊢ ⌜p = q⌝`.
    Mirrors `iCombine "I D" gives %WF` followed by
    `rewrite allocs_frag_op allocs_frag_valid -pair_op` and `to_agree_op_inv`. -/
private theorem ownI_ownD_eq (i : Pos) {n : Nat} (p q : GTerm.t α n) :
    (iprop(ownI i p ∗ ownD i q) : iProp «Σ») ⊢ ⌜p = q⌝ := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») iG.invariant_name
      (ownIR i p) (ownDR i q)) ?_
  apply pure_mono
  intro hv
  have hvn := hv n
  rw [Iris.Discrete.discreteFunLookupOp] at hvn
  have hI : (ownIR i p) n =
              (allocsFrag i ((none, Agree.toAgree p) : InvSetRAPayload α n) :
                InvSetRA α n) := by unfold ownIR; exact dite_eq_left rfl
  have hD : (ownDR i q) n =
              (allocsFrag i ((some (Excl.excl ()), Agree.toAgree q) :
                InvSetRAPayload α n) : InvSetRA α n) := by
    unfold ownDR; exact dite_eq_left rfl
  rw [hI, hD, allocsFrag_op] at hvn
  have hvFrag : ✓ (((none, Agree.toAgree p) : InvSetRAPayload α n) •
                   ((some (Excl.excl ()), Agree.toAgree q) :
                      InvSetRAPayload α n)) :=
    (allocsFrag_valid (γ := i) _).mp hvn
  have hvAgree : ✓ ((Agree.toAgree p) • (Agree.toAgree q)) := hvFrag.2
  exact Iris.Discrete.Agree.toAgree_op_inv hvAgree

/-- Resource-level helper: `ownD i p ∗ ownD i q ⊢ ⌜False⌝`.
    Two `ownD`s at the same key are invalid. -/
private theorem ownD_ownD_invalid (i : Pos) {n : Nat} (p q : GTerm.t α n) :
    (iprop(ownD i p ∗ ownD i q) : iProp «Σ») ⊢ ⌜False⌝ := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») iG.invariant_name
      (ownDR i p) (ownDR i q)) ?_
  apply pure_mono
  intro hv
  have hvn := hv n
  rw [Iris.Discrete.discreteFunLookupOp] at hvn
  have hD1 : (ownDR i p) n =
              (allocsFrag i ((some (Excl.excl ()), Agree.toAgree p) :
                InvSetRAPayload α n) : InvSetRA α n) := by
    unfold ownDR; exact dite_eq_left rfl
  have hD2 : (ownDR i q) n =
              (allocsFrag i ((some (Excl.excl ()), Agree.toAgree q) :
                InvSetRAPayload α n) : InvSetRA α n) := by
    unfold ownDR; exact dite_eq_left rfl
  rw [hD1, hD2, allocsFrag_op] at hvn
  have hvFrag : ✓ (((some (Excl.excl ()), Agree.toAgree p) :
                      InvSetRAPayload α n) •
                   ((some (Excl.excl ()), Agree.toAgree q) :
                      InvSetRAPayload α n)) :=
    (allocsFrag_valid (γ := i) _).mp hvn
  have hvExcl : ✓ ((some (Excl.excl ()) : Option (Excl Unit)) •
                   (some (Excl.excl ()) : Option (Excl Unit))) := hvFrag.1
  exact hvExcl

/-- Split-form variant: derive `⌜i ∉ X⌝` while preserving the original
    `ownI ∗ ownIReserve` (the pure fact is persistent). -/
private theorem ownI_ownIReserve_split (i : Pos) {n : Nat} (p : GTerm.t α n)
    (X : CoPset) :
    (iprop(ownI i p ∗ ownIReserve n X) : iProp «Σ») ⊢
      iprop((ownI i p ∗ ownIReserve n X) ∗ ⌜i ∉ X⌝) :=
  Iris.BI.persistent_entails_left (ownI_ownIReserve_disjoint i p X)

/-- Split-form variant: derive `⌜i ∉ X⌝` while preserving the original
    `ownD ∗ ownIReserve`. -/
private theorem ownD_ownIReserve_split (i : Pos) {n : Nat} (p : GTerm.t α n)
    (X : CoPset) :
    (iprop(ownD i p ∗ ownIReserve n X) : iProp «Σ») ⊢
      iprop((ownD i p ∗ ownIReserve n X) ∗ ⌜i ∉ X⌝) :=
  Iris.BI.persistent_entails_left (ownD_ownIReserve_disjoint i p X)

/-- Split-form variant: derive `⌜p = q⌝` while preserving `ownI ∗ ownD`. -/
private theorem ownI_ownD_eq_split (i : Pos) {n : Nat} (p q : GTerm.t α n) :
    (iprop(ownI i p ∗ ownD i q) : iProp «Σ») ⊢
      iprop((ownI i p ∗ ownD i q) ∗ ⌜p = q⌝) :=
  Iris.BI.persistent_entails_left (ownI_ownD_eq i p q)

/-! ## CombineSepGives instances

These instances allow `icombine ... gives %` to mirror Coq's
`iCombine ... gives %WF` for our `own`-based predicates. -/

instance combineSepGives_ownI_ownIReserve {n : Nat} (i : Pos) (p : GTerm.t α n)
    (X : CoPset) :
    Iris.ProofMode.CombineSepGives (PROP := iProp «Σ»)
        (ownI i p) (ownIReserve n X) iprop(⌜i ∉ X⌝) where
  combine_sep_gives :=
    BIBase.Entails.trans (ownI_ownIReserve_disjoint i p X)
      Iris.BI.persistently_pure.2

instance combineSepGives_ownD_ownIReserve {n : Nat} (i : Pos) (p : GTerm.t α n)
    (X : CoPset) :
    Iris.ProofMode.CombineSepGives (PROP := iProp «Σ»)
        (ownD i p) (ownIReserve n X) iprop(⌜i ∉ X⌝) where
  combine_sep_gives :=
    BIBase.Entails.trans (ownD_ownIReserve_disjoint i p X)
      Iris.BI.persistently_pure.2

instance combineSepGives_ownI_ownD {n : Nat} (i : Pos) (p q : GTerm.t α n) :
    Iris.ProofMode.CombineSepGives (PROP := iProp «Σ»)
        (ownI i p) (ownD i q) iprop(⌜p = q⌝) where
  combine_sep_gives :=
    BIBase.Entails.trans (ownI_ownD_eq i p q)
      Iris.BI.persistently_pure.2

instance combineSepGives_ownD_ownD {n : Nat} (i : Pos) (p q : GTerm.t α n) :
    Iris.ProofMode.CombineSepGives (PROP := iProp «Σ»)
        (ownD i p) (ownD i q) iprop(⌜False⌝) where
  combine_sep_gives :=
    BIBase.Entails.trans (ownD_ownD_invalid i p q)
      Iris.BI.persistently_pure.2

instance combineSepGives_ownE_ownE (E1 E2 : CoPset) :
    Iris.ProofMode.CombineSepGives (PROP := iProp «Σ»)
        (ownE E1) (ownE E2) iprop(⌜E1 ## E2⌝) where
  combine_sep_gives :=
    BIBase.Entails.trans (ownE_exploit E1 E2)
      Iris.BI.persistently_pure.2

/-- Open an invariant: from `wsat n X` and `ownI i p`, exchange `ownE {i}` for
    `GTermSem.t n p ∗ ownD i p`. -/
@[rocq_alias wsat_ownI_open]
theorem wsat_ownI_open {n : Nat} (i : Pos) (X : CoPset) (p : GTerm.t α n)
    (Hin : i ∈ X) :
    (iprop(ownI i p ∗ wsat n X ∗
      ownE ({i} : CoPset)) : iProp «Σ») ⊢
      iprop(GTermSem.t n p ∗ wsat n X ∗ ownD i p) := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  iintro ⟨#OwnI, HW, E⟩
  iunfold wsat in HW
  icases HW with ⟨%I, %HI, IS, IR⟩
  -- Combine OwnI ∗ IR to derive `i ∉ X \ dom I` (preserving both).
  icombine OwnI IR gives %Hnin
  -- From `i ∈ X` and `i ∉ X \ dom I`, derive `i ∈ dom I`.
  have HiInDom : i ∈ (gmap_dom_coPset I : CoPset) :=
    Classical.byContradiction fun hc =>
      Hnin (CoPset.in_diff.mpr ⟨Hin, hc⟩)
  obtain ⟨p', Hl⟩ := (mem_gmap_dom_coPset I i).mp HiInDom
  -- Use `bigSepM_lookup_acc` to extract the entry at `i`.
  have hLookupAcc :
      (invSatall I : iProp «Σ») ⊢
        iprop((ownI i p' ∗ ((GTermSem.t n p' ∗ ownD i p') ∨
                ownE ({i} : CoPset))) ∗
          ((ownI i p' ∗ ((GTermSem.t n p' ∗ ownD i p') ∨
                ownE ({i} : CoPset))) -∗
            invSatall I)) := by
    unfold invSatall
    exact (Iris.BI.BigSepM.bigSepM_lookup_acc (i := i) (x := p') (Φ := fun k v =>
      iprop(ownI k v ∗ ((GTermSem.t n v ∗ ownD k v) ∨
        ownE ({k} : CoPset)))) Hl).1
  icases hLookupAcc $$ IS with ⟨⟨#OwnI', Body⟩, ISwand⟩
  icases Body with (⟨P, D⟩ | E')
  · -- Case `[P D]`: extract `p = p'` via icombine and substitute.
    icombine OwnI D gives %Hpp
    subst Hpp
    isplitl [P]
    · iexact P
    · isplitl [IR ISwand E OwnI']
      · iunfold wsat
        iexists I
        isplitl []
        · ipure_intro; exact HI
        · isplitl [ISwand E OwnI']
          · -- invSatall I: close ISwand with the OR-right (using ownE {i}).
            iapply ISwand
            isplitl []
            · iexact OwnI'
            · iright; iexact E
          · iexact IR
      · iexact D
  · -- Case `E'`: a second `ownE {i}`. Combine with E for contradiction.
    icombine E E' gives %Hd
    exact (Hd i ⟨CoPset.in_singleton.mpr rfl, CoPset.in_singleton.mpr rfl⟩).elim

/-- Close an invariant: from `wsat n X`, `GTermSem.t n p` and `ownD i p`, get back
    `ownE {i}`. -/
@[rocq_alias wsat_ownI_close]
theorem wsat_ownI_close {n : Nat} (X : CoPset) (i : Pos) (p : GTerm.t α n)
    (Hin : i ∈ X) :
    (iprop(wsat n X ∗ GTermSem.t n p ∗ ownD i p) :
      iProp «Σ») ⊢
      iprop(wsat n X ∗ ownE ({i} : CoPset)) := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  iintro ⟨HW, P, D⟩
  iunfold wsat in HW
  icases HW with ⟨%I, %HI, IS, IR⟩
  -- Combine D and IR to extract `i ∉ X \ dom I`.
  icombine D IR gives %Hnin
  have HiInDom : i ∈ (gmap_dom_coPset I : CoPset) :=
    Classical.byContradiction fun hc =>
      Hnin (CoPset.in_diff.mpr ⟨Hin, hc⟩)
  obtain ⟨p', Hl⟩ := (mem_gmap_dom_coPset I i).mp HiInDom
  have hLookupAcc :
      (invSatall I : iProp «Σ») ⊢
        iprop((ownI i p' ∗ ((GTermSem.t n p' ∗ ownD i p') ∨
                ownE ({i} : CoPset))) ∗
          ((ownI i p' ∗ ((GTermSem.t n p' ∗ ownD i p') ∨
                ownE ({i} : CoPset))) -∗
            invSatall I)) := by
    unfold invSatall
    exact (Iris.BI.BigSepM.bigSepM_lookup_acc (i := i) (x := p') (Φ := fun k v =>
      iprop(ownI k v ∗ ((GTermSem.t n v ∗ ownD k v) ∨
        ownE ({k} : CoPset)))) Hl).1
  icases hLookupAcc $$ IS with ⟨⟨#OwnI', Body⟩, ISwand⟩
  icases Body with (⟨_, D'⟩ | E')
  · -- Case `[P' D']`: a second `ownD i p'`. Combine with our D for contradiction.
    icombine D D' gives %Hf
    exact Hf.elim
  · -- Case `E'`: have `ownE {i}`. Reconstruct wsat via the OR-left, return E'.
    -- Derive `p' = p` agreement.
    icombine OwnI' D gives %Hpp
    subst Hpp
    isplitl [P D ISwand IR OwnI']
    · iunfold wsat
      iexists I
      isplitl []
      · ipure_intro; exact HI
      · isplitl [P D ISwand OwnI']
        · iapply ISwand
          isplitl []
          · iexact OwnI'
          · ileft
            isplitl [P]
            · iexact P
            · iexact D
        · iexact IR
    · iexact E'

/-! ## `wsat_split` / `wsat_merge` -/

/-- `wsat n` splits over a disjoint union.  Mirrors the Coq proof in
    `theories/iris_system/invariants.v`, splitting the underlying gmap into
    its `X`-restricted and `Y`-restricted halves via `PartialMap.filter`. -/
@[rocq_alias wsat_split]
theorem wsat_split {n : Nat} (X Y : CoPset) (Hdisj : X ∩ Y = (∅ : CoPset)) :
    (wsat n (X ∪ Y) : iProp «Σ») ⊣⊢
    iprop(wsat n X ∗ wsat n Y) := by
  -- Disjointness of X and Y as a `##`.
  have hDisjPair : X ## Y := by
    rintro k ⟨hkX, hkY⟩
    have : k ∈ (X ∩ Y : CoPset) := CoPset.in_inter.mpr ⟨hkX, hkY⟩
    rw [Hdisj] at this
    exact (Iris.Std.LawfulSet.mem_empty (S := CoPset)) this
  refine ⟨?_, ?_⟩
  · -- Forward direction: wsat n (X ∪ Y) ⊢ wsat n X ∗ wsat n Y.
    iintro HW
    iunfold wsat in HW
    icases HW with ⟨%I, %HI, IS, IR⟩
    -- Set up the X- and Y-filtered maps.
    let IX : Iris.Std.GMap Pos (GTerm.t α n) :=
      Iris.Std.PartialMap.filter (fun k _ => decide (k ∈ X)) I
    let IY : Iris.Std.GMap Pos (GTerm.t α n) :=
      Iris.Std.PartialMap.filter (fun k _ => decide (k ∈ Y)) I
    -- Lookup characterization for IX and IY.
    have hIX_get : ∀ k, Iris.Std.PartialMap.get? IX k =
                   (Iris.Std.PartialMap.get? I k).bind
                     (fun v => if k ∈ X then some v else none) := fun k => by
      show Iris.Std.PartialMap.get?
        (Iris.Std.PartialMap.filter (fun k _ => decide (k ∈ X)) I) k = _
      rw [Iris.Std.LawfulPartialMap.get?_filter]
      cases h : Iris.Std.PartialMap.get? I k with
      | none => simp [Option.bind]
      | some v =>
        simp only [Option.bind]
        by_cases hkX : k ∈ X
        · simp [hkX]
        · simp [hkX]
    have hIY_get : ∀ k, Iris.Std.PartialMap.get? IY k =
                   (Iris.Std.PartialMap.get? I k).bind
                     (fun v => if k ∈ Y then some v else none) := fun k => by
      show Iris.Std.PartialMap.get?
        (Iris.Std.PartialMap.filter (fun k _ => decide (k ∈ Y)) I) k = _
      rw [Iris.Std.LawfulPartialMap.get?_filter]
      cases h : Iris.Std.PartialMap.get? I k with
      | none => simp [Option.bind]
      | some v =>
        simp only [Option.bind]
        by_cases hkY : k ∈ Y
        · simp [hkY]
        · simp [hkY]
    -- IX and IY are disjoint maps.
    have hIxy_disj : Iris.Std.PartialMap.disjoint IX IY := by
      rintro k ⟨h1, h2⟩
      rw [hIX_get] at h1
      rw [hIY_get] at h2
      cases hI : Iris.Std.PartialMap.get? I k with
      | none => simp [hI, Option.bind] at h1
      | some v =>
        rw [hI] at h1 h2
        simp only [Option.bind] at h1 h2
        by_cases hkX : k ∈ X
        · simp [hkX] at h1
          by_cases hkY : k ∈ Y
          · exact hDisjPair k ⟨hkX, hkY⟩
          · simp [hkY] at h2
        · simp [hkX] at h1
    -- I = IX ∪ IY.
    have hI_eq : I = IX ∪ IY := by
      symm
      apply Iris.Std.ExtensionalPartialMap.equiv_iff_eq.mp
      intro k
      show Iris.Std.PartialMap.get? (IX ∪ IY) k =
        Iris.Std.PartialMap.get? I k
      rw [Iris.Std.LawfulPartialMap.get?_union, hIX_get, hIY_get]
      cases hI : Iris.Std.PartialMap.get? I k with
      | none => simp [Option.bind, Option.orElse]
      | some v =>
        simp only [Option.bind]
        by_cases hkX : k ∈ X
        · simp [hkX, Option.orElse]
        · simp only [hkX, Option.orElse, ↓reduceIte]
          have hkY : k ∈ Y := by
            have : k ∈ (gmap_dom_coPset I : CoPset) :=
              (mem_gmap_dom_coPset I k).mpr ⟨v, hI⟩
            have : k ∈ (X ∪ Y : CoPset) := HI _ this
            rcases CoPset.in_union.mp this with hkX' | hkY'
            · exact absurd hkX' hkX
            · exact hkY'
          simp [hkY]
    have hIx_dom : (gmap_dom_coPset IX : CoPset) ⊆ X := by
      intro k hk
      rw [mem_gmap_dom_coPset] at hk
      obtain ⟨v, hv⟩ := hk
      rw [hIX_get] at hv
      cases hI : Iris.Std.PartialMap.get? I k with
      | none => rw [hI] at hv; simp [Option.bind] at hv
      | some w =>
        rw [hI] at hv
        simp only [Option.bind] at hv
        by_cases hkX : k ∈ X
        · exact hkX
        · simp [hkX] at hv
    have hIy_dom : (gmap_dom_coPset IY : CoPset) ⊆ Y := by
      intro k hk
      rw [mem_gmap_dom_coPset] at hk
      obtain ⟨v, hv⟩ := hk
      rw [hIY_get] at hv
      cases hI : Iris.Std.PartialMap.get? I k with
      | none => rw [hI] at hv; simp [Option.bind] at hv
      | some w =>
        rw [hI] at hv
        simp only [Option.bind] at hv
        by_cases hkY : k ∈ Y
        · exact hkY
        · simp [hkY] at hv
    -- (X ∪ Y) \ dom I = (X \ dom IX) ∪ (Y \ dom IY).
    have hReserveSplit :
        ((X ∪ Y : CoPset) \ gmap_dom_coPset I : CoPset) =
        (X \ gmap_dom_coPset IX) ∪ (Y \ gmap_dom_coPset IY) := by
      ext k
      constructor
      · intro hk
        rw [CoPset.in_diff, CoPset.in_union] at hk
        obtain ⟨hkXY, hkNotI⟩ := hk
        rcases hkXY with hkX | hkY
        · refine CoPset.in_union.mpr (.inl ?_)
          rw [CoPset.in_diff]
          refine ⟨hkX, fun hkIX => ?_⟩
          rcases (mem_gmap_dom_coPset IX k).mp hkIX with ⟨v, hv⟩
          rw [hIX_get] at hv
          cases h : Iris.Std.PartialMap.get? I k with
          | none => rw [h] at hv; simp [Option.bind] at hv
          | some w =>
            exact hkNotI ((mem_gmap_dom_coPset I k).mpr ⟨w, h⟩)
        · refine CoPset.in_union.mpr (.inr ?_)
          rw [CoPset.in_diff]
          refine ⟨hkY, fun hkIY => ?_⟩
          rcases (mem_gmap_dom_coPset IY k).mp hkIY with ⟨v, hv⟩
          rw [hIY_get] at hv
          cases h : Iris.Std.PartialMap.get? I k with
          | none => rw [h] at hv; simp [Option.bind] at hv
          | some w =>
            exact hkNotI ((mem_gmap_dom_coPset I k).mpr ⟨w, h⟩)
      · intro hk
        rw [CoPset.in_diff, CoPset.in_union]
        rcases CoPset.in_union.mp hk with hkX_diff | hkY_diff
        · rw [CoPset.in_diff] at hkX_diff
          obtain ⟨hkX, hkNotIX⟩ := hkX_diff
          refine ⟨.inl hkX, fun hkI => ?_⟩
          rcases (mem_gmap_dom_coPset I k).mp hkI with ⟨v, hv⟩
          apply hkNotIX
          refine (mem_gmap_dom_coPset IX k).mpr ⟨v, ?_⟩
          rw [hIX_get, hv]
          simp [Option.bind, hkX]
        · rw [CoPset.in_diff] at hkY_diff
          obtain ⟨hkY, hkNotIY⟩ := hkY_diff
          refine ⟨.inr hkY, fun hkI => ?_⟩
          rcases (mem_gmap_dom_coPset I k).mp hkI with ⟨v, hv⟩
          apply hkNotIY
          refine (mem_gmap_dom_coPset IY k).mpr ⟨v, ?_⟩
          rw [hIY_get, hv]
          simp [Option.bind, hkY]
    have hReserveDisj : (X \ gmap_dom_coPset IX) ## (Y \ gmap_dom_coPset IY) := by
      rintro k ⟨h1, h2⟩
      rw [CoPset.in_diff] at h1 h2
      exact hDisjPair k ⟨h1.1, h2.1⟩
    -- Apply inv_satall_split using I = IX ∪ IY.
    have hISsplit :
        (invSatall I : iProp «Σ») ⊢
          iprop(invSatall IX ∗
                invSatall IY) := by
      conv => lhs; rw [hI_eq]
      exact (inv_satall_split IX IY hIxy_disj).1
    icases hISsplit $$ IS with ⟨ISx, ISy⟩
    -- Apply ownI_reserve_split using the reserve decomposition.
    have hIRsplit :
        (ownIReserve n ((X ∪ Y) \ gmap_dom_coPset I) : iProp «Σ») ⊢
          iprop(ownIReserve n (X \ gmap_dom_coPset IX) ∗
                ownIReserve n (Y \ gmap_dom_coPset IY)) := by
      conv => lhs; rw [hReserveSplit]
      rw [ownI_reserve_split (X \ gmap_dom_coPset IX)
          (Y \ gmap_dom_coPset IY) hReserveDisj]
      exact .rfl
    icases hIRsplit $$ IR with ⟨IRx, IRy⟩
    isplitl [ISx IRx]
    · iunfold wsat
      iexists IX
      isplitl []
      · ipure_intro; exact hIx_dom
      · isplitl [ISx]
        · iexact ISx
        · iexact IRx
    · iunfold wsat
      iexists IY
      isplitl []
      · ipure_intro; exact hIy_dom
      · isplitl [ISy]
        · iexact ISy
        · iexact IRy
  · -- Backward direction: wsat n X ∗ wsat n Y ⊢ wsat n (X ∪ Y).
    iintro ⟨HWX, HWY⟩
    iunfold wsat in HWX
    iunfold wsat in HWY
    icases HWX with ⟨%IX, %HX, ISx, IRx⟩
    icases HWY with ⟨%IY, %HY, ISy, IRy⟩
    -- IX ##ₘ IY since dom IX ⊆ X, dom IY ⊆ Y, X ## Y.
    have hIxy_disj : Iris.Std.PartialMap.disjoint IX IY := by
      rintro k ⟨h1, h2⟩
      have hkInIX : k ∈ (gmap_dom_coPset IX : CoPset) := by
        rw [mem_gmap_dom_coPset]
        cases h : Iris.Std.PartialMap.get? IX k with
        | none => simp [h] at h1
        | some v => exact ⟨v, rfl⟩
      have hkInIY : k ∈ (gmap_dom_coPset IY : CoPset) := by
        rw [mem_gmap_dom_coPset]
        cases h : Iris.Std.PartialMap.get? IY k with
        | none => simp [h] at h2
        | some v => exact ⟨v, rfl⟩
      exact hDisjPair k ⟨HX _ hkInIX, HY _ hkInIY⟩
    -- dom (IX ∪ IY) ⊆ X ∪ Y.
    have hI_dom : (gmap_dom_coPset (IX ∪ IY) : CoPset) ⊆ X ∪ Y := by
      intro k hk
      rw [mem_gmap_dom_coPset] at hk
      obtain ⟨v, hv⟩ := hk
      have hv' : Iris.Std.PartialMap.get? (IX ∪ IY) k =
                 some v := hv
      rw [Iris.Std.LawfulPartialMap.get?_union] at hv'
      cases h1 : Iris.Std.PartialMap.get? IX k with
      | none =>
        rw [h1] at hv'; simp [Option.orElse] at hv'
        cases h2 : Iris.Std.PartialMap.get? IY k with
        | none => rw [h2] at hv'; cases hv'
        | some w =>
          have : k ∈ (gmap_dom_coPset IY : CoPset) := by
            rw [mem_gmap_dom_coPset]; exact ⟨w, h2⟩
          exact CoPset.in_union.mpr (.inr (HY _ this))
      | some w =>
        have : k ∈ (gmap_dom_coPset IX : CoPset) := by
          rw [mem_gmap_dom_coPset]; exact ⟨w, h1⟩
        exact CoPset.in_union.mpr (.inl (HX _ this))
    -- (X ∪ Y) \ dom (IX ∪ IY) = (X \ dom IX) ∪ (Y \ dom IY).
    have hReserveCombineEq :
        ((X ∪ Y : CoPset) \ gmap_dom_coPset (IX ∪ IY) : CoPset) =
        (X \ gmap_dom_coPset IX) ∪ (Y \ gmap_dom_coPset IY) := by
      ext k
      constructor
      · intro hk
        rw [CoPset.in_diff, CoPset.in_union] at hk
        obtain ⟨hkXY, hkNotI⟩ := hk
        rcases hkXY with hkX | hkY
        · refine CoPset.in_union.mpr (.inl ?_)
          rw [CoPset.in_diff]
          refine ⟨hkX, fun hkIX => ?_⟩
          have hkIX' : k ∈ (gmap_dom_coPset IX : CoPset) := hkIX
          rw [mem_gmap_dom_coPset] at hkIX'
          obtain ⟨v, hv⟩ := hkIX'
          apply hkNotI
          rw [mem_gmap_dom_coPset]
          refine ⟨v, ?_⟩
          show Iris.Std.PartialMap.get? (IX ∪ IY) k = some v
          rw [Iris.Std.LawfulPartialMap.get?_union, hv]; rfl
        · refine CoPset.in_union.mpr (.inr ?_)
          rw [CoPset.in_diff]
          refine ⟨hkY, fun hkIY => ?_⟩
          have hkIY' : k ∈ (gmap_dom_coPset IY : CoPset) := hkIY
          rw [mem_gmap_dom_coPset] at hkIY'
          obtain ⟨v, hv⟩ := hkIY'
          apply hkNotI
          rw [mem_gmap_dom_coPset]
          refine ⟨v, ?_⟩
          show Iris.Std.PartialMap.get? (IX ∪ IY) k = some v
          rw [Iris.Std.LawfulPartialMap.get?_union]
          cases h1 : Iris.Std.PartialMap.get? IX k with
          | none => simp [hv, Option.orElse]
          | some w =>
            exfalso
            exact hIxy_disj k ⟨by simp [h1], by simp [hv]⟩
      · intro hk
        rw [CoPset.in_diff, CoPset.in_union]
        rcases CoPset.in_union.mp hk with hkX_diff | hkY_diff
        · rw [CoPset.in_diff] at hkX_diff
          obtain ⟨hkX, hkNotIX⟩ := hkX_diff
          refine ⟨.inl hkX, fun hkI => ?_⟩
          rw [mem_gmap_dom_coPset] at hkI
          obtain ⟨v, hv⟩ := hkI
          have hv' : Iris.Std.PartialMap.get? (IX ∪ IY) k =
                     some v := hv
          rw [Iris.Std.LawfulPartialMap.get?_union] at hv'
          cases h1 : Iris.Std.PartialMap.get? IX k with
          | none =>
            rw [h1] at hv'; simp [Option.orElse] at hv'
            cases h2 : Iris.Std.PartialMap.get? IY k with
            | none => rw [h2] at hv'; cases hv'
            | some w =>
              have hkInIY : k ∈ (gmap_dom_coPset IY : CoPset) := by
                rw [mem_gmap_dom_coPset]; exact ⟨w, h2⟩
              exact hDisjPair k ⟨hkX, HY _ hkInIY⟩
          | some w =>
            apply hkNotIX
            rw [mem_gmap_dom_coPset]
            exact ⟨w, h1⟩
        · rw [CoPset.in_diff] at hkY_diff
          obtain ⟨hkY, hkNotIY⟩ := hkY_diff
          refine ⟨.inr hkY, fun hkI => ?_⟩
          rw [mem_gmap_dom_coPset] at hkI
          obtain ⟨v, hv⟩ := hkI
          have hv' : Iris.Std.PartialMap.get? (IX ∪ IY) k =
                     some v := hv
          rw [Iris.Std.LawfulPartialMap.get?_union] at hv'
          cases h1 : Iris.Std.PartialMap.get? IX k with
          | none =>
            rw [h1] at hv'; simp [Option.orElse] at hv'
            cases h2 : Iris.Std.PartialMap.get? IY k with
            | none => rw [h2] at hv'; cases hv'
            | some w =>
              apply hkNotIY
              rw [mem_gmap_dom_coPset]
              exact ⟨w, h2⟩
          | some w =>
            have hkInIX : k ∈ (gmap_dom_coPset IX : CoPset) := by
              rw [mem_gmap_dom_coPset]; exact ⟨w, h1⟩
            exact hDisjPair k ⟨HX _ hkInIX, hkY⟩
    have hReserveDisj : (X \ gmap_dom_coPset IX) ## (Y \ gmap_dom_coPset IY) := by
      rintro k ⟨h1, h2⟩
      rw [CoPset.in_diff] at h1 h2
      exact hDisjPair k ⟨h1.1, h2.1⟩
    iunfold wsat
    iexists (IX ∪ IY)
    isplitl []
    · ipure_intro; exact hI_dom
    · isplitl [ISx ISy]
      · -- Combine ISx and ISy via inv_satall_split (backward direction).
        iapply (inv_satall_split IX IY hIxy_disj).2
        isplitl [ISx]
        · iexact ISx
        · iexact ISy
      · -- Combine IRx and IRy via ownI_reserve_split.
        have hCombine :
            (iprop(ownIReserve n (X \ gmap_dom_coPset IX) ∗
                   ownIReserve n (Y \ gmap_dom_coPset IY)) : iProp «Σ») ⊢
              ownIReserve n ((X ∪ Y) \ gmap_dom_coPset (IX ∪ IY)) := by
          rw [hReserveCombineEq]
          rw [ownI_reserve_split (X \ gmap_dom_coPset IX)
              (Y \ gmap_dom_coPset IY) hReserveDisj]
          exact .rfl
        iapply hCombine
        isplitl [IRx]
        · iexact IRx
        · iexact IRy

/-- `wsat n` merges from a disjoint pair. -/
@[rocq_alias wsat_merge]
theorem wsat_merge (n : Nat) (X Y : CoPset) :
    (iprop(wsat n X ∗ wsat n Y) :
      iProp «Σ») ⊢ wsat n (X ∪ Y) := by
  -- Mirrors wsat_auth_merge using the difference-union-intersection trick.
  have hX_decomp : X = (X \ Y) ∪ (X ∩ Y) := by
    ext k; rw [CoPset.in_union, CoPset.in_diff, CoPset.in_inter]
    constructor
    · intro hk; by_cases hY : k ∈ Y
      · exact .inr ⟨hk, hY⟩
      · exact .inl ⟨hk, hY⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hXdiff_inter_inter : (X \ Y) ∩ (X ∩ Y) = (∅ : CoPset) := by
    ext k
    rw [CoPset.in_inter, CoPset.in_diff, CoPset.in_inter]
    constructor
    · rintro ⟨⟨_, h1⟩, _, h2⟩; exact (h1 h2).elim
    · intro h; exact (Iris.Std.LawfulSet.mem_empty (S := CoPset) h).elim
  have hXuY_decomp : X ∪ Y = (X \ Y) ∪ Y := by
    ext k; rw [CoPset.in_union, CoPset.in_union, CoPset.in_diff]
    constructor
    · rintro (hkX | hkY)
      · by_cases hY : k ∈ Y
        · exact .inr hY
        · exact .inl ⟨hkX, hY⟩
      · exact .inr hkY
    · rintro (⟨hkX, _⟩ | hkY)
      · exact .inl hkX
      · exact .inr hkY
  have hXdiff_inter_Y : (X \ Y) ∩ Y = (∅ : CoPset) := by
    ext k; rw [CoPset.in_inter, CoPset.in_diff]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact (h1 h2).elim
    · intro h; exact (Iris.Std.LawfulSet.mem_empty (S := CoPset) h).elim
  rw [show (wsat n X : iProp «Σ») =
        wsat n ((X \ Y) ∪ (X ∩ Y)) by rw [← hX_decomp]]
  rw [Iris.BI.equiv_iff.mpr (wsat_split (X \ Y) (X ∩ Y)
        hXdiff_inter_inter)]
  rw [show (wsat n (X ∪ Y) : iProp «Σ») =
        wsat n ((X \ Y) ∪ Y) by rw [← hXuY_decomp]]
  rw [Iris.BI.equiv_iff.mpr (wsat_split (X \ Y) Y hXdiff_inter_Y)]
  iintro ⟨⟨W1, _W2⟩, W⟩
  isplitl [W1]
  · iexact W1
  · iexact W

/-! ## `wsatAuthR_alloc`: chained iterated update -/

/-- Iterated update version of `wsatAuthR_S`: from `wsat_authR n X` we can
    produce `wsat_authR n' X` plus the `n' - n`-many fresh `ownI_reserveR x X`.
    Mirrors the Coq induction on `n ≤ n'`. -/
@[rocq_alias wsat_authR_alloc]
theorem wsatAuthR_alloc (n n' : Nat) (X : CoPset) (LE : n ≤ n') :
    (wsatAuthR n X : OwnIRA α) ~~>₀
      (wsatAuthR n' X : OwnIRA α) •
        Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => ownIReserveR x X)
          (List.range' n (n' - n)) := by
  induction LE with
  | refl =>
    -- Base case: n' = n. The bigOpL is over an empty list, so equals unit.
    rw [show n - n = 0 from Nat.sub_self n]
    show (wsatAuthR n X : OwnIRA α) ~~>₀
      wsatAuthR n X •
        Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => ownIReserveR x X) []
    rw [show Iris.Algebra.bigOpL Discrete.CMRA.op
            (fun (_ : Nat) (x : Nat) => ownIReserveR x X) [] =
          (Discrete.CMRA.unit : OwnIRA α) from rfl,
        Discrete.CMRA.unit_right_id]
    exact Update.id
  | step hm IH =>
    rename_i m
    -- Inductive case: hm : n ≤ m, IH: wsat_authR n X ~~>₀ wsat_authR m X • bigOpL (range' n (m - n))
    -- wsat_authR_S: wsat_authR m X ~~>₀ wsat_authR (m+1) X • ownI_reserveR m X
    refine Update.trans IH ?_
    refine Update.trans (Update.op (wsatAuthR_S m X) Update.id) ?_
    -- Now goal: (wsat_authR (m+1) X • ownIReserveR m X) • bigOpL (range' n (m-n))
    --          ~~>₀ wsat_authR (m+1) X • bigOpL (range' n (m+1-n))
    -- Both sides equal by assoc + comm; reduce to Update.id.
    have hSub : m + 1 - n = (m - n) + 1 := Nat.sub_add_comm hm
    rw [hSub]
    rw [show (List.range' n ((m - n) + 1) : List Nat) =
            List.range' n (m - n) ++ [n + (m - n)] from List.range'_1_concat]
    have hSum : n + (m - n) = m := Nat.add_sub_of_le hm
    rw [hSum]
    rw [Iris.Algebra.BigOpL.bigOpL_snoc_eq (op := Discrete.CMRA.op)
        (Φ := fun _ x => ownIReserveR x X) (List.range' n (m - n)) m]
    -- Goal RHS: wsatAuthR (m+1) X • (bigOpL (range' n (m-n)) • ownIReserveR m X)
    -- Goal LHS: (wsatAuthR (m+1) X • ownIReserveR m X) • bigOpL (range' n (m-n))
    -- These are equal by assoc/comm; the update is identity.
    have hEq : ((wsatAuthR (m + 1) X : OwnIRA α) • ownIReserveR m X) •
                Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => ownIReserveR x X)
                  (List.range' n (m - n)) =
              (wsatAuthR (m + 1) X : OwnIRA α) •
                (Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => ownIReserveR x X)
                  (List.range' n (m - n)) • ownIReserveR m X) := by
      rw [show ((wsatAuthR (m + 1) X : OwnIRA α) • ownIReserveR m X) •
              Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => ownIReserveR x X)
                (List.range' n (m - n)) =
            (wsatAuthR (m + 1) X : OwnIRA α) •
              (ownIReserveR m X • Iris.Algebra.bigOpL Discrete.CMRA.op
                (fun _ x => ownIReserveR x X) (List.range' n (m - n)))
          from Discrete.CMRA.assoc.symm]
      rw [show ownIReserveR m X • Iris.Algebra.bigOpL Discrete.CMRA.op
                (fun _ x => ownIReserveR x X) (List.range' n (m - n)) =
            Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => ownIReserveR x X)
              (List.range' n (m - n)) • ownIReserveR m X
          from Discrete.CMRA.comm]
    rw [hEq]
    exact Update.id

/-! ## `wsatl`-related lemmas -/

/-- `wsatl (n+1) X = wsatl n X ∗ wsat n X`. -/
@[rocq_alias wsatl_S]
theorem wsatl_S (n : Nat) (X : CoPset) :
    (wsatl (n + 1) X : iProp «Σ») ⊣⊢
    iprop(wsatl n X ∗ wsat n X) := by
  unfold wsatl
  rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ]
  -- Use bigSepL_snoc directly: `[∗list] k↦y ∈ l++[x], Φ k y ⊣⊢ ... ∗ Φ l.length x`.
  -- The bigSepL_snoc form uses Φ which doesn't depend on the index, so the
  -- index-shift in the final term is harmless.
  refine .trans (Iris.BI.BigSepL.bigSepL_snoc (Φ := fun _ x =>
    wsat x X)) ?_
  -- Now goal: ([∗list] x ∈ range n, wsat) ∗ wsat n X ⊣⊢ ([∗list] x ∈ range n, wsat) ∗ wsat n X
  exact ⟨.rfl, .rfl⟩

/-- Access wsat at level n inside a wsat list. -/
@[rocq_alias wsatl_acc]
theorem wsatl_acc (n m : Nat) (X : CoPset) (LT : n < m) :
    (wsatl m X : iProp «Σ») ⊣⊢
    iprop(wsat n X ∗
      (wsat n X -∗ wsatl m X)) := by
  -- m = n + 1 + (m - n - 1)
  -- List.range m = List.range n ++ [n] ++ List.range' (n+1) (m - n - 1)
  unfold wsatl
  have hRange : List.range m =
      List.range n ++ [n] ++ List.range' (n + 1) (m - n - 1) := by
    have h : m = n + 1 + (m - n - 1) := by omega
    conv => lhs; rw [h]
    rw [List.range_eq_range', List.range_eq_range']
    rw [show List.range' 0 (n + 1 + (m - n - 1)) =
          List.range' 0 (n + 1) ++ List.range' (0 + (n + 1)) (m - n - 1) from
          List.range'_append_1.symm]
    rw [show (List.range' 0 (n + 1) : List Nat) = List.range' 0 n ++ [0 + n] from
          List.range'_1_concat]
    simp [List.append_assoc]
  rw [hRange]
  refine ⟨?_, ?_⟩
  · -- Forward: split into three parts via bigSepL_append.
    rw [Iris.BI.equiv_iff.mpr (Iris.BI.BigSepL.bigSepL_append (Φ := fun _ x =>
          wsat x X))]
    rw [Iris.BI.equiv_iff.mpr (Iris.BI.BigSepL.bigSepL_append (Φ := fun k x =>
          wsat x X))]
    -- Convert the singleton bigSepL into a single wsat by simp.
    simp only [Iris.BI.equiv_iff.mpr (Iris.BI.BigSepL.bigSepL_singleton
                (Φ := fun k x => wsat x X))]
    iintro ⟨⟨H1, Hn⟩, Hrest⟩
    isplitl [Hn]
    · iexact Hn
    · iintro Hwn
      isplitl [H1 Hwn]
      · isplitl [H1]
        · iexact H1
        · iexact Hwn
      · iexact Hrest
  · -- Backward direction: trivial - apply wand.
    iintro ⟨H1, H2⟩
    iapply H2; iexact H1

/-- `wsatl` splits over disjoint sets. By induction on n, using `wsat_split`. -/
@[rocq_alias wsatl_split]
theorem wsatl_split (n : Nat) (X Y : CoPset) (Hdisj : X ## Y) :
    (wsatl n (X ∪ Y) : iProp «Σ») ⊣⊢
    iprop(wsatl n X ∗ wsatl n Y) := by
  induction n with
  | zero =>
    -- wsatl 0 = bigSepL of empty list = emp
    refine ⟨?_, ?_⟩
    · iintro _
      isplitl []
      · iemp_intro
      · iemp_intro
    · iintro _
      iemp_intro
  | succ n IH =>
    have hHdisj : X ∩ Y = (∅ : CoPset) := by
      ext k
      rw [CoPset.in_inter]
      constructor
      · rintro ⟨hX, hY⟩; exact (Hdisj k ⟨hX, hY⟩).elim
      · intro h; exact (Iris.Std.LawfulSet.mem_empty (S := CoPset) h).elim
    -- Rewrite all wsatl (n+1) forms.
    rw [Iris.BI.equiv_iff.mpr (wsatl_S n (X ∪ Y)),
        Iris.BI.equiv_iff.mpr (wsatl_S n X),
        Iris.BI.equiv_iff.mpr (wsatl_S n Y)]
    rw [Iris.BI.equiv_iff.mpr IH]
    rw [Iris.BI.equiv_iff.mpr (wsat_split X Y hHdisj)]
    -- Now: (wsatl n X ∗ wsatl n Y) ∗ (wsat n X ∗ wsat n Y) ⊣⊢
    --      (wsatl n X ∗ wsat n X) ∗ (wsatl n Y ∗ wsat n Y)
    refine ⟨?_, ?_⟩
    · iintro ⟨⟨W1X, W1Y⟩, ⟨W2X, W2Y⟩⟩
      isplitl [W1X W2X]
      · isplitl [W1X]
        · iexact W1X
        · iexact W2X
      · isplitl [W1Y]
        · iexact W1Y
        · iexact W2Y
    · iintro ⟨⟨W1X, W2X⟩, W1Y, W2Y⟩
      isplitl [W1X W1Y]
      · isplitl [W1X]
        · iexact W1X
        · iexact W1Y
      · isplitl [W2X]
        · iexact W2X
        · iexact W2Y

/-- `wsatl` merges from a disjoint pair. Uses the difference-union-intersection
    decomposition, paralleling the Coq proof. -/
@[rocq_alias wsatl_merge]
theorem wsatl_merge (n : Nat) (X Y : CoPset) :
    (iprop(wsatl n X ∗ wsatl n Y) :
      iProp «Σ») ⊢ wsatl n (X ∪ Y) := by
  -- X = (X ∖ Y) ∪ (X ∩ Y), with disjoint parts.
  have hX_decomp : X = (X \ Y) ∪ (X ∩ Y) := by
    ext k; rw [CoPset.in_union, CoPset.in_diff, CoPset.in_inter]
    constructor
    · intro hk; by_cases hY : k ∈ Y
      · exact .inr ⟨hk, hY⟩
      · exact .inl ⟨hk, hY⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hXdiff_disj_inter : (X \ Y) ## (X ∩ Y) := by
    rintro k ⟨h1, h2⟩
    rw [CoPset.in_diff] at h1
    rw [CoPset.in_inter] at h2
    exact h1.2 h2.2
  -- X ∪ Y = (X ∖ Y) ∪ Y, with disjoint parts.
  have hXuY_decomp : X ∪ Y = (X \ Y) ∪ Y := by
    ext k; rw [CoPset.in_union, CoPset.in_union, CoPset.in_diff]
    constructor
    · rintro (hkX | hkY)
      · by_cases hY : k ∈ Y
        · exact .inr hY
        · exact .inl ⟨hkX, hY⟩
      · exact .inr hkY
    · rintro (⟨hkX, _⟩ | hkY)
      · exact .inl hkX
      · exact .inr hkY
  have hXdiff_disj_Y : (X \ Y) ## Y := by
    rintro k ⟨h1, h2⟩
    rw [CoPset.in_diff] at h1
    exact h1.2 h2
  rw [show (wsatl n X : iProp «Σ») =
        wsatl n ((X \ Y) ∪ (X ∩ Y)) by rw [← hX_decomp]]
  rw [Iris.BI.equiv_iff.mpr (wsatl_split n (X \ Y) (X ∩ Y)
        hXdiff_disj_inter)]
  rw [show (wsatl n (X ∪ Y) : iProp «Σ») =
        wsatl n ((X \ Y) ∪ Y) by rw [← hXuY_decomp]]
  rw [Iris.BI.equiv_iff.mpr (wsatl_split n (X \ Y) Y hXdiff_disj_Y)]
  iintro ⟨⟨W1, _W2⟩, W⟩
  isplitl [W1]
  · iexact W1
  · iexact W

/-- `wsatl` is monotone: from level n we can reach level n' ≥ n by allocating
    fresh slots. -/
@[rocq_alias wsatl_mon]
theorem wsatl_mon (n n' : Nat) (X : CoPset) (LE : n ≤ n') :
    (iprop(wsatAuth n X ∗ wsatl n X) : iProp «Σ») ⊢
      iprop(|==> (wsatAuth n' X ∗ wsatl n' X)) := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  iintro ⟨AU, WL⟩
  iunfold wsatAuth in AU
  have hUpd :
      (own iG.invariant_name (wsatAuthR n X) : iProp «Σ») ⊢
        iprop(|==> own iG.invariant_name ((wsatAuthR n' X : OwnIRA α) •
          Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => ownIReserveR x X)
            (List.range' n (n' - n)))) :=
    own_update («Σ» := «Σ») iG.invariant_name (wsatAuthR_alloc n n' X LE)
  imod hUpd $$ AU with AU
  ihave AU := (BIBase.Entails.of_eq (own_op iG.invariant_name
    (wsatAuthR n' X)
    (Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => ownIReserveR x X)
      (List.range' n (n' - n))))) $$ AU
  icases AU with ⟨AU, AReserve⟩
  imodintro
  iunfold wsatAuth
  isplitl [AU]
  · iexact AU
  · have hRange : List.range n' = List.range n ++ List.range' n (n' - n) := by
      rw [List.range_eq_range', List.range_eq_range']
      have h : n' = n + (n' - n) := (Nat.add_sub_of_le LE).symm
      conv => lhs; rw [h]
      rw [show List.range' 0 (n + (n' - n)) =
            List.range' 0 n ++ List.range' (0 + n) (n' - n) from
            List.range'_append_1.symm]
      simp
    iunfold wsatl
    iunfold wsatl in WL
    rw [hRange]
    rw [Iris.BI.equiv_iff.mpr (Iris.BI.BigSepL.bigSepL_append (Φ := fun _ x =>
          wsat x X))]
    isplitl [WL]
    · iexact WL
    · -- AReserve : own γ (bigOpL ... (range' n (n'-n)))
      -- big_opL_own_1: own γ bigOpL ⊢ [∗list] x, own γ (ownIReserveR x X)
      -- Then own γ (ownIReserveR x X) = ownIReserve x X (definitionally).
      -- Pointwise apply wsat_init.
      have hStep :
          (own iG.invariant_name
            (Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => ownIReserveR x X)
              (List.range' n (n' - n))) : iProp «Σ») ⊢
          Iris.BI.bigSepL (fun (_ : Nat) (x : Nat) =>
              wsat x X) (List.range' n (n' - n)) := by
        refine BI.Entails.trans (big_opL_own_1 («Σ» := «Σ»)
          iG.invariant_name (fun _ x => ownIReserveR x X)
          (List.range' n (n' - n))) ?_
        refine Iris.BI.BigSepL.bigSepL_mono_of_forall ?_
        intro k x
        show (own iG.invariant_name (ownIReserveR x X) : iProp «Σ») ⊢
              wsat x X
        exact wsat_init x X
      iapply hStep
      iexact AReserve

/-! ## `wsats`-related lemmas -/

/-- `wsats` is monotone in level. -/
@[rocq_alias wsats_mon]
theorem wsats_mon (n n' : Nat) (E : CoPset) (LE : n ≤ n') :
    (wsats n E : iProp «Σ») ⊢
      iprop(|==> wsats n' E) := by
  unfold wsats
  iintro ⟨HW, HL⟩
  iapply (wsatl_mon n n' E LE)
  isplitl [HW]
  · iexact HW
  · iexact HL

/-- `wsats` splits over disjoint sets. -/
@[rocq_alias wsats_split]
theorem wsats_split (n : Nat) (E1 E2 : CoPset) (Hdisj : E1 ## E2) :
    (wsats n (E1 ∪ E2) : iProp «Σ») ⊣⊢
    iprop(wsats n E1 ∗ wsats n E2) := by
  unfold wsats
  rw [wsat_auth_split E1 E2 n Hdisj]
  rw [Iris.BI.equiv_iff.mpr (wsatl_split n E1 E2 Hdisj)]
  refine ⟨?_, ?_⟩
  · iintro ⟨⟨A1, A2⟩, ⟨L1, L2⟩⟩
    isplitl [A1 L1]
    · isplitl [A1]
      · iexact A1
      · iexact L1
    · isplitl [A2]
      · iexact A2
      · iexact L2
  · iintro ⟨⟨A1, L1⟩, A2, L2⟩
    isplitl [A1 A2]
    · isplitl [A1]
      · iexact A1
      · iexact A2
    · isplitl [L1]
      · iexact L1
      · iexact L2

/-- `wsats` merges. -/
@[rocq_alias wsats_merge]
theorem wsats_merge (n : Nat) (E1 E2 : CoPset) :
    (iprop(wsats n E1 ∗ wsats n E2) :
      iProp «Σ») ⊢ wsats n (E1 ∪ E2) := by
  -- Mirrors wsat_auth_merge / wsatl_merge using the difference-union-intersection trick.
  have hX_decomp : E1 = (E1 \ E2) ∪ (E1 ∩ E2) := by
    ext k; rw [CoPset.in_union, CoPset.in_diff, CoPset.in_inter]
    constructor
    · intro hk; by_cases hY : k ∈ E2
      · exact .inr ⟨hk, hY⟩
      · exact .inl ⟨hk, hY⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hXdiff_disj_inter : (E1 \ E2) ## (E1 ∩ E2) := by
    rintro k ⟨h1, h2⟩
    rw [CoPset.in_diff] at h1
    rw [CoPset.in_inter] at h2
    exact h1.2 h2.2
  have hXuY_decomp : E1 ∪ E2 = (E1 \ E2) ∪ E2 := by
    ext k; rw [CoPset.in_union, CoPset.in_union, CoPset.in_diff]
    constructor
    · rintro (hkX | hkY)
      · by_cases hY : k ∈ E2
        · exact .inr hY
        · exact .inl ⟨hkX, hY⟩
      · exact .inr hkY
    · rintro (⟨hkX, _⟩ | hkY)
      · exact .inl hkX
      · exact .inr hkY
  have hXdiff_disj_Y : (E1 \ E2) ## E2 := by
    rintro k ⟨h1, h2⟩
    rw [CoPset.in_diff] at h1
    exact h1.2 h2
  rw [show (wsats n E1 : iProp «Σ») =
        wsats n ((E1 \ E2) ∪ (E1 ∩ E2)) by rw [← hX_decomp]]
  rw [Iris.BI.equiv_iff.mpr (wsats_split n (E1 \ E2) (E1 ∩ E2)
        hXdiff_disj_inter)]
  rw [show (wsats n (E1 ∪ E2) : iProp «Σ») =
        wsats n ((E1 \ E2) ∪ E2) by rw [← hXuY_decomp]]
  rw [Iris.BI.equiv_iff.mpr (wsats_split n (E1 \ E2) E2 hXdiff_disj_Y)]
  iintro ⟨⟨W1, _W2⟩, W⟩
  isplitl [W1]
  · iexact W1
  · iexact W

/-- Two `wsats` predicates at any levels witness disjointness of their sets. -/
@[rocq_alias wsats_exploit]
theorem wsats_exploit (n1 n2 : Nat) (E1 E2 : CoPset) :
    (iprop(wsats n1 E1 ∗ wsats n2 E2) :
      iProp «Σ») ⊢ iprop(⌜E1 ## E2⌝) := by
  let _ : inG (OwnIRA α) «Σ» := iG.toinvGpreS.invGpreS_I
  iintro H
  iunfold wsats in H
  icases H with ⟨⟨W1, _⟩, ⟨W2, _⟩⟩
  iunfold wsatAuth in W1
  iunfold wsatAuth in W2
  ihave %hAuthValid : iprop(⌜✓ ((wsatAuthR n1 E1 : OwnIRA α) •
      wsatAuthR n2 E2)⌝) $$ [W1 W2]
  · iapply (own_valid_2 iG.invariant_name (wsatAuthR n1 E1) (wsatAuthR n2 E2))
    isplitl [W1]
    · iexact W1
    · iexact W2
  ipure_intro
  rintro k ⟨hk1, hk2⟩
  -- Validity at the maximum level
  let m := max n1 n2
  have hm := hAuthValid m
  rw [Iris.Discrete.discreteFunLookupOp] at hm
  unfold wsatAuthR at hm
  -- At level m: wsatAuthR n1 E1 m = if m < n1 then ε else allocsAuth (·∈E1)
  --            wsatAuthR n2 E2 m = if m < n2 then ε else allocsAuth (·∈E2)
  -- Since m = max n1 n2, m ≥ n1 and m ≥ n2, so neither condition holds.
  have hm1 : ¬ m < n1 := by simp [m]; omega
  have hm2 : ¬ m < n2 := by simp [m]; omega
  rw [ite_eq_right hm1, ite_eq_right hm2] at hm
  -- hm : ✓ (allocsAuth (·∈E1) • allocsAuth (·∈E2))
  have hk := hm k
  rw [allocsUR_lookup_op] at hk
  unfold allocsAuth at hk
  rw [ite_eq_left hk1, ite_eq_left hk2] at hk
  -- hk : ✓ (some (Cinl ()) • some (Cinl ())) = ✓ some (Cinl ((Excl ()) • Excl ())) = invalid
  exact hk

/-! ## Fancy update modality `uPred_fupd` -/

/-- The fancy update modality: a step in the world satisfaction at level `b`
    over the wsat-set `E`, transitioning the enabled set from `E1` to `E2`,
    with body `P`. -/
@[rocq_alias uPred_fupd_def]
def uPred_fupd_def (b : Nat) (E E1 E2 : CoPset) (P : iProp «Σ») : iProp «Σ» :=
  iprop(wsatl b E ∗ ownE E1 o==∗
    (wsatl b E ∗ ownE E2 ∗ P))

/-- Opaque seal witness for `uPred_fupd_def`, matching Rocq's local
`uPred_fupd_aux`. -/
@[rocq_alias uPred_fupd_aux]
noncomputable opaque uPred_fupd_aux : Iris.Std.Seal (@uPred_fupd_def) :=
  ⟨@uPred_fupd_def, rfl⟩

/-- The sealed fancy-update accessor. -/
@[rocq_alias cris.uPred_fupd]
noncomputable def uPred_fupd :=
  @Iris.Std.«unseal» _ (@uPred_fupd_def) uPred_fupd_aux

@[rocq_alias uPred_fupd_eq]
def uPred_fupd_eq : @uPred_fupd = @uPred_fupd_def :=
  Iris.Std.seal_eq uPred_fupd_aux

theorem uPred_fupd_unseal (b : Nat) (E : CoPset) :
    (uPred_fupd (α := α) (β := β) b E) =
    (uPred_fupd_def (α := α) (β := β) b E) := by
  rw [uPred_fupd_eq]

/-! ## Fancy update notation `=|n,E|={E1,E2}=>` (Coq-style)

The Coq baseline exposes CRIS fancy updates through notations
`=|n,E|={E1,E2}=> P` and `P =|n,E|={E1,E2}=∗ Q`.  In Lean these notations
desugar directly to the sealed `uPred_fupd` accessor, with no intermediate
wrapper. -/

scoped syntax "=|" term "," term "|={" term "," term "}=> " term : term
scoped syntax:25 term:26 " =|" term "," term "|={" term "," term "}=∗ " term:25 : term
scoped syntax "=|" term "," term "|={" term "}=> " term : term
scoped syntax:25 term:26 " =|" term "," term "|={" term "}=∗ " term:25 : term

scoped macro_rules
  | `(iprop(=|$n,$E|={$E1,$E2}=> $P)) =>
      let gammaId := Lean.mkIdent (Lean.Name.mkSimple "Γ")
      let sigmaId := Lean.mkIdent (Lean.Name.mkSimple "Σ")
      let alphaId := Lean.mkIdent (Lean.Name.mkSimple "α")
      let betaId := Lean.mkIdent (Lean.Name.mkSimple "β")
      ``(uPred_fupd (Γ := $gammaId) («Σ» := $sigmaId) (α := $alphaId) (β := $betaId)
          $n $E $E1 $E2 iprop($P))
  | `(iprop($P =|$n,$E|={$E1,$E2}=∗ $Q)) =>
      ``(iprop($P -∗ =|$n,$E|={$E1,$E2}=> iprop($Q)))
  | `(iprop(=|$n,$E|={$E1}=> $P)) =>
      ``(iprop(=|$n,$E|={$E1,$E1}=> iprop($P)))
  | `(iprop($P =|$n,$E|={$E1}=∗ $Q)) =>
      ``(iprop($P =|$n,$E|={$E1,$E1}=∗ iprop($Q)))

/-! ## `inv` predicate (namespaced invariants) -/

/-- An invariant in namespace `N` storing proposition `p` at level `n`:
    there exists some name `i ∈ ↑N` with `ownI i p`. -/
@[rocq_alias inv_def]
def inv_def («Σ» : GRA.{u}) (α : GAT.t.{u}) {Γ : HRA.{u}}
    [subHG Γ «Σ»] [iG : invGS Γ «Σ» α]
    {n : Nat} (N : Namespace) (p : GTerm.t α n) : iProp «Σ» :=
  iprop(∃ i : Pos, ⌜i ∈ (nclose N : CoPset)⌝ ∧ ownI (iG := iG) i p)

/-- Opaque seal witness for `inv_def`, matching Rocq's local `inv_aux`. -/
@[rocq_alias inv_aux]
noncomputable opaque inv_aux : Iris.Std.Seal (@inv_def) :=
  ⟨@inv_def, rfl⟩

/-- The sealed invariant predicate.  This declaration intentionally has no
`rocq_alias` attribute because Iris' rational-number module already owns the
global alias `inv`; the Lean declaration itself preserves the exact name. -/
noncomputable def inv («Σ» : GRA.{u}) (α : GAT.t.{u}) {Γ : HRA.{u}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α]
    {n : Nat} (N : Namespace) (p : GTerm.t α n) : iProp «Σ» :=
  (@Iris.Std.«unseal» _ (@inv_def) inv_aux)
    «Σ» α (n := n) N p

omit α in
@[rocq_alias inv_eq]
def inv_eq («Σ» : GRA.{u}) (α : GAT.t.{u}) {Γ : HRA.{u}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] {n : Nat} :
    (inv (n := n) «Σ» α) = (inv_def (n := n) «Σ» α) := by
  funext N p
  change ((@Iris.Std.«unseal» _ (@inv_def) inv_aux)
      «Σ» α (n := n) N p) = inv_def «Σ» α (n := n) N p
  rw [Iris.Std.seal_eq inv_aux]

/-- Invariants are persistent.  Mirrors Coq's
    `Global Instance inv_persistent n N p : Persistent (inv n N p)`. -/
@[rocq_alias cris.inv_persistent]
instance inv_persistent {n : Nat} (N : Namespace) (p : GTerm.t α n) :
    Iris.BI.Persistent (inv «Σ» α (n := n) N p) := by
  rw [show (inv «Σ» α (n := n) N p) = inv_def «Σ» α (n := n) N p from
        congrFun (congrFun (inv_eq «Σ» α (n := n)) N) p]
  unfold inv_def
  infer_instance

/-! ## Fancy-update mixin laws

The Coq baseline bundles the six fupd laws into `BiFUpdMixin (iProp Σ)` for
the `=|n,E|={_,_}=>` modality and packs that into a `BiFUpd` instance
parameterized on `n` and `E`.  Lean's `BIFUpdate` typeclass is similar but a
single instance can't depend on values like `n, E`, so we expose the laws as
standalone theorems and assemble the same parameterized bundle below. -/

/-! ## Fancy update introduction over inclusion (`uPred_fupd_intro_subseteq`)

This is the first BiFUpdMixin field: `E2 ⊆ E1 → ⊢ |={E1,E2}=> |={E2,E1}=> emp`.
The other mixin fields follow as separate theorems. -/

/-- `=|n,E|={E1, E2}=> _ ⊢ =|n,E|={E1, E2}=> _ ∗ R`, the frame_r law. -/
theorem uPred_fupd_frame_r (b : Nat) (E E1 E2 : CoPset) (P R : iProp «Σ») :
    iprop((=|b,E|={E1,E2}=> P) ∗ R) ⊢
    =|b,E|={E1,E2}=> P ∗ R := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro ⟨Hupd, HR⟩
  iintro Hin
  imod Hupd $$ Hin with ⟨HW', HE2, HP⟩
  iapply own_bupd_intro
  isplitl [HW']
  · iexact HW'
  · isplitl [HE2]
    · iexact HE2
    · isplitl [HP]
      · iexact HP
      · iexact HR

/-- Monotonicity: if `P ⊢ Q`, then `(|={E1,E2}=> P) ⊢ (|={E1,E2}=> Q)`. -/
theorem uPred_fupd_mono (b : Nat) (E E1 E2 : CoPset) (P Q : iProp «Σ»)
    (HPQ : (P : iProp «Σ») ⊢ Q) :
    (=|b,E|={E1,E2}=> P) ⊢
    =|b,E|={E1,E2}=> Q := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro Hupd
  iintro Hin
  imod Hupd $$ Hin with ⟨HW', HE2, HP⟩
  iapply own_bupd_intro
  isplitl [HW']
  · iexact HW'
  · isplitl [HE2]
    · iexact HE2
    · iapply HPQ; iexact HP

/-- Transitivity: chained fupds collapse. -/
theorem uPred_fupd_trans (b : Nat) (E E1 E2 E3 : CoPset) (P : iProp «Σ») :
    (=|b,E|={E1,E2}=> =|b,E|={E2,E3}=> P) ⊢
    =|b,E|={E1,E3}=> P := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro Hupd
  iintro Hin
  imod Hupd $$ Hin with ⟨HW', HE2, Hupd2⟩
  iapply Hupd2
  isplitl [HW']
  · iexact HW'
  · iexact HE2

/-- Mask-frame on the right: under disjointness, framing `Ef` works. -/
theorem uPred_fupd_mask_frame_r' (b : Nat) (E E1 E2 Ef : CoPset) (P : iProp «Σ»)
    (HE1Ef : E1 ## Ef) :
    (=|b,E|={E1,E2}=> (⌜E2 ## Ef⌝ → P : iProp «Σ»)) ⊢
    =|b,E|={E1 ∪ Ef,E2 ∪ Ef}=> P := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro Hupd
  iintro ⟨HW, HEunion⟩
  -- HEunion : ownE (E1 ∪ Ef); split via ownE_op
  have hSplit : (ownE (E1 ∪ Ef) : iProp «Σ») ⊢
                iprop(ownE E1 ∗ ownE Ef) := by
    rw [ownE_op E1 Ef HE1Ef] <;> exact .rfl
  icases hSplit $$ HEunion with ⟨HE1, HEf⟩
  icombine HW HE1 as HIn
  imod Hupd $$ HIn with ⟨HW', HE2, HP⟩
  icombine HE2 HEf gives %hd
  iapply own_bupd_intro
  isplitl [HW']
  · iexact HW'
  · -- Goal: ownE (E2 ∪ Ef) ∗ P. Combine HE2 and HEf via ownE_op.
    have hMerge : iprop(ownE E2 ∗ ownE Ef : iProp «Σ») ⊢
                  ownE (E2 ∪ Ef) := by
      rw [ownE_op E2 Ef hd] <;> exact .rfl
    isplitl [HE2 HEf]
    · iapply hMerge; isplitl [HE2]
      · iexact HE2
      · iexact HEf
    · iapply HP; ipure_intro; exact hd

/-- Mask-frame on the right (no premise): `(|={E1, E2}=> P) ⊢ |={E1 ∪ Ef, E2 ∪ Ef}=> P`
    when `E1 ## Ef`.  Mirrors Coq's `fupd_mask_frame_r` (derived from
    `fupd_mask_frame_r'`). -/
theorem uPred_fupd_mask_frame_r (b : Nat) (E E1 E2 Ef : CoPset) (P : iProp «Σ»)
    (HE1Ef : E1 ## Ef) :
    (=|b,E|={E1,E2}=> P) ⊢
    =|b,E|={E1 ∪ Ef,E2 ∪ Ef}=> P := by
  refine BIBase.Entails.trans ?_
    (uPred_fupd_mask_frame_r' b E E1 E2 Ef P HE1Ef)
  apply uPred_fupd_mono
  iintro HP _
  iexact HP

/-- Mask-frame: `E1 ⊆ E → (|={E1, E2}=> |={E2 ∪ (E ∖ E1), E'}=> P) ⊢ |={E, E'}=> P`.
    Mirrors Coq's `fupd_mask_frame`. -/
theorem uPred_fupd_mask_frame (b : Nat) (Ew E E' E1 E2 : CoPset) (P : iProp «Σ»)
    (HE1 : E1 ⊆ E) :
    (=|b,Ew|={E1,E2}=> =|b,Ew|={E2 ∪ (E \ E1),E'}=> P) ⊢
    =|b,Ew|={E,E'}=> P := by
  have hDisj : E1 ## (E \ E1) := Iris.Std.LawfulSet.disjoint_diff_right
  have hUnion : E1 ∪ (E \ E1) = E := Iris.Std.LawfulSet.subset_union_diff HE1
  have hStep1 :=
    uPred_fupd_mask_frame_r b Ew E1 E2 (E \ E1)
      (iprop(=|b,Ew|={E2 ∪ (E \ E1),E'}=> P) : iProp «Σ») hDisj
  rw [hUnion] at hStep1
  refine BIBase.Entails.trans hStep1 ?_
  exact uPred_fupd_trans b Ew E (E2 ∪ (E \ E1)) E' P

@[rocq_alias fupd_intro]
theorem uPred_fupd_intro (b : Nat) (Ew E : CoPset) (P : iProp «Σ») :
    P ⊢ =|b,Ew|={E}=> P := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro HP
  iintro ⟨HW, HE⟩
  iapply own_bupd_intro
  isplitl [HW]
  · iexact HW
  · isplitl [HE]
    · iexact HE
    · iexact HP

instance from_modal_uPred_fupd (b : Nat) (Ew E : CoPset) (P : iProp «Σ») :
    Iris.ProofMode.FromModal io Iris.ProofMode.modality_id True
      (iprop(=|b,Ew|={E}=> P) : iProp «Σ»)
      (iprop(=|b,Ew|={E}=> P) : iProp «Σ»)
      P where
  from_modal := by
    simp [Iris.ProofMode.modality_id]
    exact uPred_fupd_intro (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) b Ew E P

/-- Mask intro: `E2 ⊆ E1 → ⊢ |={E1, E2}=> |={E2, E1}=> emp`. -/
theorem uPred_fupd_intro_subseteq (b : Nat) (E E1 E2 : CoPset) (HSub : E2 ⊆ E1) :
    ⊢@{iProp «Σ»} =|b,E|={E1,E2}=> =|b,E|={E2,E1}=> emp := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro ⟨HW, HE1⟩
  have hUnion : E1 = E2 ∪ (E1 \ E2) := (Iris.Std.LawfulSet.subset_union_diff HSub).symm
  have hDisj : E2 ## (E1 \ E2) := Iris.Std.LawfulSet.disjoint_diff_right
  have hLhsRw : (ownE E1 : iProp «Σ») = ownE (E2 ∪ (E1 \ E2)) :=
    congrArg (ownE) hUnion
  have hOpEq : (ownE (E2 ∪ (E1 \ E2)) : iProp «Σ») =
               iprop(ownE E2 ∗ ownE (E1 \ E2)) :=
    ownE_op E2 (E1 \ E2) hDisj
  have hSplit : (ownE E1 : iProp «Σ») ⊢ iprop(ownE E2 ∗ ownE (E1 \ E2)) := by
    rw [hLhsRw, hOpEq] <;> exact .rfl
  icases hSplit $$ HE1 with ⟨HE2, HEdiff⟩
  iapply own_bupd_intro
  isplitl [HW]
  · iexact HW
  · isplitl [HE2]
    · iexact HE2
    · iintro ⟨HW', HE2'⟩
      iapply own_bupd_intro
      isplitl [HW']
      · iexact HW'
      · have hMerge : iprop(ownE E2 ∗ ownE (E1 \ E2) : iProp «Σ») ⊢
                      ownE E1 := by
          rw [← hOpEq, ← hLhsRw] <;> exact .rfl
        isplitl [HE2' HEdiff]
        · iapply hMerge; isplitl [HE2']
          · iexact HE2'
          · iexact HEdiff
        · iemp_intro

/-- Except0 elimination: `(◇ |={E1, E2}=> P) ⊢ |={E1, E2}=> P`.  Trivial in
    CRIS since every prop is `IsExcept0`. -/
theorem uPred_fupd_except0 (b : Nat) (E E1 E2 : CoPset) (P : iProp «Σ») :
    iprop(◇ (=|b,E|={E1,E2}=> P)) ⊢
    =|b,E|={E1,E2}=> P :=
  BI.or_elim
    ((BIBase.Entails.of_eq
      (UPred.later_eq (UPred.pure False : iProp «Σ»))).trans BI.false_elim)
    .rfl

@[rocq_alias uPred_fupd_mixin]
opaque uPred_fupd_mixin (n : Nat) (E : CoPset) :
    Iris.BIFUpdateMixin (iProp «Σ»)
      (uPred_fupd (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n E) := {
  subset := fun {E1 E2} Hsub => uPred_fupd_intro_subseteq n E E1 E2 Hsub
  except0 := fun {E1 E2 P} => uPred_fupd_except0 n E E1 E2 P
  mono := fun {E1 E2 P Q} HPQ => uPred_fupd_mono n E E1 E2 P Q HPQ
  trans := fun {E1 E2 E3 P} => uPred_fupd_trans n E E1 E2 E3 P
  mask_frame_r' := fun {E1 E2 Ef P} Hdisj =>
    uPred_fupd_mask_frame_r' n E E1 E2 Ef P Hdisj
  frame_r := fun {E1 E2 P R} => uPred_fupd_frame_r n E E1 E2 P R
}

/-- The value-parameterized fancy-update bundle.  It is intentionally not a
global typeclass instance because `n` and `E` do not occur in the instance
head; clients install the chosen bundle locally, just as Rocq selects the
corresponding `Global Instance` explicitly. -/
@[rocq_alias cris.uPred_bi_fupd, reducible]
def uPred_bi_fupd (n : Nat) (E : CoPset) : Iris.BIFUpdate (iProp «Σ») :=
  Iris.BIFUpdate.ofMixin
    (uPred_fupd (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n E)
    (uPred_fupd_mixin (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n E)

@[rocq_alias cris.uPred_bi_bupd_fupd]
opaque uPred_bi_bupd_fupd (n : Nat) (Ew : CoPset) :
    @Iris.BIUpdateFUpdate (iProp «Σ») _ inferInstance
      (uPred_bi_fupd (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew) := by
  letI : Iris.BIFUpdate (iProp «Σ») :=
    uPred_bi_fupd (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew
  refine { fupd_of_bupd := ?_ }
  intro P E
  change iprop(|==> P) ⊢
    uPred_fupd (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew E E P
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro H ⟨HW, HE⟩
  imod H as HP
  iapply own_bupd_intro
  isplitl [HW]
  · iexact HW
  · isplitl [HE]
    · iexact HE
    · iexact HP

private theorem own_bupd_fupd_law (n : Nat) (Ew E : CoPset)
    (P : iProp «Σ») :
    own_bupd P ⊢
      uPred_fupd (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew E E P := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def own_bupd
  iintro H ⟨HW, HE⟩ Hadm
  imod H $$ Hadm with ⟨Hadm, HP⟩
  imodintro
  isplitl [Hadm]
  · iexact Hadm
  · isplitl [HW]
    · iexact HW
    · isplitl [HE]
      · iexact HE
      · iexact HP

@[rocq_alias uPred_bi_own_bupd_fupd]
opaque uPred_bi_own_bupd_fupd (n : Nat) (Ew : CoPset) :
    @Iris.BIUpdateFUpdate (iProp «Σ») _
      (uPred_bi_bupd_own («Σ» := «Σ»))
      (uPred_bi_fupd (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew) := by
  letI : Iris.BIUpdate (iProp «Σ») := uPred_bi_bupd_own («Σ» := «Σ»)
  letI : Iris.BIFUpdate (iProp «Σ») :=
    uPred_bi_fupd (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew
  refine { fupd_of_bupd := ?_ }
  intro P E
  change own_bupd P ⊢
    uPred_fupd (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew E E P
  exact own_bupd_fupd_law n Ew E P

/-! ## `fupd_mon`, `fupd_mon_namespace` -/

/-- Monotonicity over levels: `n ≤ m → =|n, E|={E1, E2}=> P ⊢ =|m, E|={E1, E2}=> P`. -/
@[rocq_alias fupd_mon]
theorem fupd_mon (n m : Nat) (E E1 E2 : CoPset) (P : iProp «Σ») (LE : n ≤ m) :
    (=|n,E|={E1,E2}=> P) ⊢
    =|m,E|={E1,E2}=> P := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro Hupd
  iintro ⟨HW, HE⟩
  -- Split wsatl m E into wsatl n E ∗ ([∗list] x ∈ range' n (m-n), wsat x E)
  have hRange : List.range m = List.range n ++ List.range' n (m - n) := by
    rw [List.range_eq_range', List.range_eq_range']
    have h : m = n + (m - n) := (Nat.add_sub_of_le LE).symm
    conv => lhs; rw [h]
    rw [show List.range' 0 (n + (m - n)) =
          List.range' 0 n ++ List.range' (0 + n) (m - n) from
          List.range'_append_1.symm]
    simp
  have hWsatlSplit : (wsatl m E : iProp «Σ») ⊣⊢
      iprop(wsatl n E ∗
        Iris.BI.bigSepL (fun (_ : Nat) (x : Nat) => wsat x E)
          (List.range' n (m - n))) := by
    unfold wsatl
    rw [hRange]
    exact Iris.BI.BigSepL.bigSepL_append (Φ := fun _ x => wsat x E)
  icases hWsatlSplit.1 $$ HW with ⟨HWn, HWrest⟩
  icombine HWn HE as HInputN
  imod Hupd $$ HInputN with ⟨HWn', HE2, HP⟩
  iapply own_bupd_intro
  isplitl [HWn' HWrest]
  · iapply hWsatlSplit.2
    isplitl [HWn']
    · iexact HWn'
    · iexact HWrest
  · isplitl [HE2]
    · iexact HE2
    · iexact HP

/-- Monotonicity over the namespace set:
    `Ew' ⊆ Ew → =|n, Ew'|={E1, E2}=> P ⊢ =|n, Ew|={E1, E2}=> P`. -/
@[rocq_alias fupd_mon_namespace]
theorem fupd_mon_namespace (n : Nat) (Ew Ew' E1 E2 : CoPset) (P : iProp «Σ»)
    (Hsub : Ew' ⊆ Ew) :
    (=|n,Ew'|={E1,E2}=> P) ⊢
    =|n,Ew|={E1,E2}=> P := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro Hupd
  iintro ⟨HW, HE⟩
  -- Decompose wsatl n Ew = wsatl n Ew' ∗ wsatl n (Ew \ Ew') via wsatl_split
  have hUnion : Ew = Ew' ∪ (Ew \ Ew') := (Iris.Std.LawfulSet.subset_union_diff Hsub).symm
  have hDisj : Ew' ## (Ew \ Ew') := Iris.Std.LawfulSet.disjoint_diff_right
  have hLhsRw : (wsatl n Ew : iProp «Σ») =
                wsatl n (Ew' ∪ (Ew \ Ew')) := by
    congr 1
  have hWsatlSplit :
      (wsatl n Ew : iProp «Σ») ⊣⊢
        iprop(wsatl n Ew' ∗ wsatl n (Ew \ Ew')) := by
    rw [hLhsRw]
    exact wsatl_split n Ew' (Ew \ Ew') hDisj
  icases hWsatlSplit.1 $$ HW with ⟨HWew', HWdiff⟩
  icombine HWew' HE as HInputEw'
  imod Hupd $$ HInputEw' with ⟨HWew', HE2, HP⟩
  iapply own_bupd_intro
  isplitl [HWew' HWdiff]
  · iapply hWsatlSplit.2
    isplitl [HWew']
    · iexact HWew'
    · iexact HWdiff
  · isplitl [HE2]
    · iexact HE2
    · iexact HP

/-! ## `inv_alloc` -/

/-- Allocate a fresh invariant in namespace `N` containing `GTermSem.t n p`.

Mirrors Coq's `inv_alloc {n} (p : GTerm.t n) m E Ew N : n < m → ↑N ⊆ Ew →
⟦p⟧ =|m, Ew|={E}=∗ inv n N p`. -/
@[rocq_alias cris.inv_alloc]
theorem inv_alloc {n : Nat} (p : GTerm.t α n) (m : Nat) (E Ew : CoPset) (N : Namespace)
    (LT : n < m) (Hsub : (↑N : CoPset) ⊆ Ew) :
    iprop(GTermSem.t n p) ⊢ =|m,Ew|={E}=> inv «Σ» α N p := by
  rw [show inv «Σ» α (n := n) N p = inv_def «Σ» α (n := n) N p from
        congrFun (congrFun (inv_eq «Σ» α (n := n)) N) p]
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def inv_def
  iintro HP
  iintro ⟨HW, HE⟩
  -- Apply wsatl_acc to extract wsat n
  icases (wsatl_acc n m Ew LT).1 $$ HW with ⟨HWn, HWwand⟩
  -- ↑N is setInfinite
  have hNinf : Iris.Std.LawfulSet.setInfinite (S := CoPset) (↑N) := by
    rw [← not_isFinite_setInfinite]
    exact nclose_not_finite N
  imod (wsat_ownI_alloc_gen Ew (↑N) p hNinf Hsub) $$ HWn
    with ⟨HinvE, HClose⟩
  iapply own_bupd_intro
  isplitl [HClose HP HWwand]
  · iapply HWwand
    iapply HClose
    iexact HP
  · isplitl [HE]
    · iexact HE
    · icases HinvE with ⟨%i, %Hi, HinvI⟩
      iexists i
      isplitl []
      · ipure_intro; exact Hi
      · iexact HinvI

/-! ## `inv_acc` -/

/-- Open an invariant: get `GTermSem.t n p` and a wand to close it.

Mirrors Coq's `inv_acc {n} m N p Ew E : n < m → ↑N ⊆ E → E ⊆ Ew →
inv n N p =|m, Ew|={E, E∖↑N}=∗ ⟦p⟧ ∗ (⟦p⟧ =|m, Ew|={E∖↑N, E}=∗ True)`. -/
@[rocq_alias cris.inv_acc]
theorem inv_acc {n : Nat} (m : Nat) (N : Namespace) (p : GTerm.t α n) (Ew E : CoPset)
    (LT : n < m) (HsubN : (↑N : CoPset) ⊆ E) (HsubE : E ⊆ Ew) :
    inv «Σ» α N p ⊢ =|m,Ew|={E,E \ ↑N}=>
      GTermSem.t n p ∗ (GTermSem.t n p =|m,Ew|={E \ ↑N,E}=∗ True) := by
  rw [show inv «Σ» α (n := n) N p = inv_def «Σ» α (n := n) N p from
        congrFun (congrFun (inv_eq «Σ» α (n := n)) N) p]
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def inv_def
  iintro HInv
  icases HInv with ⟨%i, %Hi, #HiP⟩
  -- Hi : i ∈ ↑N, HiP : ownI i p (intuit)
  have HiE : ({i} : CoPset) ⊆ E := by
    intro k hk
    rw [CoPset.in_singleton] at hk; subst hk
    exact HsubN _ Hi
  have HiN : ({i} : CoPset) ⊆ (↑N : CoPset) := by
    intro k hk
    rw [CoPset.in_singleton] at hk; subst hk
    exact Hi
  iintro ⟨HW, HEset⟩
  icases (wsatl_acc n m Ew LT).1 $$ HW with ⟨HWn, HWwand⟩
  -- Decompose ownE E = ownE ↑N ∗ ownE (E \ ↑N)
  have hEunion : E = ↑N ∪ (E \ ↑N) :=
    (Iris.Std.LawfulSet.subset_union_diff HsubN).symm
  have hEdisj : (↑N : CoPset) ## (E \ ↑N) := Iris.Std.LawfulSet.disjoint_diff_right
  have hElhsRw : (ownE E : iProp «Σ») = ownE (↑N ∪ (E \ ↑N)) :=
    congrArg (ownE) hEunion
  have hEopEq : (ownE (↑N ∪ (E \ ↑N)) : iProp «Σ») =
                iprop(ownE (↑N) ∗ ownE (E \ ↑N)) :=
    ownE_op (↑N : CoPset) (E \ ↑N) hEdisj
  have hEsplit : (ownE E : iProp «Σ») ⊢
                 iprop(ownE (↑N) ∗ ownE (E \ ↑N)) := by
    rw [hElhsRw, hEopEq] <;> exact .rfl
  icases hEsplit $$ HEset with ⟨HEN, HEdiff⟩
  -- Decompose ownE ↑N = ownE {i} ∗ ownE (↑N \ {i})
  have hNunion : (↑N : CoPset) = {i} ∪ (↑N \ {i}) :=
    (Iris.Std.LawfulSet.subset_union_diff HiN).symm
  have hNdisj : ({i} : CoPset) ## (↑N \ {i}) := Iris.Std.LawfulSet.disjoint_diff_right
  have hNlhsRw : (ownE (↑N : CoPset) : iProp «Σ») =
                 ownE ({i} ∪ ((↑N : CoPset) \ {i})) :=
    congrArg (ownE) hNunion
  have hNopEq : (ownE ({i} ∪ ((↑N : CoPset) \ {i})) : iProp «Σ») =
                iprop(ownE ({i} : CoPset) ∗ ownE ((↑N : CoPset) \ {i})) :=
    ownE_op ({i} : CoPset) (↑N \ {i}) hNdisj
  have hNsplit : (ownE (↑N) : iProp «Σ») ⊢
                 iprop(ownE ({i} : CoPset) ∗ ownE ((↑N : CoPset) \ {i})) := by
    rw [hNlhsRw, hNopEq] <;> exact .rfl
  icases hNsplit $$ HEN with ⟨HEi, HENrest⟩
  -- Apply wsat_ownI_open
  have hOpen :
      iprop((ownI i p ∗ wsat n Ew ∗
        ownE ({i} : CoPset)) : iProp «Σ») ⊢
      iprop(GTermSem.t n p ∗ wsat n Ew ∗ ownD i p) := by
    apply wsat_ownI_open
    exact HsubE _ (HsubN _ Hi)
  icombine HiP HWn HEi as HOpenInput
  icases hOpen $$ HOpenInput with ⟨HP, HWn', HD⟩
  -- Reassemble: wsatl m Ew via wand, ownE (E \ ↑N), GTermSem.t n p, wand to close.
  iapply own_bupd_intro
  isplitl [HWn' HWwand]
  · iapply HWwand; iexact HWn'
  · isplitl [HEdiff]
    · iexact HEdiff
    · isplitl [HP]
      · iexact HP
      · iintro HPclose
        iintro ⟨HW2, HE2set⟩
        icases (wsatl_acc n m Ew LT).1 $$ HW2 with ⟨HWn2, HWwand2⟩
        have hClose :
            iprop((wsat n Ew ∗ GTermSem.t n p ∗
              ownD i p) : iProp «Σ») ⊢
            iprop(wsat n Ew ∗ ownE ({i} : CoPset)) := by
          apply wsat_ownI_close
          exact HsubE _ (HsubN _ Hi)
        icombine HWn2 HPclose HD as HCloseInput
        icases hClose $$ HCloseInput with ⟨HWn2', HEi'⟩
        iapply own_bupd_intro
        isplitl [HWn2' HWwand2]
        · iapply HWwand2; iexact HWn2'
        · isplitl [HEi' HENrest HE2set]
          · -- Combine ownE {i} ∗ ownE (↑N \ {i}) ∗ ownE (E \ ↑N) into ownE E
            have hMergeN : iprop((ownE ({i} : CoPset) ∗
                            ownE ((↑N : CoPset) \ {i})) : iProp «Σ») ⊢
                            ownE (↑N : CoPset) := by
              rw [← hNopEq, ← hNlhsRw] <;> exact .rfl
            have hMergeE : iprop((ownE (↑N : CoPset) ∗
                            ownE (E \ ↑N)) : iProp «Σ») ⊢ ownE E := by
              rw [← hEopEq, ← hElhsRw] <;> exact .rfl
            iapply hMergeE
            isplitl [HEi' HENrest]
            · iapply hMergeN
              isplitl [HEi']
              · iexact HEi'
              · iexact HENrest
            · iexact HE2set
          · ipure_intro; trivial

/-! ## `IntoAcc` instance for `inv`

The Coq baseline uses an `SLRed n p P` premise that connects the syntactic
proposition `p` (a `GTerm.t α n`) to its semantic interpretation `P` so that
`iinv` can present a "syntactic-looking" body to the user.  In the Lean port
the `SLRed` machinery lives in `SProp.lean`, which `Invariants.lean` does not
import, so we take the simpler "use `GTermSem.t n p` directly" form: the body
exposed by the accessor is exactly `GTermSem.t n p`.  Downstream files that own
the `SLRed` apparatus (e.g. `SynInvariants.lean`) can still derive the
syntactic-looking version from this one if needed.

(In `iProp Σ`, `True ⊣⊢ emp` because the BI is `BIAffine`, so the close-wand's
`emp` codomain matches Coq's `True`.) -/

-- `IntoAcc` instance for invariants.  Mirrors Coq's `into_acc_inv`.
-- `synthInstance.checkSynthOrder false` is needed: `m`, `Ew`, `E`, `β`
-- are not determined by the head of `Pacc = inv N p` and would otherwise
-- be rejected as unconstrained out-params.
--
-- We use `iprop(emp)` as the `Pin` rather than Coq's `True` because Lean's
-- `iinv` tactic (`Iris/ProofMode/Tactics/inv.lean`) discharges
-- `hin : emp ⊢ Pin` by trying `Entails.rfl` first, which only succeeds when
-- `Pin = emp`.  In `iProp Σ` (BIAffine) `True ⊣⊢ emp`, so the choice is
-- semantically equivalent.
set_option synthInstance.checkSynthOrder false in
@[rocq_alias cris.into_acc_inv]
instance into_acc_inv (n m : Nat) (Ew E : CoPset) (N : Namespace) (p : GTerm.t α n) :
    Iris.ProofMode.IntoAcc (X := Unit) (inv «Σ» α (n := n) N p)
        (n < m ∧ (↑N : CoPset) ⊆ E ∧ E ⊆ Ew) iprop(emp)
        (fun P => iprop(=|m,Ew|={E,E \ ↑N}=> P))
        (fun P => iprop(=|m,Ew|={E \ ↑N,E}=> P))
        (fun _ : Unit => iprop(GTermSem.t n p))
        (fun _ : Unit => iprop(GTermSem.t n p))
        (fun _ : Unit => @Option.none (iProp «Σ»)) where
  into_acc := fun ⟨hLT, hSubN, hSubE⟩ => by
    -- Goal: inv N p ⊢ True -∗ accessor M1 M2 α β mγ
    -- `accessor M1 M2 α β mγ`
    --   = M1 (∃ x, α x ∗ (β x -∗ M2 (default emp (mγ x))))
    --   = ={E, E\↑N}=> (∃ _ : Unit, GTermSem.t n p ∗ (GTermSem.t n p -∗ ={E\↑N, E}=> emp))
    unfold Iris.ProofMode.accessor
    -- inv_acc: inv ⊢ ={E,E\↑N}=> (GTermSem.t n p ∗ (GTermSem.t n p -∗ ={E\↑N,E}=> True))
    have hInvAcc := inv_acc (α := α) (β := β) m N p Ew E hLT hSubN hSubE
    -- Bridge the body: `True` → `emp` in the close wand, and pack the unit-existential.
    have hBody :
        iprop(GTermSem.t n p ∗ (GTermSem.t n p =|m,Ew|={E \ ↑N,E}=∗ True)) ⊢
        iprop((∃ _ : Unit, GTermSem.t n p ∗ (GTermSem.t n p -∗
                =|m,Ew|={E \ ↑N,E}=>
                  iprop(emp))) :
              iProp «Σ») := by
      iintro ⟨HP, HClose⟩
      iexists ()
      isplitl [HP]
      · iexact HP
      · iintro HP'
        ihave HCloseRes := HClose $$ HP'
        -- HCloseRes : ={E\↑N, E}=> True; goal: ={E\↑N, E}=> emp.
        have hTE : (iprop(True) : iProp «Σ») ⊢ iprop(emp) := BI.true_emp.1
        ihave Hres := uPred_fupd_mono m Ew (E \ ↑N) E _ _ hTE $$ HCloseRes
        iexact Hres
    -- Compose: ={E, E\↑N}=> body₁ ⊢ ={E, E\↑N}=> body₂  via uPred_fupd_mono.
    have hAcc :
        inv «Σ» α (n := n) N p ⊢
        =|m,Ew|={E,E \ ↑N}=>
          (∃ _ : Unit, GTermSem.t n p ∗ (GTermSem.t n p -∗
              =|m,Ew|={E \ ↑N,E}=>
                iprop(emp)) :
            iProp «Σ») :=
      hInvAcc.trans (uPred_fupd_mono m Ew E (E \ ↑N) _ _ hBody)
    exact BI.wand_intro (BI.wand_intro ((BI.sep_elim_left.trans BI.sep_elim_right).trans hAcc))

/-! ## `winv` predicate (world invariant view)

The Coq fork uses `winv : coPset × coPset → iProp Σ` to bundle
`own_admin`, the enabled-namespace token, and an existential over wsats.
This abstraction is the bridge between the `o==∗` modality on
`own_admin` and fancy updates. -/

@[rocq_alias winv]
def winv (Ep : CoPset × CoPset) : iProp «Σ» :=
  match Ep with
  | (Ew, E) => iprop(own_admin «Σ» ∗ ownE E ∗
                ∃ n : Nat, wsats n Ew)

attribute [irreducible] winv

/-- `winv` merges via bupd, exposing disjointness of both components. -/
@[rocq_alias winv_merge]
theorem winv_merge (Ew1 Ew2 E1 E2 : CoPset) :
    iprop(winv (α := α) (β := β) (Ew1, E1) ∗
           winv (α := α) (β := β) (Ew2, E2)) ⊢
    iprop(|==> (winv (α := α) (β := β) (Ew1 ∪ Ew2, E1 ∪ E2) ∗
           ⌜Ew1 ## Ew2 ∧ E1 ## E2⌝)) := by
  unfold winv
  iintro ⟨⟨HO1, HE1, HW1⟩, _HO2, HE2, HW2⟩
  icombine HE1 HE2 gives %hEdisj
  icases HW1 with ⟨%n1, HW1'⟩
  icases HW2 with ⟨%n2, HW2'⟩
  -- Derive disjointness Ew1 ## Ew2 via wsats_exploit
  icombine HW1' HW2' as HWBoth
  ihave %hWdisj := wsats_exploit n1 n2 Ew1 Ew2 $$ HWBoth
  icases HWBoth with ⟨HW1', HW2'⟩
  -- Bring both wsats to the max level
  have hLE1 : n1 ≤ Nat.max n1 n2 := Nat.le_max_left _ _
  have hLE2 : n2 ≤ Nat.max n1 n2 := Nat.le_max_right _ _
  imod (wsats_mon n1 (Nat.max n1 n2) Ew1 hLE1) $$ HW1' with HW1'
  imod (wsats_mon n2 (Nat.max n1 n2) Ew2 hLE2) $$ HW2' with HW2'
  have hOwnE : iprop(ownE E1 ∗ ownE E2 : iProp «Σ») ⊢ ownE (E1 ∪ E2) := by
    rw [ownE_op E1 E2 hEdisj] <;> exact .rfl
  have hWsats : iprop(wsats (α := α) (β := β) (Nat.max n1 n2) Ew1 ∗
                  wsats (α := α) (β := β) (Nat.max n1 n2) Ew2) ⊢
                wsats (α := α) (β := β) (Nat.max n1 n2) (Ew1 ∪ Ew2) :=
    wsats_merge (Nat.max n1 n2) Ew1 Ew2
  imodintro
  isplitl [HO1 HE1 HE2 HW1' HW2']
  · isplitl [HO1]
    · iexact HO1
    · isplitl [HE1 HE2]
      · iapply hOwnE
        isplitl [HE1]
        · iexact HE1
        · iexact HE2
      · iexists (Nat.max n1 n2)
        iapply hWsats
        isplitl [HW1']
        · iexact HW1'
        · iexact HW2'
  · ipure_intro
    refine ⟨hWdisj, hEdisj⟩

/-- `winv` splits when both components are disjoint. -/
@[rocq_alias winv_split]
theorem winv_split (Ew1 Ew2 E1 E2 : CoPset) (HEwDisj : Ew1 ## Ew2)
    (HEDisj : E1 ## E2) :
    winv (α := α) (β := β) (Ew1 ∪ Ew2, E1 ∪ E2) ⊢
    iprop(winv (α := α) (β := β) (Ew1, E1) ∗
           winv (α := α) (β := β) (Ew2, E2)) := by
  unfold winv
  iintro ⟨HO, HE, %n, HW⟩
  -- Split own_admin
  icases (own_admin_split («Σ» := «Σ»)) $$ HO with ⟨HO1, HO2⟩
  -- Split ownE (E1 ∪ E2)
  have hOwnESplit : (ownE (E1 ∪ E2) : iProp «Σ») ⊢
      iprop(ownE E1 ∗ ownE E2) := by
    rw [ownE_op E1 E2 HEDisj] <;> exact .rfl
  icases hOwnESplit $$ HE with ⟨HE1, HE2⟩
  -- Split wsats
  icases (wsats_split n Ew1 Ew2 HEwDisj).1 $$ HW
    with ⟨HW1, HW2⟩
  isplitl [HO1 HE1 HW1]
  · isplitl [HO1]
    · iexact HO1
    · isplitl [HE1]
      · iexact HE1
      · iexists n; iexact HW1
  · isplitl [HO2]
    · iexact HO2
    · isplitl [HE2]
      · iexact HE2
      · iexists n; iexact HW2

/-! ## `ElimModal` instance for fupd-of-fupd

These mirror Coq's `elim_modal_fupd_fupd_gen` and `elim_modal_fupd_fupd_simple`.
They let `imod` of a `=|n, Ew'|={E0,E1}=> P` work inside an outer
`=|m, Ew|={E2,E3}=> Q` goal, possibly with different namespaces and masks. -/

/-- General fupd-of-fupd elimination instance.

Mirrors Coq's `elim_modal_fupd_fupd_gen`: from `=|n, Ew'|={E0, E1}=> P` and a
wand `P -∗ =|m, Ew|={E1 ∪ E2 ∖ E0, E3}=> Q` we can prove `=|m, Ew|={E2, E3}=> Q`,
provided `n ≤ m`, `E0 ⊆ E2`, and `Ew' ⊆ Ew`. -/
@[rocq_alias elim_modal_fupd_fupd_gen]
instance (priority := 10) elim_modal_fupd_fupd_gen (p : Bool) (n m : Nat)
    (Ew Ew' E0 E1 E2 E3 : CoPset) (P Q : iProp «Σ») :
    Iris.ProofMode.ElimModal (n ≤ m ∧ E0 ⊆ E2 ∧ Ew' ⊆ Ew) p io false
        (iprop(=|n,Ew'|={E0,E1}=> P) : iProp «Σ») P
        (iprop(=|m,Ew|={E2,E3}=> Q) : iProp «Σ»)
        (iprop(=|m,Ew|={E1 ∪ E2 \ E0,E3}=> Q) : iProp «Σ») where
  elim_modal := fun ⟨hLE, hSUB, hSUB2⟩ => by
    -- Goal: □?p (|={E0,E1}=> P at n,Ew') ∗ (P -∗ |={E1∪(E2∖E0),E3}=> Q at m,Ew)
    --       ⊢ |={E2,E3}=> Q at m,Ew
    refine BIBase.Entails.trans
      (BI.sep_mono_left
        (P := iprop(□?p (=|n,Ew'|={E0,E1}=> P)))
        (P' := iprop(=|n,Ew'|={E0,E1}=> P))
        (Q := iprop((P : iProp «Σ») -∗
                    =|m,Ew|={E1 ∪ E2 \ E0,E3}=> Q))
        BI.intuitionisticallyIf_elim) ?_
    -- Promote level n → m.
    refine BIBase.Entails.trans
      (BI.sep_mono_left (fupd_mon n m Ew' E0 E1 P hLE)) ?_
    -- Promote namespace Ew' ⊆ Ew.
    refine BIBase.Entails.trans
      (BI.sep_mono_left (fupd_mon_namespace m Ew Ew' E0 E1 P hSUB2)) ?_
    -- Use uPred_fupd_mask_frame to swap goal `={E2, E3}=> Q` for
    -- `={E0, E1}=> ={E1 ∪ (E2 \ E0), E3}=> Q`.
    refine BIBase.Entails.trans ?_
      (uPred_fupd_mask_frame m Ew E2 E3 E0 E1 Q hSUB)
    -- Frame the wand into the inner mask.
    refine BIBase.Entails.trans
      (uPred_fupd_frame_r m Ew E0 E1 P
        iprop((P : iProp «Σ») -∗
              =|m,Ew|={E1 ∪ E2 \ E0,E3}=> Q)) ?_
    -- Apply the wand under fupd_mono.
    exact uPred_fupd_mono m Ew E0 E1 _ _ BI.wand_elim_right

/-- Simple fupd-of-fupd elimination instance.  Mirrors Coq's
`elim_modal_fupd_fupd_simple`, derived from `elim_modal_fupd_fupd_gen` by
specialising `E0 := E1`, `Ew' := Ew`. -/
@[rocq_alias elim_modal_fupd_fupd_simple]
instance elim_modal_fupd_fupd_simple (p : Bool) (n m : Nat) (Ew E1 E2 E3 : CoPset)
    (P Q : iProp «Σ») :
    Iris.ProofMode.ElimModal (n ≤ m) p io false
        (iprop(=|n,Ew|={E1,E2}=> P) : iProp «Σ») P
        (iprop(=|m,Ew|={E1,E3}=> Q) : iProp «Σ»)
        (iprop(=|m,Ew|={E2,E3}=> Q) : iProp «Σ») where
  elim_modal := fun hLE => by
    refine BIBase.Entails.trans
      (BI.sep_mono_left (P := iprop(□?p (=|n,Ew|={E1,E2}=> P)))
        (P' := iprop(=|n,Ew|={E1,E2}=> P))
        (Q := iprop((P : iProp «Σ») -∗
                    =|m,Ew|={E2,E3}=> Q))
        BI.intuitionisticallyIf_elim) ?_
    refine BIBase.Entails.trans
      (BI.sep_mono_left (fupd_mon n m Ew E1 E2 P hLE)) ?_
    refine BIBase.Entails.trans
      (uPred_fupd_frame_r m Ew E1 E2 P
        iprop((P : iProp «Σ») -∗ =|m,Ew|={E2,E3}=> Q)) ?_
    refine BIBase.Entails.trans
      (uPred_fupd_mono m Ew E1 E2 _ _ BI.wand_elim_right) ?_
    exact uPred_fupd_trans m Ew E1 E2 E3 Q

@[rocq_alias cris.elim_acc_fupd]
instance elim_acc_fupd {X : Type _} (n : Nat) (Ew E1 E2 E : CoPset)
    (αacc βacc : X → iProp «Σ») (mγ : X → Option (iProp «Σ»)) (Q : iProp «Σ») :
    Iris.ProofMode.ElimAcc (X := X) True
      (fun P => iprop(=|n,Ew|={E1,E2}=> P))
      (fun P => iprop(=|n,Ew|={E2,E1}=> P))
      αacc βacc mγ
      (iprop(=|n,Ew|={E1,E}=> Q) : iProp «Σ»)
      (fun x => iprop(=|n,Ew|={E2}=>
        βacc x ∗ ((mγ x).getD emp -∗
          =|n,Ew|={E1,E}=> Q))) where
  elim_acc := fun _ => by
    unfold Iris.ProofMode.accessor
    iintro Hinner Hacc
    have hLE : n ≤ n := Nat.le_refl n
    imod Hacc with Hacc
    icases Hacc with ⟨%x, Hα, Hclose⟩
    ihave Hinnerx := Hinner $$ %x
    imod Hinnerx $$ Hα with ⟨Hβ, Hfin⟩
    imod Hclose $$ Hβ with Hγ
    iapply Hfin
    iexact Hγ

set_option synthInstance.checkSynthOrder false in
instance (priority := high) elim_inv_acc_fupd_with_close {X : Type _}
    {φ1 : Prop} {Pinv Pin : iProp «Σ»} {M2 : iProp «Σ» → iProp «Σ»}
    {αacc βacc : X → iProp «Σ»} {mγ : X → Option (iProp «Σ»)}
    (n m : Nat) (Ew Ew' E0 E1 E2 E3 : CoPset) (Q : iProp «Σ»)
    [hAcc : Iris.ProofMode.IntoAcc (X := X) Pinv φ1 Pin
      (fun P => iprop(=|n,Ew'|={E0,E1}=> P))
      M2 αacc βacc mγ] :
    Iris.ProofMode.ElimInv (φ1 ∧ (n ≤ m ∧ E0 ⊆ E2 ∧ Ew' ⊆ Ew)) X
      Pinv Pin αacc true
      (some (fun x => iprop(βacc x -∗ M2 ((mγ x).getD emp))))
      (iprop(=|m,Ew|={E2,E3}=> Q) : iProp «Σ»)
      (fun _ => iprop(=|m,Ew|={E1 ∪ E2 \ E0,E3}=> Q)) where
  elim_inv := by
    letI : ∀ R : iProp «Σ»,
        Iris.ProofMode.ElimModal (n ≤ m ∧ E0 ⊆ E2 ∧ Ew' ⊆ Ew) false .in false
          (iprop(=|n,Ew'|={E0,E1}=> R) : iProp «Σ») R
          (iprop(=|m,Ew|={E2,E3}=> Q) : iProp «Σ»)
          (iprop(=|m,Ew|={E1 ∪ E2 \ E0,E3}=> Q) : iProp «Σ») :=
      fun R => elim_modal_fupd_fupd_gen (Γ := Γ) (α := α) (β := β)
        false n m Ew Ew' E0 E1 E2 E3 R Q
    exact (Iris.ProofMode.elimInv_acc_with_close
      (PROP := iProp «Σ») (X := X) (φ1 := φ1)
      (φ2 := n ≤ m ∧ E0 ⊆ E2 ∧ Ew' ⊆ Ew) (Pinv := Pinv) (Pin := Pin)
      (M1 := fun P => iprop(=|n,Ew'|={E0,E1}=> P))
      (M2 := M2) (α := αacc) (β := βacc) (mγ := mγ)
      (Q := iprop(=|m,Ew|={E2,E3}=> Q))
      (Q' := iprop(=|m,Ew|={E1 ∪ E2 \ E0,E3}=> Q))).elim_inv

instance (priority := high) elim_inv_inv_fupd_with_close
    (n m : Nat) (Ew E E3 : CoPset) (N : Namespace)
    (p : GTerm.t α n) (Q : iProp «Σ») :
    Iris.ProofMode.ElimInv
      ((n < m ∧ (↑N : CoPset) ⊆ E ∧ E ⊆ Ew) ∧
        (m ≤ m ∧ E ⊆ E ∧ Ew ⊆ Ew)) Unit
      (inv «Σ» α (Γ := Γ) (n := n) N p)
      iprop(emp)
      (fun _ : Unit => iprop(GTermSem.t n p)) true
      (some (fun _ : Unit => iprop(GTermSem.t n p -∗
        =|m,Ew|={E \ (↑N : CoPset),E}=> emp)))
      (iprop(=|m,Ew|={E,E3}=> Q) : iProp «Σ»)
      (fun _ : Unit => iprop(=|m,Ew|={E \ (↑N : CoPset),E3}=> Q)) where
  elim_inv := by
    letI : Iris.ProofMode.IntoAcc (X := Unit)
        (inv «Σ» α (Γ := Γ) (n := n) N p)
        (n < m ∧ (↑N : CoPset) ⊆ E ∧ E ⊆ Ew)
        iprop(emp)
        (fun P => iprop(=|m,Ew|={E,E \ (↑N : CoPset)}=> P))
        (fun P => iprop(=|m,Ew|={E \ (↑N : CoPset),E}=> P))
        (fun _ : Unit => iprop(GTermSem.t n p))
        (fun _ : Unit => iprop(GTermSem.t n p))
        (fun _ : Unit => @Option.none (iProp «Σ»)) :=
      into_acc_inv (Γ := Γ) (α := α) (β := β) n m Ew E N p
    letI : ∀ R : iProp «Σ»,
        Iris.ProofMode.ElimModal (m ≤ m ∧ E ⊆ E ∧ Ew ⊆ Ew) false .in false
          (iprop(=|m,Ew|={E,E \ (↑N : CoPset)}=> R) : iProp «Σ») R
          (iprop(=|m,Ew|={E,E3}=> Q) : iProp «Σ»)
          (iprop(=|m,Ew|={E \ (↑N : CoPset),E3}=> Q) : iProp «Σ») :=
      fun R => {
        elim_modal := fun hΦ => by
          have hMask :
              ((E \ (↑N : CoPset)) ∪ E \ E) = (E \ (↑N : CoPset)) := by
            rw [Iris.Std.LawfulSet.diff_all, Iris.Std.LawfulSet.union_empty_right]
          have hQmask :
              (=|m,Ew|={E \ (↑N : CoPset),E3}=> Q) ⊢
              =|m,Ew|={((E \ (↑N : CoPset)) ∪ E \ E),E3}=> Q := by
            rw [hMask]
          have hWand :
              iprop(□?false R -∗
                =|m,Ew|={E \ (↑N : CoPset),E3}=> Q) ⊢
              iprop(□?false R -∗
                =|m,Ew|={((E \ (↑N : CoPset)) ∪ E \ E),E3}=> Q) :=
            BI.wand_mono_right hQmask
          refine BIBase.Entails.trans (BI.sep_mono_right hWand) ?_
          · exact (elim_modal_fupd_fupd_gen (io := .in) (Γ := Γ) (α := α) (β := β)
              false m m Ew Ew E (E \ (↑N : CoPset)) E E3 R Q).elim_modal hΦ
      }
    exact (Iris.ProofMode.elimInv_acc_with_close
      (PROP := iProp «Σ») (X := Unit)
      (φ1 := n < m ∧ (↑N : CoPset) ⊆ E ∧ E ⊆ Ew)
      (φ2 := m ≤ m ∧ E ⊆ E ∧ Ew ⊆ Ew)
      (Pinv := inv «Σ» α (Γ := Γ) (n := n) N p)
      (Pin := iprop(emp))
      (M1 := fun P => iprop(=|m,Ew|={E,E \ (↑N : CoPset)}=> P))
      (M2 := fun P => iprop(=|m,Ew|={E \ (↑N : CoPset),E}=> P))
      (α := fun _ : Unit => iprop(GTermSem.t n p))
      (β := fun _ : Unit => iprop(GTermSem.t n p))
      (mγ := fun _ : Unit => @Option.none (iProp «Σ»))
      (Q := iprop(=|m,Ew|={E,E3}=> Q))
      (Q' := iprop(=|m,Ew|={E \ (↑N : CoPset),E3}=> Q))).elim_inv

/-- `winv` of any pair can also produce an empty `winv`. -/
@[rocq_alias winv_split_empty]
theorem winv_split_empty (Ep : CoPset × CoPset) :
    winv (α := α) (β := β) Ep ⊢
    iprop(winv (α := α) (β := β) Ep ∗
           winv (α := α) (β := β) ((∅, ∅) : CoPset × CoPset)) := by
  obtain ⟨Ew, E⟩ := Ep
  have hEwSplit : Ew ∪ ∅ = Ew := by
    ext k; rw [Iris.Std.LawfulSet.mem_union]
    constructor
    · rintro (h | h)
      · exact h
      · exact (Iris.Std.LawfulSet.mem_empty (S := CoPset) h).elim
    · intro h; exact .inl h
  have hESplit : E ∪ ∅ = E := by
    ext k; rw [Iris.Std.LawfulSet.mem_union]
    constructor
    · rintro (h | h)
      · exact h
      · exact (Iris.Std.LawfulSet.mem_empty (S := CoPset) h).elim
    · intro h; exact .inl h
  have hEwDisj : Ew ## (∅ : CoPset) := by
    rintro k ⟨_, h⟩; exact (Iris.Std.LawfulSet.mem_empty (S := CoPset) h).elim
  have hEDisj : E ## (∅ : CoPset) := by
    rintro k ⟨_, h⟩; exact (Iris.Std.LawfulSet.mem_empty (S := CoPset) h).elim
  have hSplit := winv_split (α := α) (β := β) Ew (∅ : CoPset) E (∅ : CoPset)
                  hEwDisj hEDisj
  have hRw : ((Ew ∪ (∅ : CoPset), E ∪ (∅ : CoPset)) : CoPset × CoPset) = (Ew, E) := by
    rw [hEwSplit, hESplit]
  rw [hRw] at hSplit
  exact hSplit

/-! ## `winv ↔ fupd` interaction -/

/-- `winv_fupd`: a `=|n,Ew|={E1,E2}=> P` consumes `winv (Ew, E1)` to produce
    `winv (Ew, E2) ∗ P` under the bupd modality.

Mirrors Coq's `winv_fupd`, including the case split on `n < n'` (the level of
the existentially-quantified `wsats` inside `winv`). -/
@[rocq_alias winv_fupd]
theorem winv_fupd (n : Nat) (Ew E1 E2 : CoPset) (P : iProp «Σ») :
    (=|n,Ew|={E1,E2}=> P) ⊢
    iprop(winv (Ew, E1) -∗
          |==> (winv (Ew, E2) ∗ P)) := by
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def winv own_bupd
  iintro HF
  iintro ⟨HO, HE, %n', HW⟩
  -- HF : (wsatl n Ew ∗ ownE E1) -∗ own_admin -∗ |==> own_admin ∗ (wsatl n Ew ∗ ownE E2 ∗ P)
  -- HO : own_admin, HE : ownE E1, HW : wsats n' Ew
  by_cases hLT : n < n'
  · -- Case n < n'.
    -- HW = wsatAuth n' Ew ∗ wsatl n' Ew
    iunfold wsats at HW
    icases HW with ⟨HA, HL⟩
    -- Split wsatl n' Ew = wsatl n Ew ∗ rest using n' = n + (n' - n).
    have hN'_eq : n' = n + (n' - n) := (Nat.add_sub_of_le (Nat.le_of_lt hLT)).symm
    have hRange : List.range n' = List.range n ++ List.range' n (n' - n) := by
      rw [List.range_eq_range', List.range_eq_range']
      conv => lhs; rw [hN'_eq]
      rw [show List.range' 0 (n + (n' - n)) =
            List.range' 0 n ++ List.range' (0 + n) (n' - n) from
            List.range'_append_1.symm]
      simp
    have hWsatlSplit : (wsatl n' Ew : iProp «Σ») ⊣⊢
        iprop(wsatl n Ew ∗
          Iris.BI.bigSepL (fun (_ : Nat) (x : Nat) => wsat x Ew)
            (List.range' n (n' - n))) := by
      unfold wsatl
      rw [hRange]
      exact Iris.BI.BigSepL.bigSepL_append (Φ := fun _ x => wsat x Ew)
    icases hWsatlSplit.1 $$ HL with ⟨HLn, HRest⟩
    -- Apply HF to (wsatl n Ew ∗ ownE E1).
    icombine HLn HE as HInputN
    ihave HFwand := HF $$ HInputN
    ihave HFRes := HFwand $$ HO
    -- HFRes : |==> own_admin ∗ (wsatl n Ew ∗ ownE E2 ∗ P)
    imod HFRes with ⟨HOres, HLn', HE2res, HPres⟩
    -- Reconstruct winv (Ew, E2) ∗ P.
    imodintro
    isplitl [HOres HE2res HA HLn' HRest]
    · isplitl [HOres]
      · iexact HOres
      · isplitl [HE2res]
        · iexact HE2res
        · iexists n'
          unfold wsats
          isplitl [HA]
          · iexact HA
          · iapply hWsatlSplit.2
            isplitl [HLn']
            · iexact HLn'
            · iexact HRest
    · iexact HPres
  · -- Case n' ≤ n.
    have hLE : n' ≤ n := Nat.le_of_not_lt hLT
    -- Lift HW : wsats n' Ew up to wsats n Ew via wsats_mon.
    ihave HWMon := wsats_mon n' n Ew hLE $$ HW
    -- HWMon : |==> wsats n Ew. Eliminate the bupd.
    imod HWMon with HW
    iunfold wsats at HW
    icases HW with ⟨HA, HL⟩
    -- Apply HF.
    icombine HL HE as HInputN
    ihave HFwand := HF $$ HInputN
    ihave HFRes := HFwand $$ HO
    imod HFRes with ⟨HOres, HLn', HE2res, HPres⟩
    imodintro
    isplitl [HOres HE2res HA HLn']
    · isplitl [HOres]
      · iexact HOres
      · isplitl [HE2res]
        · iexact HE2res
        · iexists n
          unfold wsats
          isplitl [HA]
          · iexact HA
          · iexact HLn'
    · iexact HPres

/-! ## `ElimModal` instance for `winv`-of-fupd

`elim_winv_simple`: `imod` on `=|n, Ew|={E0, E1}=> P` lets us upgrade a
`winv (Ew, E0) ==∗ Q` goal to a `winv (Ew, E1) ==∗ Q` goal (with `P` available
in context).  Mirrors Coq's `elim_winv_simple`.

The `Ew' ⊆ Ew` premise is unused inside the body (matching the Coq baseline,
where it is also vacuous in the proof) but is kept as part of the signature
so users can specialise the namespace freely. -/

-- `synthInstance.checkSynthOrder false` is needed because `Ew'`, `n`, `P`,
-- `Q`, `β` are not determined by the head of the input modality.
set_option synthInstance.checkSynthOrder false in
@[rocq_alias elim_winv_simple]
instance elim_winv_simple (Ew Ew' E0 E1 : CoPset) (n : Nat) (P Q : iProp «Σ»)
    (p : Bool) :
    Iris.ProofMode.ElimModal (Ew' ⊆ Ew) p io false
        (iprop(=|n,Ew|={E0,E1}=> P) : iProp «Σ») P
        (iprop(winv (Ew, E0) -∗ |==> Q) : iProp «Σ»)
        (iprop(winv (Ew, E1) -∗ |==> Q) : iProp «Σ») where
  elim_modal := fun _hSub => by
    -- Goal: □?p (|={E0,E1}=> P) ∗ (P -∗ winv (Ew, E1) -∗ |==> Q)
    --       ⊢ winv (Ew, E0) -∗ |==> Q
    refine BIBase.Entails.trans
      (BI.sep_mono_left
        (P := iprop(□?p (=|n,Ew|={E0,E1}=> P)))
        (P' := iprop(=|n,Ew|={E0,E1}=> P))
        (Q := (iprop(P -∗ winv (Ew, E1) -∗ |==> Q) : iProp «Σ»))
        BI.intuitionisticallyIf_elim) ?_
    iintro ⟨HF, HK⟩
    iintro HW
    ihave HFres := winv_fupd n Ew E0 E1 P $$ HF
    -- HFres : winv (Ew, E0) -∗ |==> winv (Ew, E1) ∗ P
    ihave HBupd := HFres $$ HW
    imod HBupd with ⟨HW2, HPres⟩
    ihave HKwand := HK $$ HPres
    iapply HKwand
    iexact HW2

end -- noncomputable section

/-! ## Pure resource and `precise` (outside the inner noncomputable section,
since they don't depend on `[invGS «Σ» α]`) -/

section pure_res
universe v
variable {«Σ» : GRA.{v}} [inG OwnERA.{v} «Σ»]

open Classical in
/-- Encode a pure proposition `P` as a resource: `ε` if `P` holds, else
    a contradictory resource. -/
@[rocq_alias pure_res]
noncomputable def pure_res (P : Prop) : GRAUR «Σ» :=
  if P
  then (Discrete.CMRA.unit : GRAUR «Σ»)
  else iRes_singleton («Σ» := «Σ») base_γ
        ((OwnERA.valid CoPset.full • OwnERA.valid CoPset.full) : OwnERA.{v})

/-- The "double-full" `OwnERA` element used as the contradictory witness in
    `pure_res` when `¬ P`.  It is invalid because `CoPset.full ## CoPset.full`
    fails (e.g. `Pos.P1` lies in both). -/
private theorem pure_res_invalid_op :
    ¬ (✓ ((OwnERA.valid CoPset.full : OwnERA.{v}) •
            OwnERA.valid CoPset.full)) := by
  intro h
  have hDisj : (CoPset.full : CoPset) ## CoPset.full :=
    OwnERA.valid_op_iff_disj.{v}.mp h
  exact hDisj Pos.P1 ⟨CoPset.mem_full, CoPset.mem_full⟩

/-- `Own (pure_res P) ⊣⊢ ⌜P⌝`.  Mirrors Coq's `pure_res_spec`. -/
@[rocq_alias pure_res_spec]
theorem pure_res_spec (P : Prop) :
    (Own (pure_res («Σ» := «Σ») P) : iProp «Σ») ⊣⊢ ⌜P⌝ := by
  by_cases hP : P
  · have h_eq : pure_res («Σ» := «Σ») P = (Discrete.CMRA.unit : GRAUR «Σ») := by
      simp [pure_res, hP]
    rw [h_eq]
    constructor
    · iintro _
      ipure_intro
      exact hP
    · iintro _
      iapply Own_unit
  · have h_eq : pure_res («Σ» := «Σ») P =
                iRes_singleton («Σ» := «Σ») base_γ
                  ((OwnERA.valid CoPset.full •
                    OwnERA.valid CoPset.full) : OwnERA.{v}) := by
      simp [pure_res, hP]
    rw [h_eq]
    constructor
    · -- Forward: from `Own (iRes_singleton _ invalid)` derive `⌜P⌝`.
      -- Validity of the resource yields validity of its inner part, but the
      -- inner element is invalid (full ## full fails), so we get False.
      have hValidEntails :
          (Own (iRes_singleton («Σ» := «Σ») base_γ
                  ((OwnERA.valid CoPset.full •
                    OwnERA.valid CoPset.full) : OwnERA.{v})) : iProp «Σ») ⊢
          ⌜✓ (iRes_singleton («Σ» := «Σ») base_γ
                ((OwnERA.valid CoPset.full •
                  OwnERA.valid CoPset.full) : OwnERA.{v}))⌝ :=
        Own_valid _
      iintro Hown
      ihave %hValid := hValidEntails $$ Hown
      have hInner := iRes_singleton_valid base_γ _ hValid
      exact (pure_res_invalid_op.{v} hInner).elim
    · -- Backward: `⌜P⌝` is `False` (since `¬P`), so anything follows.
      iintro %hPure
      exact (hP hPure).elim

/-- Pure propositions are `precise`.  Mirrors Coq's `precise_pure`. -/
@[rocq_alias precise_pure]
theorem precise_pure (P : Prop) :
    ⊢@{iProp «Σ»} precise iprop(⌜P⌝) := by
  unfold precise
  imodintro
  iexists (pure_res («Σ» := «Σ») P)
  isplitl []
  · iintro Hown
    imodintro
    iapply (pure_res_spec P).1
    iexact Hown
  · iintro %hP
    imodintro
    iapply (pure_res_spec P).2
    ipure_intro
    exact hP

end pure_res

/-! ## Notes on remaining deferred items

The following lemmas remain deferred:
* `pure_res_spec`, `precise_pure` (need iProp soundness chain)
* `inv_alloc`, `inv_acc`, `into_acc_inv`, `elim_modal_fupd_*` (depend on the
  full `BIFUpdate iProp Σ` instance not yet plumbed)
* `fupd_mon`, `fupd_mon_namespace`
* `winv`, `winv_merge`, `winv_split`, `winv_split_empty`, `winv_fupd`,
  `elim_winv_simple` (need `winv` def + the `o==∗`/fupd interaction)

These are documented in `PORT-STATUS.md`. -/

end CRIS
