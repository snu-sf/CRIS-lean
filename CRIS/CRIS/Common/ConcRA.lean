/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.SProp
public import CRIS.IrisSystem.SynInvariants
public import CRIS.IrisSystem.Invariants
public import CRIS.IrisSystem.Algebra.ULift
public import CRIS.Common.StatePredicate
public import CRIS.IrisCompat.Algebra.Excl
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.Lib.ExclAuth
public import Iris.BI
public import Iris.BI.Updates
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Discrete.ExclAuth

/-! # Concurrent-events resource algebra (CRIS port)

Lean port of `theories/common/ConcRA.v`.

The Coq file defines:
* `concGpreS`/`concGS` — typeclasses pinning ghost names for the TID
  and YIELD tokens.
* `concΓ` / `concΣ` — the resource-algebra bundles
  `[excl_authUR nat; discrete_funUR (λ _ : nat, optionUR (exclR unit))]`.
* `crisG` — the master ghost-state class combining `cris_coreG` and
  `concGS`.
* The TID/YIELD assertions and the global allocation lemma `cris_alloc`.

The Lean port mirrors the Coq baseline.  As elsewhere in the CRIS-Lean
port, the `Type 0` cameras (`ExclAuthR Nat`, the `Nat`-indexed discrete
function) are universe-lifted via `ULift.{g, 0}` to fit `GRA.{g}` slots
— this is the same pattern used by `OwnERA` in `Invariants.lean`. -/

/-! ## Resource-algebra carriers

The Coq fork uses:
```coq
excl_authUR nat
discrete_funUR (λ _ : nat, optionUR (exclR unit))
```
Both live at Coq's `Set` universe.  In Lean we lift them to `Type g`
via `ULift.{g, 0}` so they fit into `GRA.{g}` slots. -/

/-- The TID resource-algebra carrier: `ExclAuthR Nat`, lifted to `Type g`. -/
@[rocq_alias TidRA]
abbrev TidRA.{g} : Type g := ULift.{g, 0} (ExclAuthR Nat)

/-- The YIELD resource-algebra carrier: `Nat → Option (Excl Unit)`,
lifted to `Type g`. -/
@[rocq_alias yieldRA]
abbrev YieldRA.{g} : Type g := ULift.{g, 0} (Nat → Option (Excl Unit))

noncomputable instance : UCMRA TidRA.{g} := inferInstance
noncomputable instance : UCMRA YieldRA.{g} := inferInstance

/-! ## Resource-algebra bundles

The Coq file uses:
```coq
Definition concΓ : HRA := #[excl_authUR nat; discrete_funUR (λ _ : nat, optionUR (exclR unit))].
Definition concΣ : GRA := #[excl_authUR nat; discrete_funUR (λ _ : nat, optionUR (exclR unit))].
```

In the Lean port we mirror these as 2-element bundles indexed by `Fin 2`.
The `«concΣ»` name uses Lean's `«»` escape because `Σ` is reserved as a
binder for sigma types. -/

/-- HRA bundle for the concurrent-events RAs (TID + YIELD).  Mirrors
Coq's `concΓ : HRA`. -/
@[reducible, rocq_alias concΓ]
noncomputable def concΓ.{g} : HRA.{g} where
  len := 2
  lookup
    | 0 => ⟨TidRA.{g}, inferInstance⟩
    | 1 => ⟨YieldRA.{g}, inferInstance⟩

/-- GRA bundle for the concurrent-events RAs (TID + YIELD).  Mirrors
Coq's `concΣ : GRA`. -/
@[reducible, rocq_alias «concΣ»]
noncomputable def «concΣ».{g} : GRA.{g} where
  len := 2
  lookup
    | 0 => ⟨TidRA.{g}, inferInstance⟩
    | 1 => ⟨YieldRA.{g}, inferInstance⟩

/-! ## Pre-S and full-S typeclasses

Coq:
```coq
Class concGpreS `{!cris_coreG Γ Σ α β τ _S _I} := {
  inG_tid :: inG (excl_authUR nat) Γ;
  inG_yield :: inG (discrete_funUR (λ _ : nat, optionUR (exclR unit))) Γ
}.
Class concGS `{!cris_coreG Γ Σ α β τ _S _I} := {
  concGS_concGpreS : concGpreS;
  tid_name : gname;
  yield_name : gname;
}.
```
-/

/-- Pre-S form: provides only the `inG` instances for TID and YIELD. -/
@[rocq_alias concGpreS]
class concGpreS.{g} («Σ» : GRA.{g}) where
  inG_tid : inG TidRA.{g} «Σ»
  inG_yield : inG YieldRA.{g} «Σ»

attribute [reducible, instance] concGpreS.inG_tid concGpreS.inG_yield

/-- Full form: pre-S + a chosen ghost name for each token. -/
@[rocq_alias concGS]
class concGS.{g} («Σ» : GRA.{g}) extends concGpreS «Σ» where
  tid_name : GName
  yield_name : GName

/-! ## `subG_concG` instance

Coq:
```coq
Global Instance subG_concG `{!cris_coreG Γ Σ α β τ _S _I} : subG concΓ Γ → concGpreS.
Proof using. solve_inG. Defined.
```

In the Lean port we provide both a Σ-side form (taking `subG concΣ «Σ»`)
and an HRA-side form (taking `subG concΓ.toGRA Γ.toGRA` and `subHG Γ «Σ»`,
matching Coq's signature).  The HRA-side form is the one used by
`cris_alloc`, mirroring the Coq lemma's `subG concΓ Γ` hypothesis. -/

/-- Helper: extract an `inG (GRA.RA «Σ₁» i) «Σ₂»` from a `subG «Σ₁» «Σ₂»` and
an index `i : gid «Σ₁»`. -/
@[reducible]
def inG_ofSubGIndex.{u} («Σ₁» : GRA.{u}) («Σ₂» : GRA.{u}) [hsub : subG «Σ₁» «Σ₂»]
    (i : gid «Σ₁») : inG (GRA.RA «Σ₁» i) «Σ₂» := by
  obtain ⟨j, hd⟩ := hsub.subG_in i
  refine ⟨j, ?_, ?_⟩
  · exact (congrArg DRA.RA hd).symm
  · have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
      intros d d' h; cases h; rfl
    exact (hcmra hd).symm

/-- Σ-side form: derive `concGpreS «Σ»` from `subG «concΣ» «Σ»`. -/
@[rocq_alias subG_concG]
noncomputable instance subG_concG («Σ» : GRA.{g}) [subG «concΣ».{g} «Σ»] :
    concGpreS «Σ» where
  inG_tid := inG_ofSubGIndex («Σ₁» := «concΣ».{g}) («Σ₂» := «Σ») 0
  inG_yield := inG_ofSubGIndex («Σ₁» := «concΣ».{g}) («Σ₂» := «Σ») 1

/-- HRA-side form (matching Coq's `subG concΓ Γ → concGpreS`): given a
`subG concΓ.toGRA Γ.toGRA` and a `subHG Γ «Σ»`, derive `concGpreS «Σ»`.
Provided as an explicit definition (not an instance) because typeclass
search cannot synthesize `Γ` from the conclusion `concGpreS «Σ»`; callers
(notably `cris_alloc`) pass `Γ` explicitly. -/
@[reducible]
noncomputable def subG_concGH (Γ : HRA.{g}) («Σ» : GRA.{g}) [subHG Γ «Σ»]
    [subG (concΓ.{g}).toGRA Γ.toGRA] : concGpreS «Σ» where
  inG_tid :=
    let _ : inG TidRA.{g} Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := (concΓ.{g}).toGRA) («Σ₂» := Γ.toGRA) 0
    in_subG_general Γ «Σ»
  inG_yield :=
    let _ : inG YieldRA.{g} Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := (concΓ.{g}).toGRA) («Σ₂» := Γ.toGRA) 1
    in_subG_general Γ «Σ»

/-! ## `crisG`: the master CRIS ghost class

Coq:
```coq
Class crisG (Γ : HRA) (Σ : GRA) (α : GAT.t) (β : GATIntp.t) (τ : TypG.t)
    (_S : subG Γ Σ) (_I : invGS Γ Σ α) := {
  cris_core : cris_coreG Γ Σ α β τ _S _I;
  cris_conc : concGS;
}.
Global Instance crisG_core `{!crisG Γ Σ α β τ _S _I} : cris_coreG Γ Σ α β τ _S _I.
Global Instance crisG_conc `{!crisG Γ Σ α β τ _S _I} : concGS.
```
-/

/-- The master CRIS ghost-state class: bundles `cris_coreG` and `concGS`. -/
@[rocq_alias crisG]
class crisG (Γ : HRA.{g+1}) («Σ» : GRA.{g+1}) (α : GAT.t.{g+1})
    (β : GATIntp.t (iProp «Σ») α) (τ : TypG.t.{g+1})
    [subHG Γ «Σ»] [invGS Γ «Σ» α] : Type (g+1) where
  cris_core : cris_coreG Γ «Σ» α β τ
  cris_conc : concGS «Σ»
  cris_state : stateGpreS «Σ»

attribute [reducible, instance] crisG.cris_core crisG.cris_conc crisG.cris_state

/-- Coq's `crisG_core` global instance: `crisG` provides `cris_coreG`.
The instance is delivered through the `crisG.cris_core` field projection
(marked `[reducible, instance]` above); this alias preserves the Coq
name for traceability. -/
@[rocq_alias crisG_core]
abbrev crisG_core {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [hcris : crisG Γ «Σ» α β τ] :
    cris_coreG Γ «Σ» α β τ := hcris.cris_core

/-- Coq's `crisG_conc` global instance: `crisG` provides `concGS`. -/
@[rocq_alias crisG_conc]
abbrev crisG_conc {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [hcris : crisG Γ «Σ» α β τ] :
    concGS «Σ» := hcris.cris_conc

/-- Coq's `crisG_state` global instance: `crisG` provides `stateGpreS`. -/
@[rocq_alias crisG_state]
abbrev crisG_state {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [hcris : crisG Γ «Σ» α β τ] :
    stateGpreS «Σ» := hcris.cris_state

/-! ## Token assertions

Coq:
```coq
Definition TidToken (tid : nat) : iProp Σ := own tid_name (◯E tid).
Arguments TidToken : simpl never.
Definition TidTokenAuth (tid : nat) : iProp Σ := own tid_name (●E tid).
Arguments TidTokenAuth : simpl never.
Definition YieldToken (tid : nat) : iProp Σ :=
  own yield_name ((λ x, if (decide (x = tid)) then Some (Excl ()) else None) : YieldRA).
Arguments YieldToken : simpl never.
Definition YieldTokenAuth (nths : nat) : iProp Σ :=
  own yield_name ((λ x, if (decide (x < nths)) then None else Some (Excl ())) : YieldRA).
```
-/

variable {«Σ» : GRA.{g}} [concGS «Σ»]

/-- The TID fragment: the unique-thread identity for the current thread. -/
@[rocq_alias TidToken]
noncomputable def TidToken (tid : Nat) : iProp «Σ» :=
  let _ : inG TidRA.{g} «Σ» := concGS.toconcGpreS.inG_tid
  own (concGS.tid_name «Σ») (⟨◯E tid⟩ : TidRA.{g})

/-- The TID authority: the global view tracking the thread identity. -/
@[rocq_alias TidTokenAuth]
noncomputable def TidTokenAuth (tid : Nat) : iProp «Σ» :=
  let _ : inG TidRA.{g} «Σ» := concGS.toconcGpreS.inG_tid
  own (concGS.tid_name «Σ») (⟨●E tid⟩ : TidRA.{g})

/-- The YIELD fragment for a thread `tid`. -/
@[rocq_alias YieldToken]
noncomputable def YieldToken (tid : Nat) : iProp «Σ» :=
  let _ : inG YieldRA.{g} «Σ» := concGS.toconcGpreS.inG_yield
  own (concGS.yield_name «Σ»)
    (⟨fun x => if x = tid then some (Excl.excl ()) else none⟩ : YieldRA.{g})

/-- The YIELD authority parameterized by total threads. -/
@[rocq_alias YieldTokenAuth]
noncomputable def YieldTokenAuth (nths : Nat) : iProp «Σ» :=
  let _ : inG YieldRA.{g} «Σ» := concGS.toconcGpreS.inG_yield
  own (concGS.yield_name «Σ»)
    (⟨fun x => if x < nths then none else some (Excl.excl ())⟩ : YieldRA.{g})

/-! ## Notations -/

/-- Notation for `TidToken`. -/
notation:20 "TID " tid => TidToken tid

/-- Notation for `YieldToken`. -/
notation:20 "YIELD " tid => YieldToken tid

/-- Notation for `TidTokenAuth`. -/
notation:20 "TIDAUTH " tid => TidTokenAuth tid

/-- Notation for `YieldTokenAuth`. -/
notation:20 "YIELDAUTH " tid => YieldTokenAuth tid

/-! ## Lemmas (full Coq-baseline proofs, adapted to Lean) -/

/-- TID fragment + authority agree on the value.  Mirrors Coq's
`iIntros "T1 T2"; iCombine "T1 T2" gives %WF%excl_auth_agree_L`. -/
@[rocq_alias TidToken_agree]
theorem TidToken_agree (tid₀ tid₁ : Nat) :
    iprop(TidToken («Σ» := «Σ») tid₀ ∗ TidTokenAuth («Σ» := «Σ») tid₁ : iProp «Σ»)
      ⊢ ⌜tid₀ = tid₁⌝ := by
  let _ : inG TidRA «Σ» := concGS.toconcGpreS.inG_tid
  unfold TidToken TidTokenAuth
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») _ (⟨◯E tid₀⟩ : TidRA) (⟨●E tid₁⟩ : TidRA)) ?_
  apply pure_mono
  intro hvalid
  -- Validity on `ULift` lifts to validity on the underlying carrier.
  have hvalid_base : ✓ ((◯E tid₀ : ExclAuthR Nat) • (●E tid₁ : ExclAuthR Nat)) := hvalid
  rw [Discrete.CMRA.comm] at hvalid_base
  exact (Iris.Discrete.ExclAuth.agree hvalid_base).symm

/-- Two TID fragments are inconsistent.  Mirrors Coq's
`iIntros "T1 T2"; iCombine "T1 T2" gives %WF%excl_auth_frag_op_valid`. -/
@[rocq_alias TidToken_both]
theorem TidToken_both (tid₀ tid₁ : Nat) :
    iprop(TidToken («Σ» := «Σ») tid₀ ∗ TidToken («Σ» := «Σ») tid₁ : iProp «Σ»)
      ⊢ ⌜False⌝ := by
  let _ : inG TidRA «Σ» := concGS.toconcGpreS.inG_tid
  unfold TidToken
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») _ (⟨◯E tid₀⟩ : TidRA) (⟨◯E tid₁⟩ : TidRA)) ?_
  apply pure_mono
  intro hvalid
  have hvalid_base : ✓ ((◯E tid₀ : ExclAuthR Nat) • (◯E tid₁ : ExclAuthR Nat)) := hvalid
  exact (Iris.Discrete.ExclAuth.frag_op_valid tid₀ tid₁).mp hvalid_base

/-- TID update: replace both fragment and authority. -/
@[rocq_alias TidToken_upd]
theorem TidToken_upd (tid₀ tid₁ ntid : Nat) :
    iprop(TidTokenAuth («Σ» := «Σ») tid₀ ∗ TidToken («Σ» := «Σ») tid₁ : iProp «Σ») ⊢
      |==> iprop(TidTokenAuth («Σ» := «Σ») ntid ∗ TidToken («Σ» := «Σ») ntid) := by
  let _ : inG TidRA «Σ» := concGS.toconcGpreS.inG_tid
  unfold TidTokenAuth TidToken
  rw [show
        (iprop(own (concGS.tid_name «Σ») (⟨●E tid₀⟩ : TidRA) ∗
              own (concGS.tid_name «Σ») (⟨◯E tid₁⟩ : TidRA)) : iProp «Σ»)
        =
        (own (concGS.tid_name «Σ») ((⟨●E tid₀⟩ : TidRA) • (⟨◯E tid₁⟩ : TidRA))) from
      (own_op (concGS.tid_name «Σ») (⟨●E tid₀⟩ : TidRA) (⟨◯E tid₁⟩ : TidRA)).symm]
  rw [show
        (iprop(own (concGS.tid_name «Σ») (⟨●E ntid⟩ : TidRA) ∗
              own (concGS.tid_name «Σ») (⟨◯E ntid⟩ : TidRA)) : iProp «Σ»)
        =
        (own (concGS.tid_name «Σ») ((⟨●E ntid⟩ : TidRA) • (⟨◯E ntid⟩ : TidRA))) from
      (own_op (concGS.tid_name «Σ») (⟨●E ntid⟩ : TidRA) (⟨◯E ntid⟩ : TidRA)).symm]
  apply own_update («Σ» := «Σ»)
  -- Lift the underlying `Iris.Discrete.ExclAuth.update` through `ULift`.
  intro mz hvalid
  let mz' : Option (ExclAuthR Nat) := mz.map ULift.down
  have hvalid' : ✓ (((●E tid₀ : ExclAuthR Nat) • (◯E tid₁ : ExclAuthR Nat)) •? mz') := by
    cases mz with
    | none => exact hvalid
    | some z =>
        change ✓ (((●E tid₀ : ExclAuthR Nat) • (◯E tid₁ : ExclAuthR Nat)) • z.down)
        exact hvalid
  obtain hupd := Iris.Discrete.ExclAuth.update tid₀ tid₁ ntid mz' hvalid'
  cases mz with
  | none => exact hupd
  | some z =>
      change ✓ (((●E ntid : ExclAuthR Nat) • (◯E ntid : ExclAuthR Nat)) • z.down)
      exact hupd

/-- Two YIELD fragments are valid only at distinct thread indices.
Mirrors Coq's `iIntros "T1 T2"; iCombine "T1 T2" gives %WF; hexploit (WF tid1)`. -/
@[rocq_alias YieldToken_both]
theorem YieldToken_both (tid₀ tid₁ : Nat) :
    iprop(YieldToken («Σ» := «Σ») tid₀ ∗ YieldToken («Σ» := «Σ») tid₁ : iProp «Σ»)
      ⊢ ⌜tid₀ ≠ tid₁⌝ := by
  let _ : inG YieldRA «Σ» := concGS.toconcGpreS.inG_yield
  unfold YieldToken
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») _
      (⟨fun x => if x = tid₀ then some (Excl.excl ()) else none⟩ : YieldRA)
      (⟨fun x => if x = tid₁ then some (Excl.excl ()) else none⟩ : YieldRA)) ?_
  apply pure_mono
  intro hvalid
  -- Validity on `ULift` reduces to validity on the underlying discrete-function RA.
  have hvalid_base :
      ✓ (((fun x => if x = tid₀ then some (Excl.excl ()) else none) :
            Nat → Option (Excl Unit)) •
         ((fun x => if x = tid₁ then some (Excl.excl ()) else none) :
            Nat → Option (Excl Unit))) := hvalid
  intro heq
  subst heq
  have h := hvalid_base tid₀
  simp at h
  exact h

/-- Generate a fresh YIELD token from the authority.  Mirrors Coq's
`iIntros "T". rewrite -own_op. … rewrite EQ. iFrame.` -/
@[rocq_alias YieldToken_gen]
theorem YieldToken_gen (nths : Nat) :
    iprop(YieldTokenAuth («Σ» := «Σ») nths : iProp «Σ»)
      ⊢ iprop(YieldTokenAuth («Σ» := «Σ») (nths + 1) ∗ YieldToken («Σ» := «Σ») nths) := by
  let _ : inG YieldRA «Σ» := concGS.toconcGpreS.inG_yield
  unfold YieldTokenAuth YieldToken
  rw [show
        (iprop(own (concGS.yield_name «Σ»)
              (⟨fun x => if x < nths + 1 then none else some (Excl.excl ())⟩ : YieldRA) ∗
            own (concGS.yield_name «Σ»)
              (⟨fun x => if x = nths then some (Excl.excl ()) else none⟩ : YieldRA))
          : iProp «Σ»)
        =
        own (concGS.yield_name «Σ»)
          ((⟨fun x => if x < nths + 1 then none else some (Excl.excl ())⟩ : YieldRA) •
            (⟨fun x => if x = nths then some (Excl.excl ()) else none⟩ : YieldRA)) from
      (own_op (concGS.yield_name «Σ») _ _).symm]
  -- Underlying equation: the original `nths`-form authority IS the operation of the
  -- two pieces.  We prove this by funext + cases on the underlying discrete function.
  have heq :
      (⟨fun x => if x < nths then none else some (Excl.excl ())⟩ : YieldRA) =
      ((⟨fun x => if x < nths + 1 then none else some (Excl.excl ())⟩ : YieldRA) •
        (⟨fun x => if x = nths then some (Excl.excl ()) else none⟩ : YieldRA)) := by
    show ULift.up _ = ULift.up _
    congr 1
    funext x
    show (if x < nths then none else some (Excl.excl ())) =
         (if x < nths + 1 then none else some (Excl.excl ())) •
         (if x = nths then some (Excl.excl ()) else none)
    rcases Nat.lt_trichotomy x nths with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, Nat.ne_of_lt h, Iris.Option.op_none_left_id]
    · simp [Iris.Option.op_none_left_id]
    · simp [Nat.not_lt_of_ge h.le, Nat.not_lt_of_ge h, Nat.ne_of_gt h,
        Iris.Option.op_none_right_id]
  rw [heq]

/-! ## Global allocation lemma

Coq's `cris_alloc` allocates the full CRIS state plus initial TID/YIELD
tokens via `inv_instances.winv_alloc`:

```coq
Lemma cris_alloc `{!invGpreS Γ Σ inv_instances.α, Hsub: !subG Γ Σ, Hconc: !subG concΓ Γ} :
  ⊢ o=> ∃ (Hinv : invGS Γ Σ inv_instances.α) (β : @GATIntp.t (iProp Σ) inv_instances.α) τ
          (Hcris : @crisG Γ Σ inv_instances.α β τ Hsub Hinv),
    @winv _ _ inv_instances.α _ _ _ (⊤, ⊤) ∗
    @TidToken _ _ inv_instances.α _ _ _ _ _ 0 ∗
    @YieldToken _ _ inv_instances.α _ _ _ _ _ 0 ∗
    @TidTokenAuth _ _ inv_instances.α _ _ _ _ _ 0 ∗
    @YieldTokenAuth _ _ inv_instances.α _ _ _ _ _ 1.
```
-/

/-- The full `cris_alloc` lemma: allocate the CRIS resources and produce
the initial TID/YIELD authority + token plus the world-invariant. -/
@[rocq_alias cris_alloc]
theorem cris_alloc {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}}
    [hpre : invGpreS Γ «Σ» (inv_instances.α (Γ := Γ))]
    [Hsub : subHG Γ «Σ»] [Hconc : subG (concΓ.{g+1}).toGRA Γ.toGRA]
    [Hstate : subG «stateΣ».{g} «Σ»] :
    ⊢@{iProp «Σ»} o=> ∃ (Hinv : invGS Γ «Σ» (inv_instances.α (Γ := Γ)))
        (β : GATIntp.t (iProp «Σ») (inv_instances.α (Γ := Γ)))
        (τ : TypG.t.{g+1}),
        ∃ (_Hcris : crisG Γ «Σ» (inv_instances.α (Γ := Γ)) β τ),
          winv (Γ := Γ) («Σ» := «Σ») (α := inv_instances.α (Γ := Γ)) (β := β)
            (iG := Hinv) (⊤, ⊤) ∗
          TidToken («Σ» := «Σ») 0 ∗
          YieldToken («Σ» := «Σ») 0 ∗
          TidTokenAuth («Σ» := «Σ») 0 ∗
          YieldTokenAuth («Σ» := «Σ») 1 := by
  -- 1. Allocate the world-invariant via `inv_instances.winv_alloc`.
  imod (inv_instances.winv_alloc (Γ := Γ) («Σ» := «Σ»))
    as (Hinv τ' β' hCore) HW
  -- 2. Allocate the TID auth+frag pair.
  let instTID : inG TidRA «Σ» := concGpreS.inG_tid (self := subG_concGH Γ «Σ»)
  imod (own_alloc («Σ» := «Σ»)
    (A := TidRA)
    (iA := instTID)
    (a := ((⟨●E (0 : Nat)⟩ : TidRA) • (⟨◯E (0 : Nat)⟩ : TidRA)))
    (by
      show ✓ ((●E (0 : Nat) : ExclAuthR Nat) • (◯E (0 : Nat) : ExclAuthR Nat))
      exact Iris.Discrete.ExclAuth.valid 0)) as (γt) HT
  -- 3. Allocate the YIELD authority + initial fragment.
  let instYIELD : inG YieldRA «Σ» := concGpreS.inG_yield (self := subG_concGH Γ «Σ»)
  imod (own_alloc («Σ» := «Σ»)
    (A := YieldRA)
    (iA := instYIELD)
    (a := ((⟨fun x => if x = 0 then some (Excl.excl ()) else none⟩ : YieldRA) •
           (⟨fun x => if x < 1 then none else some (Excl.excl ())⟩ : YieldRA)))
    (by
      show ✓ (((fun x => if x = 0 then some (Excl.excl ()) else none) :
                Nat → Option (Excl Unit)) •
              ((fun x => if x < 1 then none else some (Excl.excl ())) :
                Nat → Option (Excl Unit)))
      intro x
      show ✓ ((if x = 0 then some (Excl.excl ()) else none) •
              (if x < 1 then none else some (Excl.excl ())))
      by_cases h : x = 0
      · subst h; trivial
      · have h' : ¬ x < 1 :=
          fun hx => h (Nat.lt_one_iff.mp hx)
        simp [h, h']
        trivial)) as (γy) HY
  -- 4. Construct the `concGS` and `crisG` instances.
  let hConcG : concGS «Σ» :=
    { toconcGpreS := subG_concGH Γ «Σ»
      tid_name := γt
      yield_name := γy }
  let hState : stateGpreS «Σ» := subG_stateGpreS «Σ»
  let hCris : crisG Γ «Σ» (inv_instances.α (Γ := Γ)) β' τ' :=
    { cris_core := hCore
      cris_conc := hConcG
      cris_state := hState }
  -- 5. Assemble the conclusion.
  iapply own_bupd_intro
  iexists Hinv
  iexists β'
  iexists τ'
  iexists hCris
  -- Decompose the TID and YIELD allocations into auth + fragment via `IntoSep`
  -- (`own γ (a • b)` splits into `own γ a ∗ own γ b`).
  ihave HT := (BIBase.Entails.of_eq (own_op γt
    (⟨●E (0 : Nat)⟩ : TidRA)
    (⟨◯E (0 : Nat)⟩ : TidRA))) $$ HT
  icases HT with ⟨HTauth, HTfrag⟩
  ihave HY := (BIBase.Entails.of_eq (own_op γy
    (⟨fun x => if x = 0 then some (Excl.excl ()) else none⟩ : YieldRA)
    (⟨fun x => if x < 1 then none else some (Excl.excl ())⟩ : YieldRA))) $$ HY
  icases HY with ⟨HYfrag, HYauth⟩
  isplitl [HW]
  · iexact HW
  · isplitl [HTfrag]
    · -- `TidToken 0` with the constructed concGS unfolds to `own γt ⟨◯E 0⟩`.
      unfold TidToken
      iexact HTfrag
    · isplitl [HYfrag]
      · -- `YieldToken 0`
        unfold YieldToken
        iexact HYfrag
      · isplitl [HTauth]
        · -- `TidTokenAuth 0`
          unfold TidTokenAuth
          iexact HTauth
        · -- `YieldTokenAuth 1`
          unfold YieldTokenAuth
          iexact HYauth

end CRIS
