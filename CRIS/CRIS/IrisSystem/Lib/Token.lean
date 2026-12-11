/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisCompat.Algebra.Excl
public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Updates
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.SProp
public import CRIS.IrisSystem.BaseLogic.Derived
public import CRIS.IrisSystem.BaseLogic.Bi
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Unique tokens (CRIS port)

Lean port of `theories/iris_system/lib/token.v`.  The Coq file provides a
`token γ` assertion built on `excl unit`, with the property that two
tokens at the same name are inconsistent.

This file ports the full Coq library: the `tokenG` typeclass, the
`token`/`token_alloc`/`token_exclusive` lemmas, the `CombineSepGives`
instance, and the syntactic-sProp wiring (`syn_token`, `SLRed` instance).
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.ProofMode

noncomputable section

/-- The CMRA we need: `excl unit`. -/
@[rocq_alias cris.tokenG]
class tokenG («Σ» : GRA) where
  token_inG : inG (Excl Unit) «Σ»

attribute [reducible, instance] tokenG.token_inG

variable {«Σ» : GRA} [tokenG «Σ»]

/-- The pre-allocated GRA singleton: `Excl Unit`. -/
@[reducible, rocq_alias «tokenΣ»]
def «tokenΣ» : GRA where
  len := 1
  lookup _ := ⟨Excl Unit, inferInstance⟩

@[rocq_alias «subG_tokenΣ»]
instance «subG_tokenΣ» («Σ» : GRA) [h : subG «tokenΣ» «Σ»] : tokenG «Σ» where
  token_inG := by
    obtain ⟨j, hd⟩ := h.subG_in 0
    refine { inG_id := j, inG_prf := ?_, inG_heq := ?_ }
    · exact (congrArg DRA.RA hd).symm
    · have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
        intros d d' h; cases h; rfl
      exact (hcmra hd).symm

/-- Unsealed body of the token assertion. -/
@[rocq_alias token_def]
def token_def (γ : GName) : iProp «Σ» :=
  own γ (Excl.excl (α := Unit) ())

@[rocq_alias token_aux]
noncomputable opaque token_aux : Iris.Std.Seal (@token_def) :=
  ⟨@token_def, rfl⟩

/-- The sealed token assertion. -/
@[rocq_alias token]
def token (γ : GName) : iProp «Σ» :=
  (@Iris.Std.«unseal» _ (@token_def) token_aux) γ

@[rocq_alias token_unseal]
def token_unseal : @token = @token_def := by
  funext «Σ» inst γ
  change (@Iris.Std.«unseal» _ (@token_def) token_aux) γ = token_def γ
  rw [Iris.Std.seal_eq token_aux]

section lemmas

/-- Token allocation: under the `o=>` modality we can produce a fresh token. -/
@[rocq_alias cris.token_alloc]
theorem token_alloc :
    ⊢@{iProp «Σ»} o=> ∃ γ : GName, token γ := by
  rw [token_unseal]
  unfold token_def
  iapply own_alloc
  trivial

/-- Two tokens at the same name are inconsistent (sep-form lemma). -/
theorem token_exclusive_sep (γ : GName) :
    (iprop(token («Σ» := «Σ») γ ∗ token («Σ» := «Σ») γ) : iProp «Σ») ⊢
      iprop(False) := by
  rw [token_unseal]
  unfold token_def
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ (Excl.excl (α := Unit) ()) (Excl.excl ())) ?_
  apply pure_mono
  exact fun hv => (Iris.Discrete.Excl.excl_exclusive (x := Excl.excl ())).exclusive_l (Excl.excl ()) hv

/-- Two tokens at the same name are inconsistent. -/
@[rocq_alias cris.token_exclusive]
theorem token_exclusive (γ : GName) :
    ⊢@{iProp «Σ»} iprop(token γ -∗ token γ -∗ False) := by
  iintro Htok1 Htok2
  iapply (token_exclusive_sep («Σ» := «Σ») γ)
  isplitl [Htok1]
  · iexact Htok1
  · iexact Htok2

/-- The `CombineSepGives` instance: combining two tokens yields `False`. -/
@[rocq_alias cris.token_combine_gives]
instance token_combine_gives (γ : GName) :
    CombineSepGives (token («Σ» := «Σ») γ) (token («Σ» := «Σ») γ)
      (iprop(False) : iProp «Σ») where
  combine_sep_gives :=
    BIBase.Entails.trans (token_exclusive_sep («Σ» := «Σ») γ) persistently_pure.2

/-- `Timeless (token γ)` (universal in CRIS). -/
@[rocq_alias cris.token_timeless]
instance token_timeless (γ : GName) :
    Iris.BI.Timeless (token («Σ» := «Σ») γ) :=
  CRIS.UPred.upred_timeless _

end lemmas

/-! ## Lifting tokenG through HRA / subHG -/

@[rocq_alias «subG_tokenΓ»]
instance «subG_tokenΓ» {Γ : HRA} [subG «tokenΣ» Γ.toGRA] : tokenG Γ.toGRA :=
  «subG_tokenΣ» Γ.toGRA

/-- The Coq instance `subHG_token` lifts `tokenG Γ` to `tokenG Σ` via
`subHG Γ Σ`.  In Lean, instance resolution cannot find `Γ` from the goal
`tokenG Σ`, so this is exposed as a `def` callable explicitly when needed. -/
@[reducible, rocq_alias subHG_token]
def subHG_token {Γ : HRA} {«Σ» : GRA} [subHG Γ «Σ»] (_TG : tokenG Γ.toGRA) :
    tokenG «Σ» where
  token_inG := in_subG_general Γ «Σ» (M := Excl Unit)

/-- FIXME: Ideally automatic, but unification of HRA and GRA is problematic. -/
@[rocq_alias inGΓ_token]
instance inGΓ_token {Γ : HRA} [_TG : tokenG Γ.toGRA] : inG (Excl Unit) Γ.toGRA :=
  _TG.token_inG

/-! ## Syntactic token

The Coq side defines `syn_token γ := sown γ (Excl ())`, with `SLRed` instance
`token_red` showing the syntactic and semantic forms agree. -/

namespace SynToken

variable {α : GAT.t} {Γ : HRA} {«Σ» : GRA}
variable [hsub : subHG Γ «Σ»] [SPropiProp.synG Γ α]
variable [β : GATIntp.t (iProp «Σ») α] [SPropiProp.semG Γ α «Σ» β]
variable [TG : tokenG Γ.toGRA]

/-- Syntactic version of `token`: `sown γ (Excl ())`. -/
@[rocq_alias syn_token]
def syn_token {n : level} (γ : GName) : GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := Excl Unit) (INM := inGΓ_token (Γ := Γ)) γ (Excl.excl (α := Unit) ())

/-- Reduction: `⟦syn_token γ⟧ ⊣⊢ token γ` (with `tokenG Σ` lifted via
`subHG_token`). -/
@[rocq_alias token_red]
instance token_red (n : level) (γ : GName) :
    SLRed n (syn_token (Γ := Γ) (α := α) (n := n) γ)
      (let _ : tokenG «Σ» := subHG_token TG
       (token («Σ» := «Σ») γ : iProp «Σ»)) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_token (Γ := Γ) γ) : iProp «Σ») ⊣⊢ _
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
                (M := Excl Unit) (INM := inGΓ_token (Γ := Γ)) n γ
                (Excl.excl (α := Unit) ())).sl_red
    rw [token_unseal]
    unfold token_def
    exact h

end SynToken

end -- noncomputable section

end CRIS
