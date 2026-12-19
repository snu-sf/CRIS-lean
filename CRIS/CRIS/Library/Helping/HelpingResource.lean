/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingHeader
public import CRIS.Common.ConcRA
public import CRIS.IrisSystem.SynInvariants
public import CRIS.IrisCompat.Algebra.Excl
public import CRIS.IrisCompat.Algebra.Lib.GMapView
public import CRIS.IrisCompat.Algebra.QpFrac
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Public Helping resources

Lean port of `library/helping/HelpingResource.v`.
-/

namespace CRIS

open Iris hiding Qp DFrac Agree
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode

set_option linter.unusedVariables false

noncomputable section

/-! ## Ghost-state classes -/

/-- The unique-token resource used by the cancellable helping invariant. -/
@[rocq_alias helpingTokenRA]
abbrev helpingTokenRA.{g} : Type (g+2) :=
  ULift.{g+2,0} (Iris.Discrete.Excl Unit)

/-- Resource algebra for the helping request map. -/
@[rocq_alias helpingMapRA]
abbrev helpingMapRA.{g} : Type (g+2) :=
  ULift.{g+2,g+1} (GMapView.GMapViewUR Qp Nat (Agree help_state.{g}))

/-- Resource algebra for the helping module: enabled invariant masks plus request map. -/
@[rocq_alias helpingRA]
abbrev helpingRA.{g} : Type (g+2) :=
  Option OwnERA.{g+2} × Option helpingMapRA.{g}

@[rocq_alias helpingGpreS]
class helpingGpreS.{g} («Σ» : GRA.{g+2}) where
  helping_inG : inG helpingRA.{g} «Σ»
  tokenG : inG helpingTokenRA.{g} «Σ»

attribute [reducible, instance] helpingGpreS.helping_inG helpingGpreS.tokenG

@[rocq_alias helpingGS]
class helpingGS.{g} («Σ» : GRA.{g+2}) extends helpingGpreS.{g} «Σ» where
  help_name : GName

@[reducible, rocq_alias helpingΓ]
noncomputable def helpingΓ.{g} : HRA.{g+2} where
  len := 2
  lookup
    | 0 => ⟨helpingRA.{g}, inferInstance⟩
    | 1 => ⟨helpingTokenRA.{g}, inferInstance⟩

@[rocq_alias subG_helpingpreS]
instance subG_helpingpreS.{g} («Σ» : GRA.{g+2})
    [subG (helpingΓ.{g}).toGRA «Σ»] : helpingGpreS.{g} «Σ» where
  helping_inG := inG_ofSubGIndex («Σ₁» := (helpingΓ.{g}).toGRA) («Σ₂» := «Σ») 0
  tokenG := inG_ofSubGIndex («Σ₁» := (helpingΓ.{g}).toGRA) («Σ₂» := «Σ») 1

/-- Lift helping pre-state from the syntactic heap `Γ` through `subHG Γ Σ`. -/
@[reducible]
noncomputable def subHG_helpingGpreS.{g} {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
    [subHG Γ «Σ»] (_HG : helpingGpreS.{g} Γ.toGRA) : helpingGpreS.{g} «Σ» where
  helping_inG := in_subG_general Γ «Σ» (M := helpingRA.{g})
  tokenG := in_subG_general Γ «Σ» (M := helpingTokenRA.{g})

/-- Lift a full helping ghost-state instance through `subHG Γ Σ`, preserving the ghost name. -/
@[reducible]
noncomputable def subHG_helpingGS.{g} {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
    [subHG Γ «Σ»] (_HG : helpingGS.{g} Γ.toGRA) : helpingGS.{g} «Σ» where
  tohelpingGpreS := subHG_helpingGpreS _HG.tohelpingGpreS
  help_name := _HG.help_name

/-- FIXME: Ideally automatic, but unification of HRA and GRA is problematic. -/
@[rocq_alias inGΓ_helping]
instance inGΓ_helping.{g} {Γ : HRA.{g+2}} [_HG : helpingGpreS.{g} Γ.toGRA] :
    inG helpingRA.{g} Γ.toGRA :=
  _HG.helping_inG

@[rocq_alias inGΓ_helpingToken]
instance inGΓ_helpingToken.{g} {Γ : HRA.{g+2}} [_HG : helpingGpreS.{g} Γ.toGRA] :
    inG helpingTokenRA.{g} Γ.toGRA :=
  _HG.tokenG

namespace HelpingResources

variable {«Σ» : GRA.{g+2}} [hhelp : helpingGS.{g} «Σ»]

include hhelp

def helpFragR (reqid : Nat) (df : DFrac Qp) (st : help_state.{g}) :
  helpingRA.{g} :=
  ((none : Option OwnERA.{g+2}),
    some (ULift.up
      (GMapView.frag (F := Qp) reqid df (Agree.toAgree st) :
        GMapView.GMapViewUR Qp Nat (Agree help_state.{g}))))

/-- Lean representation helper for the cancellable-invariant mask ownership. -/
def hinvOwnER (E : CoPset) : helpingRA.{g} :=
  (some (OwnERA.valid E : OwnERA.{g+2}), (none : Option helpingMapRA.{g}))

@[rocq_alias Help]
def Help (reqid : Nat) (df : DFrac Qp) (st : help_state.{g}) : iProp «Σ» :=
  let _ : inG helpingRA.{g} «Σ» :=
    (inferInstance : helpingGS.{g} «Σ»).tohelpingGpreS.helping_inG
  own (inferInstance : helpingGS.{g} «Σ»).help_name (helpFragR reqid df st)

@[rocq_alias HelpPend]
def HelpPend (reqid : Nat) (N : Option Namespace) (arg : SAny.t.{g}) : iProp «Σ» :=
  Help (hhelp := hhelp) reqid (DFrac.own (1 : Qp)) (help_state.Pend N arg)

@[rocq_alias HelpDone]
def HelpDone (reqid : Nat) (ret : SAny.t.{g}) : iProp «Σ» :=
  Help (hhelp := hhelp) reqid DFrac.discard (help_state.Done ret)

section Syn

variable {α : GAT.t.{g+2}} {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
variable [hsub : subHG Γ «Σ»] [SPropiProp.synG Γ α]
variable [β : GATIntp.t (iProp «Σ») α] [SPropiProp.semG Γ α «Σ» β]
variable [hhelpΓ : helpingGS.{g} Γ.toGRA]

@[rocq_alias syn_Help]
def syn_Help {n : level} (reqid : Nat) (df : DFrac Qp) (st : help_state.{g}) :
    GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := helpingRA.{g}) (INM := inGΓ_helping (Γ := Γ))
    (inferInstance : helpingGS.{g} Γ.toGRA).help_name (helpFragR reqid df st)

@[rocq_alias SLRed_Help]
instance SLRed_Help (n : level) (reqid : Nat) (df : DFrac Qp) (st : help_state.{g}) :
    SLRed n (syn_Help (Γ := Γ) (α := α) (n := n) reqid df st)
      (let _ : helpingGS.{g} «Σ» := subHG_helpingGS hhelpΓ
       (Help (hhelp := inferInstance) reqid df st : iProp «Σ»)) where
  sl_red := by
    show (GTermSem.t (β := β) n
        (syn_Help (Γ := Γ) (α := α) reqid df st) : iProp «Σ») ⊣⊢ _
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := helpingRA.{g}) (INM := inGΓ_helping (Γ := Γ)) n
      (inferInstance : helpingGS.{g} Γ.toGRA).help_name (helpFragR reqid df st)).sl_red
    unfold Help
    exact h

@[rocq_alias syn_HelpPend]
def syn_HelpPend {n : level} (reqid : Nat) (N : Option Namespace) (arg : SAny.t.{g}) :
    GTerm.t α n :=
  syn_Help (Γ := Γ) (α := α) reqid (DFrac.own (1 : Qp)) (help_state.Pend N arg)

@[rocq_alias SLRed_HelpPend]
instance SLRed_HelpPend (n : level) (reqid : Nat) (N : Option Namespace)
    (arg : SAny.t.{g}) :
    SLRed n (syn_HelpPend (Γ := Γ) (α := α) (n := n) reqid N arg)
      (let _ : helpingGS.{g} «Σ» := subHG_helpingGS hhelpΓ
       (HelpPend (hhelp := inferInstance) reqid N arg : iProp «Σ»)) := by
  unfold syn_HelpPend HelpPend
  infer_instance

@[rocq_alias syn_HelpDone]
def syn_HelpDone {n : level} (reqid : Nat) (ret : SAny.t.{g}) : GTerm.t α n :=
  syn_Help (Γ := Γ) (α := α) reqid DFrac.discard (help_state.Done ret)

@[rocq_alias SLRed_HelpDone]
instance SLRed_HelpDone (n : level) (reqid : Nat) (ret : SAny.t.{g}) :
    SLRed n (syn_HelpDone (Γ := Γ) (α := α) (n := n) reqid ret)
      (let _ : helpingGS.{g} «Σ» := subHG_helpingGS hhelpΓ
       (HelpDone (hhelp := inferInstance) reqid ret : iProp «Σ»)) := by
  unfold syn_HelpDone HelpDone
  infer_instance

end Syn

private theorem Help_agree_sep (reqid : Nat) (df1 df2 : DFrac Qp) (st1 st2 : help_state.{g}) :
    (iprop(Help (hhelp := hhelp) reqid df1 st1 ∗ Help reqid df2 st2) : iProp «Σ») ⊢
      iprop(⌜st1 = st2⌝ : iProp «Σ») := by
  unfold Help
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») hhelp.help_name
      (helpFragR reqid df1 st1) (helpFragR reqid df2 st2)) ?_
  apply pure_mono
  intro Hvalid
  exact Agree.toAgree_op_inv ((GMapView.frag_op_valid reqid df1 df2
    (Agree.toAgree st1) (Agree.toAgree st2)).mp Hvalid.2).2

@[rocq_alias Help_agree]
theorem Help_agree (reqid : Nat) (df1 df2 : DFrac Qp) (st1 st2 : help_state.{g}) :
    ⊢@{iProp «Σ»} iprop(Help (hhelp := hhelp) reqid df1 st1 -∗
      Help reqid df2 st2 -∗ ⌜st1 = st2⌝) := by
  iintro H1 H2
  iapply (Help_agree_sep (hhelp := hhelp) reqid df1 df2 st1 st2)
  iframe

@[rocq_alias HelpPend_Done_exclusive]
theorem HelpPend_Done_exclusive (reqid : Nat) (N : Option Namespace)
    (arg ret : SAny.t.{g}) :
    ⊢@{iProp «Σ»} iprop(HelpPend (hhelp := hhelp) reqid N arg -∗
      HelpDone reqid ret -∗ False) := by
  unfold HelpPend HelpDone
  iintro Hpend Hdone
  ihave %Heq := Help_agree (hhelp := hhelp) reqid (DFrac.own (1 : Qp)) DFrac.discard
    (help_state.Pend N arg) (help_state.Done ret) $$ Hpend Hdone
  cases Heq

private theorem Help_persist_BI (reqid : Nat) (dq : DFrac Qp) (st : help_state.{g}) :
    (Help (hhelp := hhelp) reqid dq st : iProp «Σ») ⊢
      iprop(|==> Help reqid DFrac.discard st) := by
  unfold Help helpFragR
  apply own_update
  apply Discrete.Update.prod
  · exact Discrete.Update.id
  · apply Discrete.Update.option
    exact ulift_update (GMapView.frag_persist (F := Qp) reqid dq (Agree.toAgree st))

@[rocq_alias Help_persist]
theorem Help_persist (reqid : Nat) (q : Qp) (st : help_state.{g}) :
    ⊢@{iProp «Σ»} iprop(Help (hhelp := hhelp) reqid (DFrac.own q) st ==∗
      Help reqid DFrac.discard st) := by
  iintro H
  iapply (Help_persist_BI (hhelp := hhelp) reqid (DFrac.own q) st)
  iexact H

@[rocq_alias HelpDone_persistent]
instance HelpDone_persistent (reqid : Nat) (ret : SAny.t.{g}) :
    Persistent (HelpDone (hhelp := hhelp) reqid ret) := by
  unfold HelpDone Help helpFragR
  apply own_core_persistent

end HelpingResources

export HelpingResources
  (Help HelpPend HelpDone syn_Help SLRed_Help syn_HelpPend SLRed_HelpPend
   syn_HelpDone SLRed_HelpDone Help_agree HelpPend_Done_exclusive Help_persist HelpDone_persistent)

end
end CRIS
