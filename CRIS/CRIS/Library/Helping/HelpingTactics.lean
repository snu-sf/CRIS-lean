/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOn
public import CRIS.Library.Helping.HelpingOff
public import CRIS.Library.Helping.HelpingResource
public import CRIS.Library.Scheduler.SchHeader
public import CRIS.Library.Scheduler.SchI
public import CRIS.Library.Scheduler.SchA
public import CRIS.Library.Scheduler.SchTactics
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.IrisSystem.SynInvariants
public import CRIS.IrisCompat.Algebra.Excl
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping proof rules and cancellable invariants

Lean port of `library/helping/HelpingTactics.v` at Rocq HEAD.

The local Ltac step in `srel_prehelp_zero` corresponds to `_helpingPrehelpZero`.
* `lazymatch goal` → ordered `let_expr` checks in `TacticM`.
* `paco4 _srel bot4` → `Paco.paco4 _srel Paco.Bot4`.
* `replace lhs with (k false) at 1` → the equality premise of `srel_choose_stop`.
* `exact (srel_choose_r_eq false k)` → `srel_choose_r_eq (ULift.up false) k`.
* `cbn`, `rewrite SRed.ret SBRed.ret`, `ired` → `simp only` with the corresponding
  return and bind equations, after the match commits.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped CRIS

set_option linter.unusedVariables false

noncomputable section

namespace HelpingResources

variable {«Σ» : GRA.{g+2}} [hhelp : helpingGS.{g} «Σ»]

@[rocq_alias hinv_ownE]
def hinv_ownE (E : CoPset) : iProp «Σ» :=
  let _ : inG helpingRA.{g} «Σ» :=
    (inferInstance : helpingGS.{g} «Σ»).tohelpingGpreS.helping_inG
  own (inferInstance : helpingGS.{g} «Σ»).help_name (hinvOwnER E)

section Syn

variable {α : GAT.t.{g+2}} {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
variable [hsub : subHG Γ «Σ»] [SPropiProp.synG Γ α]
variable [β : GATIntp.t (iProp «Σ») α] [SPropiProp.semG Γ α «Σ» β]
variable [hhelpΓ : helpingGS.{g} Γ.toGRA]

@[rocq_alias syn_hinv_ownE]
def syn_hinv_ownE {n : level} (E : CoPset) : GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := helpingRA.{g}) (INM := inGΓ_helping (Γ := Γ))
    (inferInstance : helpingGS.{g} Γ.toGRA).help_name (hinvOwnER E)

@[rocq_alias SLRed_hinv_ownE]
instance SLRed_hinv_ownE (n : level) (E : CoPset) :
    SLRed n (syn_hinv_ownE (Γ := Γ) (α := α) (n := n) E)
      (let _ : helpingGS.{g} «Σ» := subHG_helpingGS hhelpΓ
       (hinv_ownE (hhelp := inferInstance) E : iProp «Σ»)) where
  sl_red := by
    show (GTermSem.t (β := β) n
        (syn_hinv_ownE (Γ := Γ) (α := α) E) : iProp «Σ») ⊣⊢ _
    have Hred := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := helpingRA.{g}) (INM := inGΓ_helping (Γ := Γ)) n
      (inferInstance : helpingGS.{g} Γ.toGRA).help_name (hinvOwnER E)).sl_red
    unfold hinv_ownE
    exact Hred

end Syn

@[rocq_alias hinv_ownE_exploit]
theorem hinv_ownE_exploit (E1 E2 : CoPset) :
    (iprop(hinv_ownE (hhelp := hhelp) E1 ∗
      hinv_ownE (hhelp := hhelp) E2) : iProp «Σ») ⊢ ⌜E1 ## E2⌝ := by
  unfold hinv_ownE
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») (A := helpingRA.{g})
      (inferInstance : helpingGS.{g} «Σ»).help_name
      (hinvOwnER E1) (hinvOwnER E2)) ?_
  apply pure_mono
  intro Hvalid
  exact (OwnERA.valid_op_iff_disj.{g+2}).mp Hvalid.1

@[rocq_alias hinv_ownE_op]
theorem hinv_ownE_op (E1 E2 : CoPset) (Hdisj : E1 ## E2) :
    (hinv_ownE (hhelp := hhelp) (E1 ∪ E2) : iProp «Σ») ⊣⊢
      iprop(hinv_ownE (hhelp := hhelp) E1 ∗
        hinv_ownE (hhelp := hhelp) E2) := by
  apply equiv_iff.mp
  unfold hinv_ownE
  have Hop : (hinvOwnER (E1 ∪ E2) : helpingRA.{g}) =
      hinvOwnER E1 • hinvOwnER E2 := by
    unfold hinvOwnER
    change (some (OwnERA.valid (E1 ∪ E2) : OwnERA.{g+2}),
        (none : Option helpingMapRA.{g})) =
      ((some (OwnERA.valid E1 : OwnERA.{g+2}) : Option OwnERA.{g+2}) •
          some (OwnERA.valid E2),
        (none : Option helpingMapRA.{g}) • none)
    exact Prod.mk.injEq .. |>.mpr
      ⟨congrArg some (OwnERA.disj_op_union Hdisj).symm, rfl⟩
  rw [Hop, own_op]

@[rocq_alias hinv_ownE_subset]
theorem hinv_ownE_subset (E1 E2 : CoPset) (Hsub : E1 ⊆ E2) :
    (hinv_ownE (hhelp := hhelp) E2 : iProp «Σ») ⊢
      iprop(hinv_ownE (hhelp := hhelp) E1 ∗
        (hinv_ownE (hhelp := hhelp) E1 -∗
          hinv_ownE (hhelp := hhelp) E2)) := by
  have Hunion : E1 ∪ (E2 \ E1) = E2 :=
    Iris.Std.LawfulSet.subset_union_diff Hsub
  have Hdisj : E1 ## (E2 \ E1) := Iris.Std.LawfulSet.disjoint_diff_right
  rw [← Hunion]
  iintro HE
  ihave Hparts := (hinv_ownE_op (hhelp := hhelp)
    E1 (E2 \ E1) Hdisj).1 $$ HE
  icases Hparts with ⟨HE1, HE2⟩
  isplitl [HE1]
  · iexact HE1
  · iintro HE1
    iapply (hinv_ownE_op (hhelp := hhelp) E1 (E2 \ E1) Hdisj).2
    isplitl [HE1]
    · iexact HE1
    · iexact HE2

private theorem hinv_ownE_split (E1 E2 : CoPset) (Hsub : E1 ⊆ E2) :
    (hinv_ownE (hhelp := hhelp) E2 : iProp «Σ») ⊢
      iprop(hinv_ownE (hhelp := hhelp) E1 ∗
        hinv_ownE (hhelp := hhelp) (E2 \ E1)) := by
  have Hunion : E1 ∪ (E2 \ E1) = E2 :=
    Iris.Std.LawfulSet.subset_union_diff Hsub
  have Hdisj : E1 ## (E2 \ E1) := Iris.Std.LawfulSet.disjoint_diff_right
  have HEq : (hinv_ownE (hhelp := hhelp) E2 : iProp «Σ») =
      hinv_ownE (hhelp := hhelp) (E1 ∪ (E2 \ E1)) := by rw [Hunion]
  exact (BIBase.Entails.of_eq HEq).trans
    (hinv_ownE_op (hhelp := hhelp) E1 (E2 \ E1) Hdisj).1

private theorem hinv_ownE_join_diff (E1 E2 : CoPset) (Hsub : E1 ⊆ E2) :
    (iprop(hinv_ownE (hhelp := hhelp) E1 ∗
      hinv_ownE (hhelp := hhelp) (E2 \ E1)) : iProp «Σ») ⊢
      hinv_ownE (hhelp := hhelp) E2 := by
  have Hunion : E1 ∪ (E2 \ E1) = E2 :=
    Iris.Std.LawfulSet.subset_union_diff Hsub
  have Hdisj : E1 ## (E2 \ E1) := Iris.Std.LawfulSet.disjoint_diff_right
  have HEq : (hinv_ownE (hhelp := hhelp) E2 : iProp «Σ») =
      hinv_ownE (hhelp := hhelp) (E1 ∪ (E2 \ E1)) := by rw [Hunion]
  exact (hinv_ownE_op (hhelp := hhelp) E1 (E2 \ E1) Hdisj).2.trans
    (BIBase.Entails.of_eq HEq.symm)

/-! ## Client invariant wrapper -/

@[rocq_alias IstHelp]
def IstHelp (Ist : iProp «Σ») (E : CoPset) : iProp «Σ» :=
  iprop(hinv_ownE (hhelp := hhelp) E ∗ Ist)

@[rocq_alias IstHelp_nested_equiv]
theorem IstHelp_nested_equiv (Ist IstR : iProp «Σ») (E : CoPset) :
    (iprop(IstHelp (hhelp := hhelp) Ist E ∗ IstR) : iProp «Σ») ⊣⊢
      IstHelp (hhelp := hhelp) iprop(Ist ∗ IstR) E := by
  unfold IstHelp
  isplit
  · iintro ⟨⟨HE, HI⟩, HR⟩
    isplitl [HE]
    · iexact HE
    · isplitl [HI]
      · iexact HI
      · iexact HR
  · iintro ⟨HE, HI, HR⟩
    isplitl [HE HI]
    · isplitl [HE]
      · iexact HE
      · iexact HI
    · iexact HR

include hhelp in
@[rocq_alias hinv_excl_alloc]
theorem hinv_excl_alloc :
    ⊢@{iProp «Σ»} o=> ∃ γ : GName,
      own γ (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g}) := by
  letI : inG helpingTokenRA.{g} «Σ» := hhelp.tohelpingGpreS.tokenG
  iapply own_alloc
  trivial

private theorem hinv_token_exclusive (γ : GName) :
    let _ : inG helpingTokenRA.{g} «Σ» := hhelp.tohelpingGpreS.tokenG
    (iprop(
      own γ (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g}) ∗
      own γ (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g})) :
      iProp «Σ») ⊢ iprop(False) := by
  dsimp only
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») (A := helpingTokenRA.{g}) γ
      (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g})
      (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g})) ?_
  apply pure_mono
  intro Hvalid
  have Hvalid' : ✓ ((Excl.excl (α := Unit) ()) • Excl.excl ()) := Hvalid
  exact Discrete.CMRA.exclusive_l (x := Excl.excl (α := Unit) ())
    (Excl.excl ()) Hvalid'

/-! ## Cancellable invariants -/

section HInvSyntax

variable {α : GAT.t.{g+2}} {Γ : HRA.{g+2}}
variable [SPropiProp.synG Γ α] [helpingGpreS.{g} Γ.toGRA]

def syn_hinv_token {n : level} (γ : GName) : GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := helpingTokenRA.{g}) (INM := inGΓ_helpingToken (Γ := Γ))
    γ (ULift.up (Excl.excl (α := Unit) ()))

end HInvSyntax

section HInv

variable {α : GAT.t.{g+2}} {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
variable {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [invGS Γ «Σ» α]
variable [_root_.CRIS.Cris.synG Γ τ α]
variable [β : GATIntp.t (iProp «Σ») α]
variable [_root_.CRIS.Cris.semG Γ τ α «Σ» β]
variable [hhelpΓ : helpingGS.{g} Γ.toGRA]

def hinv_body {n : level} (N : Namespace) (γ : GName) (P : GTerm.t α n) :
    GTerm.t α n :=
  SPropBi.syn_or (τ := τ)
    (SPropBi.syn_sep (τ := τ) (syn_hinv_token (Γ := Γ) (α := α) γ) P)
    (syn_hinv_ownE (Γ := Γ) (α := α) (hhelpΓ := hhelpΓ) (↑N : CoPset))

@[reducible, rocq_alias hinv]
def hinv {n : level} (N : Namespace) (γ : GName) (P : GTerm.t α n) : iProp «Σ» :=
  inv «Σ» α (Γ := Γ) (n := n) N (hinv_body (Γ := Γ) (τ := τ) N γ P)

@[rocq_alias syn_hinv]
def syn_hinv {n : level} (N : Namespace) (γ : GName) (P : GTerm.t α n) :
    GTerm.t α n :=
  _root_.CRIS.Cris.syn_inv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) N
    (hinv_body (Γ := Γ) (τ := τ) N γ P)

instance SLRed_hinv_token (n : level) (γ : GName) :
    SLRed n (syn_hinv_token (Γ := Γ) (α := α) (n := n) γ)
      (let _ : inG helpingTokenRA.{g} «Σ» :=
        in_subG_general Γ «Σ» (M := helpingTokenRA.{g})
       (own γ (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g}) :
        iProp «Σ»)) where
  sl_red := by
    exact (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := helpingTokenRA.{g}) (INM := inGΓ_helpingToken (Γ := Γ)) n γ
      (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g})).sl_red

@[rocq_alias SLRed_hinv]
instance SLRed_hinv (n : level) (N : Namespace) (γ : GName)
    (P : GTerm.t α n) :
    SLRed n (syn_hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
      (n := n) N γ P)
      (hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) N γ P) := by
  unfold syn_hinv hinv
  infer_instance

@[rocq_alias hinv_persistent]
instance hinv_persistent {n : level} (N : Namespace) (γ : GName)
    (P : GTerm.t α n) :
    Persistent (hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) N γ P) := by
  unfold hinv
  infer_instance

@[rocq_alias into_inv_hinv]
instance into_inv_hinv {n : level} (N : Namespace) (γ : GName)
    (P : GTerm.t α n) :
    IntoInv (hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) N γ P) N := {}

@[rocq_alias hinv_alloc]
theorem hinv_alloc {n : level} (P : GTerm.t α n) (Ew E : CoPset)
    (N : Namespace) (Hsub : (↑N : CoPset) ⊆ Ew) :
    (GTermSem.t (β := β) n P : iProp «Σ») ⊢
      iprop(=|n + 1,Ew|={E,E}=> ∃ γ : GName,
        hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) N γ P) := by
  letI : helpingGS.{g} «Σ» := subHG_helpingGS hhelpΓ
  rw [uPred_fupd_eq]
  unfold uPred_fupd_def
  iintro HP
  iintro ⟨HW, HE⟩
  ihave HWsplit : iprop(
      wsat (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew ∗
      (wsat (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew -∗
        wsatl (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (n + 1) Ew)) $$ [HW]
  · exact (wsatl_acc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n (n + 1) Ew (Nat.lt_succ_self n)).1
  icases HWsplit with ⟨HWn, HWwand⟩
  imod (own_alloc («Σ» := «Σ») (A := helpingTokenRA.{g})
    (a := (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g}))
    (by trivial)) as (γ) Htoken
  have HNinf : Iris.Std.LawfulSet.setInfinite (S := CoPset) (↑N) := by
    rw [← not_isFinite_setInfinite]
    exact nclose_not_finite N
  imod (wsat_ownI_alloc_gen (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    Ew (↑N) (hinv_body (Γ := Γ) (τ := τ) N γ P) HNinf Hsub) $$ HWn
    with ⟨HinvE, Hclose⟩
  iapply own_bupd_intro
  isplitl [Hclose Htoken HP HWwand]
  · iapply HWwand
    iapply Hclose
    have Hbody :
        SLRed (β := β) n (hinv_body (Γ := Γ) (τ := τ) N γ P)
          (iprop((own γ
              (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g}) ∗
            GTermSem.t (β := β) n P) ∨
            hinv_ownE (hhelp := inferInstance) (↑N : CoPset)) : iProp «Σ») := by
      unfold hinv_body
      infer_instance
    iapply Hbody.sl_red.mpr
    ileft
    isplitl [Htoken]
    · iexact Htoken
    · iexact HP
  · isplitl [HE]
    · iexact HE
    · iexists γ
      unfold hinv
      rw [show inv «Σ» α (Γ := Γ) (n := n) N
          (hinv_body (Γ := Γ) (τ := τ) N γ P) =
          inv_def «Σ» α (Γ := Γ) (n := n) N
            (hinv_body (Γ := Γ) (τ := τ) N γ P) from
            congrFun (congrFun (inv_eq «Σ» α (Γ := Γ) (n := n)) N)
              (hinv_body (Γ := Γ) (τ := τ) N γ P)]
      unfold inv_def
      icases HinvE with ⟨%i, %Hi, HinvI⟩
      iexists i
      isplitl []
      · ipure_intro
        exact Hi
      · iexact HinvI

@[rocq_alias hinv_acc]
theorem hinv_acc {n : level} (Ew E F : CoPset) (N : Namespace)
    (γ : GName) (P : GTerm.t α n)
    (HN_E : (↑N : CoPset) ⊆ E) (HN_F : (↑N : CoPset) ⊆ F)
    (HE_Ew : E ⊆ Ew) :
    ⊢@{iProp «Σ»} iprop(
      hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) N γ P -∗
      hinv_ownE (hhelp := subHG_helpingGS hhelpΓ) F -∗
      =|n + 1,Ew|={E,E \ (↑N : CoPset)}=>
        GTermSem.t (β := β) n P ∗
          hinv_ownE (hhelp := subHG_helpingGS hhelpΓ)
            (F \ (↑N : CoPset)) ∗
          ((GTermSem.t (β := β) n P -∗
              hinv_ownE (hhelp := subHG_helpingGS hhelpΓ)
                (F \ (↑N : CoPset)) -∗
              =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
                hinv_ownE (hhelp := subHG_helpingGS hhelpΓ) F) ∧
            =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
              GTermSem.t (β := β) n P -∗
                hinv_ownE (hhelp := subHG_helpingGS hhelpΓ)
                  (F \ (↑N : CoPset)) -∗
                =|n + 1,Ew|={E,E}=>
                  hinv_ownE (hhelp := subHG_helpingGS hhelpΓ) F)) := by
  letI : helpingGS.{g} «Σ» := subHG_helpingGS hhelpΓ
  have Hred :
      SLRed (β := β) n (hinv_body (Γ := Γ) (τ := τ) N γ P)
        (iprop((own γ
            (ULift.up (Excl.excl (α := Unit) ()) : helpingTokenRA.{g}) ∗
          GTermSem.t (β := β) n P) ∨
          hinv_ownE (hhelp := inferInstance) (↑N : CoPset)) : iProp «Σ») := by
    unfold hinv_body
    infer_instance
  have HnotDisj : ¬ F ## (↑N : CoPset) := by
    intro Hdisj
    have HNinf : Iris.Std.LawfulSet.setInfinite (S := CoPset) (↑N) := by
      rw [← not_isFinite_setInfinite]
      exact nclose_not_finite N
    obtain ⟨i, Hi, _⟩ := HNinf []
    exact Hdisj i ⟨HN_F i Hi, Hi⟩
  iintro #Hinv HE
  iinv Hinv with Hbody Hclose
  ihave Hbody' := Hred.sl_red.mp $$ Hbody
  icases Hbody' with (⟨Htoken, HP⟩ | HNown)
  · ihave HEsplit := (hinv_ownE_split (hhelp := inferInstance)
      (↑N : CoPset) F HN_F) $$ HE
    icases HEsplit with ⟨HNpart, HFdiff⟩
    imodintro
    isplitl [HP]
    · iexact HP
    · isplitl [HFdiff]
      · iexact HFdiff
      · isplit
        · iintro HP' HFdiff'
          ihave HbodyClose : GTermSem.t (β := β) n
              (hinv_body (Γ := Γ) (τ := τ) N γ P) $$ [Htoken HP']
          · iapply Hred.sl_red.mpr
            ileft
            isplitl [Htoken]
            · iexact Htoken
            · iexact HP'
          ihave HF : hinv_ownE (hhelp := inferInstance) F $$ [HNpart HFdiff']
          · iapply (hinv_ownE_join_diff (hhelp := inferInstance)
              (↑N : CoPset) F HN_F)
            isplitl [HNpart]
            · iexact HNpart
            · iexact HFdiff'
          imod Hclose $$ HbodyClose with _
          imodintro
          iexact HF
        · ihave HbodyClose : GTermSem.t (β := β) n
              (hinv_body (Γ := Γ) (τ := τ) N γ P) $$ [HNpart]
          · iapply Hred.sl_red.mpr
            iright
            iexact HNpart
          imod Hclose $$ HbodyClose with _
          imodintro
          iintro HP' HFdiff'
          iinv Hinv with Hbody2 Hclose2
          ihave Hbody2' := Hred.sl_red.mp $$ Hbody2
          icases Hbody2' with (⟨Htoken', _⟩ | HNpart')
          · iapply false_elim
            iapply (hinv_token_exclusive («Σ» := «Σ»)
              (hhelp := inferInstance) γ)
            isplitl [Htoken]
            · iexact Htoken
            · iexact Htoken'
          · ihave HbodyClose2 : GTermSem.t (β := β) n
                (hinv_body (Γ := Γ) (τ := τ) N γ P) $$ [Htoken HP']
            · iapply Hred.sl_red.mpr
              ileft
              isplitl [Htoken]
              · iexact Htoken
              · iexact HP'
            ihave HF : hinv_ownE (hhelp := inferInstance) F $$
                [HNpart' HFdiff']
            · iapply (hinv_ownE_join_diff (hhelp := inferInstance)
                (↑N : CoPset) F HN_F)
              isplitl [HNpart']
              · iexact HNpart'
              · iexact HFdiff'
            imod Hclose2 $$ HbodyClose2 with _
            imodintro
            iexact HF
  · iapply false_elim
    iapply (BIBase.Entails.trans
      (hinv_ownE_exploit (hhelp := inferInstance) F (↑N : CoPset))
      (pure_mono HnotDisj))
    isplitl [HE]
    · iexact HE
    · iexact HNown

set_option synthInstance.checkSynthOrder false in
@[rocq_alias into_acc_hinv]
instance into_acc_hinv {n : level} (Ist : iProp «Σ»)
    (Ew E F : CoPset) (N : Namespace) (γ : GName)
    (p : GTerm.t α n) (P : iProp «Σ») [Hred : SLRed (β := β) n p P] :
    Iris.ProofMode.IntoAcc (X := Unit)
      (hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) N γ p)
      ((↑N : CoPset) ⊆ E ∧ E ⊆ Ew)
      (iprop(⌜(↑N : CoPset) ⊆ F⌝ ∗
        IstHelp (hhelp := subHG_helpingGS hhelpΓ) Ist F) : iProp «Σ»)
      (fun Q => iprop(=|n + 1,Ew|={E,E \ (↑N : CoPset)}=> Q))
      (own_bupd («Σ» := «Σ»))
      (fun _ : Unit =>
        iprop(IstHelp (hhelp := subHG_helpingGS hhelpΓ) Ist
          (F \ (↑N : CoPset)) ∗ P))
      (fun _ : Unit => iprop(emp))
      (fun _ : Unit => some (iprop(
        (P -∗ IstHelp (hhelp := subHG_helpingGS hhelpΓ) Ist
              (F \ (↑N : CoPset)) -∗
            =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
              IstHelp (hhelp := subHG_helpingGS hhelpΓ) Ist F) ∧
        =|n + 1,Ew|={E \ (↑N : CoPset),E}=>
          P -∗ IstHelp (hhelp := subHG_helpingGS hhelpΓ) Ist
              (F \ (↑N : CoPset)) -∗
            =|n + 1,Ew|={E,E}=>
              IstHelp (hhelp := subHG_helpingGS hhelpΓ) Ist F) : iProp «Σ»)) where
  into_acc := fun Hmask => by
    rcases Hmask with ⟨HN_E, HE_Ew⟩
    letI : helpingGS.{g} «Σ» := subHG_helpingGS hhelpΓ
    unfold Iris.ProofMode.accessor
    iintro #Hinv
    iintro ⟨%HN_F, HISTHelp⟩
    iunfold IstHelp in HISTHelp
    icases HISTHelp with ⟨HE, HIST⟩
    imod (hinv_acc (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) (β := β)
      Ew E F N γ p HN_E HN_F HE_Ew) $$ Hinv HE with
      ⟨HPsem, HEdiff, HClose⟩
    ihave HP := Hred.sl_red.mp $$ HPsem
    imodintro
    iexists ()
    isplitl [HEdiff HIST HP]
    · isplitl [HEdiff HIST]
      · iunfold IstHelp
        isplitl [HEdiff]
        · iexact HEdiff
        · iexact HIST
      · iexact HP
    · iintro _
      iapply own_bupd_intro
      isimp only [Option.getD_some]
      isplit
      · ihave HClose1 := and_elim_l $$ HClose
        iintro HP' HISTHelp
        iunfold IstHelp in HISTHelp
        icases HISTHelp with ⟨HEdiff', HIST'⟩
        ihave HPsem' := Hred.sl_red.mpr $$ HP'
        imod HClose1 $$ HPsem' HEdiff' with HE
        imodintro
        iunfold IstHelp
        isplitl [HE]
        · iexact HE
        · iexact HIST'
      · ihave HClose2 := and_elim_r $$ HClose
        imod HClose2 with HClose2
        imodintro
        iintro HP' HISTHelp
        iunfold IstHelp in HISTHelp
        icases HISTHelp with ⟨HEdiff', HIST'⟩
        ihave HPsem' := Hred.sl_red.mpr $$ HP'
        imod HClose2 $$ HPsem' HEdiff' with HE
        imodintro
        iunfold IstHelp
        isplitl [HE]
        · iexact HE
        · iexact HIST'

end HInv

end HelpingResources

export HelpingResources
  (hinv_ownE syn_hinv_ownE SLRed_hinv_ownE hinv_ownE_exploit
   hinv_ownE_op hinv_ownE_subset IstHelp IstHelp_nested_equiv hinv syn_hinv
   SLRed_hinv hinv_persistent into_inv_hinv hinv_excl_alloc hinv_alloc hinv_acc
   into_acc_hinv)

/-! ## WSim rules -/

section WSimRules

open Paco

universe rs rt

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ]
variable [hhelp : helpingGS.{g} «Σ»] [STATE : stateGS «Σ»]

variable (fl_s fl_t : GMap fname (fbody.{g+1} «Σ»))
variable (jobs : SAny.t.{g} →
  itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))
variable (mn : String) (sp : specmap.{g+1} «Σ»)

omit hhelp in
@[rocq_alias wsim_srel_src]
private theorem wsim_srel_src
    (Ist : iProp «Σ») (ps pt : Bool)
    {Q_s : Type rs} {Q_t : Type rt} (QQ : retr_type.{g+1,rs,rt} «Σ» Q_s Q_t)
    (E1 E2 : CoPset) (g : isim_rel.{g+1,rs,rt} «Σ»)
    (i_rew i_org : itree (crisE.{g+1} «Σ») Q_s)
    (i_t : itree (crisE.{g+1} «Σ») Q_t)
    (SREL : srel Q_s false i_rew i_org) :
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
      Q_s Q_t QQ ps pt i_rew i_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
      Q_s Q_t QQ ps pt i_org i_t := by
  iintro SIM
  iapply (wsim_unfold (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := Q_s) (R_t := Q_t) (g := g) (RR := QQ) (ps := ps) (pt := pt)
    E1 E2)
  iintro W
  ihave SIM0 :
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        ((∅, ∅) : CoPset × CoPset) g Q_s Q_t QQ ps pt i_rew i_t $$ [W SIM]
  · iapply (wsim_fold (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
      (R_s := Q_s) (R_t := Q_t) (g := g) (RR := QQ) (ps := ps) (pt := pt)
      E1 E2)
    iframe
  ihave ISIM := (wsim_isim (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := Q_s) (R_t := Q_t) (g := g) (RR := QQ) (ps := ps) (pt := pt)) $$ SIM0
  iapply (isim_wsim (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := Q_s) (R_t := Q_t) (g := g) (RR := QQ) (ps := ps) (pt := pt))
  iintro W0
  ihave SIM1 := ISIM $$ W0
  intro fmr _WF Hsim
  unfold isim at Hsim ⊢
  guclo (msim_srelC_spec
    (fl_src := fl_s) (fl_tgt := fl_t) (Ist := Ist))
  exact msim_srelC.msim_srelC_intro QQ ps pt i_rew i_org i_t fmr SREL Hsim

omit hsub hinv hcris hhelp in
@[rocq_alias srel_refl]
private theorem srel_refl {R : Type rs} (p : Bool) (i : itree (crisE.{g+1} «Σ») R) :
    srel R p i i := by
  ginit
  guclo srel_eqC_spec
  exact srel_eqC.srel_eqC_intro p i

omit hsub hinv hcris hhelp in
@[rocq_alias srel_choose_r_eq]
private theorem srel_choose_r_eq {X : Type (g+2)} {R : Type rs} (x : X)
    (k : X → itree (crisE.{g+1} «Σ») R) :
    srel R false (k x)
      (y <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Choose X) ;;
       k y) := by
  apply paco4_fold
  apply _srel.srel_def_choose_r false X (k x) k x True.intro
  exact paco4_unfold _ _srel_mon _ _ _ _ _ (srel_refl true (k x))

omit hhelp STATE in
@[rocq_alias sbox_smod_choose]
private theorem sbox_smod_choose (msk : emask.{g+1} «Σ») (X : Type (g+2)) :
    SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
      (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Choose X))) =
    trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Choose X) := by
  rw [SRed.core]
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq, SBRed.ret]

omit hhelp in
@[rocq_alias srel_sbox_smod_choose_r_eq]
private theorem srel_sbox_smod_choose_r_eq {X : Type (g+2)} {R : Type rs}
    (msk : emask.{g+1} «Σ») (x : X) (k : X → itree (crisE.{g+1} «Σ») R) :
    srel R false
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x)))
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (y <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Choose X) ;;
         k y))) := by
  rw [SRed.bind, SBRed.bind, sbox_smod_choose]
  exact srel_choose_r_eq x
    (fun y => SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k y)))

omit hsub hinv hcris hhelp in
@[rocq_alias srel_bind_same_k]
private theorem srel_bind_same_k {X : Type x} {R : Type rs}
    (i_rew i_org : itree (crisE.{g+1} «Σ») X)
    (k : X → itree (crisE.{g+1} «Σ») R)
    (SIM : srel X false i_rew i_org) :
    srel R false (ITree.bind i_rew k) (ITree.bind i_org k) :=
  srel_bind SIM (fun x => srel_refl false (k x))

omit hsub hinv hcris hhelp in
theorem srel_choose_stop {R : Type rs}
    (lhs : itree (crisE.{g+1} «Σ») R)
    (k : ULift.{g+2,0} Bool → itree (crisE.{g+1} «Σ») R)
    (EQ : lhs = k (ULift.up false)) :
    srel R false lhs
      (y <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
       k y) := by
  rw [EQ]
  exact srel_choose_r_eq (ULift.up false) k

public meta section
open Lean Elab Tactic Meta

/-- Match the single `lazymatch` in the proof of `srel_prehelp_zero`. -/
elab "_helpingPrehelpZero" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  -- Coq: | |- paco4 _srel bot4 _ false ?lhs (ITree.bind ?head ?k) =>
  let_expr Paco.paco4 _ _ _ _ gf r _ p _ rhs := target
    | throwError "expected a paco4 goal"
  unless gf.isAppOf ``CRIS._srel && r.isAppOf ``Paco.Bot4 && p.isConstOf ``Bool.false do
    throwError "expected paco4 _srel Bot4 with the false flag"
  let_expr itreeS.ITree.bind _ _ _ _ _ := rhs
    | throwError "expected a bind on the right"
  -- The branch commits here. An incompatible head must fail.
  replaceMainGoal (← goal.apply (← mkConstWithFreshMVarLevels ``srel_choose_stop))

end

@[rocq_alias srel_prehelp_zero]
private theorem srel_prehelp_zero
    (msk : emask.{g+1} «Σ») (N : Option Namespace) (reqid : Nat) :
    srel Any.t.{g+1} false
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
          (α := α) (β := β) N ;;;
         HelpingOn.try_run (Γ := Γ) (α := α) (β := β) mn jobs reqid)))
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (HelpingOn.prehelp (Γ := Γ) (α := α) (β := β) mn N ;;;
         HelpingOn.try_run (Γ := Γ) (α := α) (β := β) mn jobs reqid))) := by
  unfold HelpingOn.prehelp
  rw [itreeS.unfold_iter]
  unfold HelpingOn.prehelp_step
  simp only [SRed.bind, SBRed.bind, itreeS.bind_bind]
  apply srel_bind_cont _ _ _ _ rfl
  intro u
  left
  rw [sbox_smod_choose]
  _helpingPrehelpZero
  simp only [Bool.false_eq_true, ite_false, SRed.ret, SBRed.ret,
    itreeS.bind_ret_l, ITree.on_left]

section Run

variable (R_s : Type rs) (R_t : Type rt)
variable (RR : retr_type.{g+1,rs,rt} «Σ» R_s R_t)

@[rocq_alias wsim_helping_run_open]
theorem wsim_helping_run_open
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (N : Option Namespace)
    (parg : SAny.t.{g})
    (k_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    (k_t : itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset)
    (g : isim_rel.{g+1,rs,rt} «Σ»)
    (Hfind :
      PartialMap.get? fl_s (fname.funid (Helping.run mn)) =
        some (SB.sandbox_body (msk_scp (HelpingOn.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (none, HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs)))) :
    ⊢@{iProp «Σ»} iprop(
      (∀ reqid,
        HelpPend (hhelp := hhelp) reqid N parg -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
          R_s R_t RR true pt
          (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (HelpingOn.prehelp (Γ := Γ) (α := α) (β := β) mn N ;;;
               HelpingOn.try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                 mn jobs reqid)) ;;
           Tau (k_s x)) k_t) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        R_s R_t RR ps pt
        (x <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1}
          (callE.Call (Helping.run mn)
            (Any.upcast (T := Option Namespace × SAny.t.{g}) (N, parg))) ;;
         k_s x) k_t) := by
  iintro K
  cInlineS
  cStepsS
  unfold HelpingOn.run
  simp only [Any.upcast_downcast, unwrapU]
  cNormS
  cStepsS
  iintro %reqid
  cStepsS
  iintro ASM
  iapply K $$ %reqid.down ASM

@[rocq_alias wsim_helping_run]
theorem wsim_helping_run
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (N : Option Namespace)
    (parg : SAny.t.{g})
    (k_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    (k_t : itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset)
    (g : isim_rel.{g+1,rs,rt} «Σ»)
    (Hfind :
      PartialMap.get? fl_s (fname.funid (Helping.run mn)) =
        some (SB.sandbox_body (msk_scp (HelpingOn.scopes mn) msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (none, HelpingOn.run (Γ := Γ) (α := α) (β := β) mn jobs)))) :
    ⊢@{iProp «Σ»} iprop(
      (∀ reqid,
        HelpPend (hhelp := hhelp) reqid N parg -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
          R_s R_t RR true pt
          (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
               HelpingOn.try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                 mn jobs reqid)) ;;
           Tau (k_s x)) k_t) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        R_s R_t RR ps pt
        (x <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1}
          (callE.Call (Helping.run mn)
            (Any.upcast (T := Option Namespace × SAny.t.{g}) (N, parg))) ;;
         k_s x) k_t) := by
  iintro K
  iapply (wsim_helping_run_open (Γ := Γ) (α := α) (β := β)
    (jobs := jobs) (mn := mn) (sp := sp) (Hfind := Hfind))
  iintro %reqid ASM
  iapply (wsim_srel_src (Γ := Γ) (α := α) (β := β)
    fl_s fl_t Ist true pt RR E1 E2 g _ _ k_t
    (srel_bind_same_k _ _ (fun x => Tau (k_s x))
      (srel_prehelp_zero (Γ := Γ) (α := α) (β := β)
        jobs mn sp (msk_scp (HelpingOn.scopes mn) msk_true) N reqid)))
  iapply K $$ %reqid ASM

end Run

section SameResultUniverse

variable (R_s : Type (g+1)) (R_t : Type rt)
variable (RR : retr_type.{g+1,g+1,rt} «Σ» R_s R_t)

@[rocq_alias wsim_helping_pend_try_run]
theorem wsim_helping_pend_try_run
    (reqid : Nat) (N : Option Namespace) (arg : SAny.t.{g})
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    {R : Type rt} (itr_t : itree (crisE.{g+1} «Σ») R)
    (ktr_t : R → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset)
    (g : isim_rel.{g+1,g+1,rt} «Σ») :
    ⊢@{iProp «Σ»} iprop(
      HelpPend (hhelp := hhelp) reqid N arg -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        SAny.t.{g} R
        (fun r_s r_t => iprop(
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
          (HelpDone (hhelp := hhelp) reqid r_s -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
              R_s R_t RR true false
              (ktr_s (Any.upcast (T := SAny.t.{g}) r_s)) (ktr_t r_t))))
        true pt
        (SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (ITree.iter (fun arg =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
              SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg)))
        itr_t -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        R_s R_t RR ps pt
        (x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (HelpingOn.try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              mn jobs reqid)) ;;
         ktr_s x_)
        (x <- itr_t ;; ktr_t x)) := by
  iintro Pend SIM
  unfold HelpingOn.try_run
  cForceS (ULift.up (none : Option SAny.t.{g}))
  cForceS (ULift.up N : HelpNamespace.{g+1})
  cForceS (ULift.up arg : ULift.{g+2,g+1} SAny.t.{g})
  cForceS
  iframe Pend
  cStepsS
  let QQ : retr_type.{g+1,g+1,rt} «Σ» SAny.t.{g} R :=
    fun r_s r_t => iprop(
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
      (HelpDone (hhelp := hhelp) reqid r_s -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
          R_s R_t RR true false
          (ktr_s (Any.upcast (T := SAny.t.{g}) r_s)) (ktr_t r_t)))
  cBind QQ [SIM] as (r_s r_t) Q
  icases Q with ⟨W, K⟩
  iapply (wsim_fold (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := R_s) (R_t := R_t) (g := g) (RR := RR)
    (ps := false) (pt := false) (Ew := E1) (E := E2))
  isplitl [W]
  · iexact W
  · cStepsS
    iintro ASM
    cStepsS
    iapply K $$ ASM

/- `HelpingOn.try_run` produces an `SAny.t`, independently of the result type
of the enclosing operation.  Under `ibot`, the heterogeneous bind rule lets us
keep those two universes distinct, as Rocq's universe-polymorphic `wsim_bind`
does. -/
universe prs prt pqt

theorem wsim_helping_pend_try_run_ibot
    (R_s : Type prs) (R_t : Type prt)
    (RR : retr_type.{g+1,prs,prt} «Σ» R_s R_t)
    (reqid : Nat) (N : Option Namespace) (arg : SAny.t.{g})
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    {R : Type pqt} (itr_t : itree (crisE.{g+1} «Σ») R)
    (ktr_t : R → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) :
    ⊢@{iProp «Σ»} iprop(
      HelpPend (hhelp := hhelp) reqid N arg -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        (ibot («Σ» := «Σ»)) SAny.t.{g} R
        (fun r_s r_t => iprop(
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
          (HelpDone (hhelp := hhelp) reqid r_s -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
              (ibot («Σ» := «Σ»)) R_s R_t RR true false
              (ktr_s (Any.upcast (T := SAny.t.{g}) r_s)) (ktr_t r_t))))
        true pt
        (SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (ITree.iter (fun arg =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) N ;;;
              SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg)))
        itr_t -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        (ibot («Σ» := «Σ»)) R_s R_t RR ps pt
        (x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (HelpingOn.try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              mn jobs reqid)) ;;
         ktr_s x_)
        (x <- itr_t ;; ktr_t x)) := by
  iintro Pend SIM
  unfold HelpingOn.try_run
  cForceS (ULift.up (none : Option SAny.t.{g}))
  cForceS (ULift.up N : HelpNamespace.{g+1})
  cForceS (ULift.up arg : ULift.{g+2,g+1} SAny.t.{g})
  cForceS
  iframe Pend
  cStepsS
  let QQ : retr_type.{g+1,g+1,pqt} «Σ» SAny.t.{g} R :=
    fun r_s r_t => iprop(
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
      (HelpDone (hhelp := hhelp) reqid r_s -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
          (ibot («Σ» := «Σ»)) R_s R_t RR true false
          (ktr_s (Any.upcast (T := SAny.t.{g}) r_s)) (ktr_t r_t)))
  cBind QQ [SIM] as (r_s r_t) Q
  icases Q with ⟨W, K⟩
  iapply (wsim_fold (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := R_s) (R_t := R_t) (g := ibot («Σ» := «Σ»)) (RR := RR)
    (ps := false) (pt := false) (Ew := E1) (E := E2))
  isplitl [W]
  · iexact W
  · cStepsS
    iintro ASM
    cStepsS
    iapply K $$ ASM

end SameResultUniverse

section GeneralResultUniverse

variable (R_s : Type rs) (R_t : Type rt)
variable (RR : retr_type.{g+1,rs,rt} «Σ» R_s R_t)

@[rocq_alias wsim_helping_pend_try_run_tail]
theorem wsim_helping_pend_try_run_tail
    (reqid : Nat) (N : Option Namespace) (arg : SAny.t.{g})
    (Irun Iambient : iProp «Σ»)
    (ps pt : Bool)
    (ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    {R : Type r} (itr_t : itree (crisE.{g+1} «Σ») R)
    (ktr_t : R → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset)
    (g : isim_rel.{g+1,rs,rt} «Σ») :
    ⊢@{iProp «Σ»} iprop(
      HelpPend (hhelp := hhelp) reqid N arg -∗
      Irun -∗
      (Irun -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Iambient (E1, E2) g
          R_s R_t RR true pt
          (ret <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
             (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
               (ITree.iter (fun arg =>
                 Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                   (α := α) (β := β) N ;;;
                 SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg)) ;;
           x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
             (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
               (trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                  (agE.Assume (HelpDone reqid ret)) ;;;
                Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
                  (Any.upcast (T := SAny.t.{g}) ret))) ;;
           ktr_s x_)
          (x <- itr_t ;; ktr_t x)) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Iambient (E1, E2) g
        R_s R_t RR ps pt
        (x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (HelpingOn.try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              mn jobs reqid)) ;;
         ktr_s x_)
        (x <- itr_t ;; ktr_t x)) := by
  iintro Pend Irun SIM
  unfold HelpingOn.try_run
  cForceS (ULift.up (none : Option SAny.t.{g}))
  cForceS (ULift.up N : HelpNamespace.{g+1})
  cForceS (ULift.up arg : ULift.{g+2,g+1} SAny.t.{g})
  cForceS
  iframe Pend
  cStepsS
  simp only [itreeS.trigger, itreeS.bind_trigger]
  iapply SIM $$ Irun

@[rocq_alias wsim_HelpDone_help]
theorem wsim_HelpDone_help
    (reqid : Nat) (ret : SAny.t.{g}) (Nhelp : Option Namespace)
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    (itr_t : itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset)
    (g : isim_rel.{g+1,rs,rt} «Σ») :
    ⊢@{iProp «Σ»} iprop(
      HelpDone (hhelp := hhelp) reqid ret -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        R_s R_t RR true pt
        (ktr_s (Any.upcast (T := SchUnit.{g}) (ULift.up ()))) itr_t -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        R_s R_t RR ps pt
        (x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (HelpingOn.help (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              mn jobs (Any.upcast (T := HelpNamespace.{g}) (ULift.up Nhelp)))) ;;
         ktr_s x_) itr_t) := by
  iintro #Done K
  unfold HelpingOn.help
  cStepsS
  cForceS (ULift.up reqid : EventNat.{g+1})
  cForceS (ULift.up (some ret) : ULift.{g+2,g+1} (Option SAny.t.{g}))
  cForceS
  iframe Done
  cStepsS
  iapply K

@[rocq_alias wsim_HelpDone_try_run]
theorem wsim_HelpDone_try_run
    (reqid : Nat) (ret : SAny.t.{g})
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (k_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    (k_t : itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset)
    (g : isim_rel.{g+1,rs,rt} «Σ») :
    ⊢@{iProp «Σ»} iprop(
      HelpDone (hhelp := hhelp) reqid ret -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        R_s R_t RR true pt
        (k_s (Any.upcast (T := SAny.t.{g}) ret)) k_t -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        R_s R_t RR ps pt
        (x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (HelpingOn.try_run (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              mn jobs reqid)) ;;
         k_s x_) k_t) := by
  iintro #Done K
  unfold HelpingOn.try_run
  cForceS (ULift.up (some ret) : ULift.{g+2,g+1} (Option SAny.t.{g}))
  cForceS
  iframe Done
  cStepsS
  iapply K

end GeneralResultUniverse

variable (R_s : Type (g+1)) (R_t : Type rt)
variable (RR : retr_type.{g+1,g+1,rt} «Σ» R_s R_t)

@[rocq_alias wsim_helping_help]
theorem wsim_helping_help
    (reqid : Nat) (N N2 : Namespace) (E : CoPset) (arg : SAny.t.{g})
    (Ist : iProp «Σ»)
    (g : isim_rel.{g+1,g+1,rt} «Σ»)
    (ps pt : Bool)
    (ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    {R : Type rt} (itr_t : itree (crisE.{g+1} «Σ») R)
    (ktr_t : R → itree (crisE.{g+1} «Σ») R_t) :
    ⊢@{iProp «Σ»} iprop(
      HelpPend (hhelp := hhelp) reqid (some N2) arg -∗
      (∃ n : Nat,
        =|n,(↑N : CoPset)|={E,(↑N : CoPset)}=>
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
            ((↑N2 : CoPset), (↑N2 : CoPset)) g SAny.t.{g} R
            (fun r_s r_t => iprop(
              winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                ((↑N2 : CoPset), (↑N2 : CoPset)) ∗
              (HelpDone (hhelp := hhelp) reqid r_s -∗
                wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
                  ((↑N : CoPset), (↑N : CoPset)) g R_s R_t RR true false
                  (ktr_s (Any.upcast (T := SchUnit.{g}) (ULift.up ())))
                  (ktr_t r_t))))
            true pt
            (SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                (ITree.iter (fun arg =>
                  Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) (some N2) ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg)))
            itr_t) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        ((↑N : CoPset), E) g R_s R_t RR ps pt
        (x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (HelpingOn.help (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              mn jobs
              (Any.upcast (T := HelpNamespace.{g}) (ULift.up (some N))))) ;;
         ktr_s x_)
        (x <- itr_t ;; ktr_t x)) := by
  iintro Tkn H
  icases H as (n) SIM
  unfold HelpingOn.help
  cStepsS
  cForceS (ULift.up reqid : EventNat.{g+1})
  cForceS (ULift.up (none : Option SAny.t.{g}))
  cForceS (ULift.up (some N2) : HelpNamespace.{g+1})
  cForceS (ULift.up arg : ULift.{g+2,g+1} SAny.t.{g})
  cForceS
  iframe Tkn
  cStepsS
  imod SIM with SIM
  unfold option_Guarantee
  cNormS
  iapply (WSimForceS.proof (self :=
    wsimForceS_guarantee_src_WP_winv
      (Ewp := (↑N : CoPset)) (Ew := (↑N : CoPset)) (E := (↑N : CoPset))
      Iris.Std.LawfulSet.subset_refl Iris.Std.LawfulSet.subset_refl _))
  isplitl []
  · ipure_intro
    trivial
  unfold option_Assume
  cNormS
  iapply (WSimStepS.proof (self :=
    wsimStepS_assume_src_WP_winv (Ewp := (↑N2 : CoPset)) _))
  iintro _
  have Hmask :
      ((↑N : CoPset) \ (↑N : CoPset)) ∪ (↑N2 : CoPset) =
        (↑N2 : CoPset) := by
    set_solver
  rw [Hmask]
  cNormS
  let QQ : retr_type.{g+1,g+1,rt} «Σ» SAny.t.{g} R :=
    fun r_s r_t => iprop(
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        ((↑N2 : CoPset), (↑N2 : CoPset)) ∗
      (HelpDone (hhelp := hhelp) reqid r_s -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          ((↑N : CoPset), (↑N : CoPset)) g R_s R_t RR true false
          (ktr_s (Any.upcast (T := SchUnit.{g}) (ULift.up ())))
          (ktr_t r_t)))
  cBind QQ [SIM] as (r_s r_t) Q
  icases Q with ⟨W, K⟩
  iapply (wsim_fold (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := R_s) (R_t := R_t) (g := g) (RR := RR)
    (ps := false) (pt := false)
    (Ew := (↑N2 : CoPset)) (E := (↑N2 : CoPset)))
  isplitl [W]
  · iexact W
  cNormS
  iapply (WSimForceS.proof (self :=
    wsimForceS_guarantee_src_WP_winv
      (Ewp := (↑N2 : CoPset)) (Ew := (↑N2 : CoPset)) (E := (↑N2 : CoPset))
      Iris.Std.LawfulSet.subset_refl Iris.Std.LawfulSet.subset_refl _))
  isplitl []
  · ipure_intro
    trivial
  cNormS
  iapply (WSimStepS.proof (self :=
    wsimStepS_assume_src_WP_winv (Ewp := (↑N : CoPset)) _))
  iintro _
  have Hmask2 :
      ((↑N2 : CoPset) \ (↑N2 : CoPset)) ∪ (↑N : CoPset) =
        (↑N : CoPset) := by
    set_solver
  rw [Hmask2]
  cStepsS
  iintro ASM
  cStepsS
  iapply K $$ ASM

/- Rocq can instantiate the result universes of `wsim_helping_help`
independently at its inner helping job and at the enclosing operation.  Lean's
`isim_rel` fixes those universes, so the heterogeneous `ibot` bind bridge is
the direct specialization used when they differ. -/
universe hrs hrt hqt

theorem wsim_helping_help_ibot
    (R_s : Type hrs) (R_t : Type hrt)
    (RR : retr_type.{g+1,hrs,hrt} «Σ» R_s R_t)
    (reqid : Nat) (N N2 : Namespace) (E : CoPset) (arg : SAny.t.{g})
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    {R : Type hqt} (itr_t : itree (crisE.{g+1} «Σ») R)
    (ktr_t : R → itree (crisE.{g+1} «Σ») R_t) :
    ⊢@{iProp «Σ»} iprop(
      HelpPend (hhelp := hhelp) reqid (some N2) arg -∗
      (∃ n : Nat,
        =|n,(↑N : CoPset)|={E,(↑N : CoPset)}=>
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
            ((↑N2 : CoPset), (↑N2 : CoPset)) (ibot («Σ» := «Σ»))
            SAny.t.{g} R
            (fun r_s r_t => iprop(
              winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                ((↑N2 : CoPset), (↑N2 : CoPset)) ∗
              (HelpDone (hhelp := hhelp) reqid r_s -∗
                wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
                  ((↑N : CoPset), (↑N : CoPset)) (ibot («Σ» := «Σ»))
                  R_s R_t RR true false
                  (ktr_s (Any.upcast (T := SchUnit.{g}) (ULift.up ())))
                  (ktr_t r_t))))
            true pt
            (SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                (ITree.iter (fun arg =>
                  Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) (some N2) ;;;
                  SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg)))
            itr_t) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        ((↑N : CoPset), E) (ibot («Σ» := «Σ»)) R_s R_t RR ps pt
        (x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (HelpingOn.help (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              mn jobs
              (Any.upcast (T := HelpNamespace.{g}) (ULift.up (some N))))) ;;
         ktr_s x_)
        (x <- itr_t ;; ktr_t x)) := by
  iintro Tkn H
  icases H as (n) SIM
  unfold HelpingOn.help
  cStepsS
  cForceS (ULift.up reqid : EventNat.{g+1})
  cForceS (ULift.up (none : Option SAny.t.{g}))
  cForceS (ULift.up (some N2) : HelpNamespace.{g+1})
  cForceS (ULift.up arg : ULift.{g+2,g+1} SAny.t.{g})
  cForceS
  iframe Tkn
  cStepsS
  imod SIM with SIM
  unfold option_Guarantee
  cNormS
  iapply (WSimForceS.proof (self :=
    wsimForceS_guarantee_src_WP_winv
      (Ewp := (↑N : CoPset)) (Ew := (↑N : CoPset)) (E := (↑N : CoPset))
      Iris.Std.LawfulSet.subset_refl Iris.Std.LawfulSet.subset_refl _))
  isplitl []
  · ipure_intro
    trivial
  unfold option_Assume
  cNormS
  iapply (WSimStepS.proof (self :=
    wsimStepS_assume_src_WP_winv (Ewp := (↑N2 : CoPset)) _))
  iintro _
  have Hmask :
      ((↑N : CoPset) \ (↑N : CoPset)) ∪ (↑N2 : CoPset) =
        (↑N2 : CoPset) := by
    set_solver
  rw [Hmask]
  cNormS
  let QQ : retr_type.{g+1,g+1,hqt} «Σ» SAny.t.{g} R :=
    fun r_s r_t => iprop(
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        ((↑N2 : CoPset), (↑N2 : CoPset)) ∗
      (HelpDone (hhelp := hhelp) reqid r_s -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          ((↑N : CoPset), (↑N : CoPset)) (ibot («Σ» := «Σ»))
          R_s R_t RR true false
          (ktr_s (Any.upcast (T := SchUnit.{g}) (ULift.up ())))
          (ktr_t r_t)))
  cBind QQ [SIM] as (r_s r_t) Q
  icases Q with ⟨W, K⟩
  iapply (wsim_fold (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := R_s) (R_t := R_t) (g := ibot («Σ» := «Σ»)) (RR := RR)
    (ps := false) (pt := false)
    (Ew := (↑N2 : CoPset)) (E := (↑N2 : CoPset)))
  isplitl [W]
  · iexact W
  cNormS
  iapply (WSimForceS.proof (self :=
    wsimForceS_guarantee_src_WP_winv
      (Ewp := (↑N2 : CoPset)) (Ew := (↑N2 : CoPset)) (E := (↑N2 : CoPset))
      Iris.Std.LawfulSet.subset_refl Iris.Std.LawfulSet.subset_refl _))
  isplitl []
  · ipure_intro
    trivial
  cNormS
  iapply (WSimStepS.proof (self :=
    wsimStepS_assume_src_WP_winv (Ewp := (↑N : CoPset)) _))
  iintro _
  have Hmask2 :
      ((↑N2 : CoPset) \ (↑N2 : CoPset)) ∪ (↑N : CoPset) =
        (↑N : CoPset) := by
    set_solver
  rw [Hmask2]
  cStepsS
  iintro ASM
  cStepsS
  iapply K $$ ASM

@[rocq_alias wsim_helping_help_none]
theorem wsim_helping_help_none
    (reqid : Nat) (arg : SAny.t.{g})
    (Irun Iambient : iProp «Σ»)
    (g : isim_rel.{g+1,g+1,rt} «Σ»)
    (ps pt : Bool)
    (ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    {R : Type rt} (itr_t : itree (crisE.{g+1} «Σ») R)
    (ktr_t : R → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) :
    ⊢@{iProp «Σ»} iprop(
      HelpPend (hhelp := hhelp) reqid none arg -∗
      Irun -∗
      (Irun -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Iambient (E1, E2) g
          SAny.t.{g} R
          (fun r_s r_t => iprop(
            Irun ∗ winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
            (HelpDone (hhelp := hhelp) reqid r_s -∗ Irun -∗
              wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Iambient (E1, E2) g
                R_s R_t RR true false
                (ktr_s (Any.upcast (T := SchUnit.{g}) (ULift.up ()))) (ktr_t r_t))))
          true pt
          (SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (ITree.iter (fun arg =>
                Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) none ;;;
                SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg)))
          itr_t) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Iambient (E1, E2) g
        R_s R_t RR ps pt
        (x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (HelpingOn.help (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              mn jobs (Any.upcast (T := HelpNamespace.{g}) (ULift.up none)))) ;;
         ktr_s x_)
        (x <- itr_t ;; ktr_t x)) := by
  iintro Pend Irun SIM
  unfold HelpingOn.help
  cStepsS
  cForceS (ULift.up reqid : EventNat.{g+1})
  cForceS (ULift.up (none : Option SAny.t.{g}))
  cForceS (ULift.up none : HelpNamespace.{g+1})
  cForceS (ULift.up arg : ULift.{g+2,g+1} SAny.t.{g})
  cForceS
  iframe Pend
  unfold option_Guarantee option_Assume
  cStepsS
  ihave SIM := SIM $$ Irun
  let QQ : retr_type.{g+1,g+1,rt} «Σ» SAny.t.{g} R :=
    fun r_s r_t => iprop(
      Irun ∗ winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
      (HelpDone (hhelp := hhelp) reqid r_s -∗ Irun -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Iambient (E1, E2) g
          R_s R_t RR true false
          (ktr_s (Any.upcast (T := SchUnit.{g}) (ULift.up ()))) (ktr_t r_t)))
  cBind QQ [SIM] as (r_s r_t) Q
  icases Q with ⟨Irun, W, K⟩
  iapply (wsim_fold (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Iambient)
    (R_s := R_s) (R_t := R_t) (g := g) (RR := RR)
    (ps := false) (pt := false) (Ew := E1) (E := E2))
  isplitl [W]
  · iexact W
  cStepsS
  iintro ASM
  cStepsS
  iapply K $$ ASM Irun

@[rocq_alias wsim_helping_help_none_stateless]
theorem wsim_helping_help_none_stateless
    (reqid : Nat) (arg : SAny.t.{g})
    (Ist : iProp «Σ»)
    (g : isim_rel.{g+1,g+1,rt} «Σ»)
    (ps pt : Bool)
    (ktr_s : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_s)
    {R : Type rt} (itr_t : itree (crisE.{g+1} «Σ») R)
    (ktr_t : R → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) :
    ⊢@{iProp «Σ»} iprop(
      HelpPend (hhelp := hhelp) reqid none arg -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        SAny.t.{g} R
        (fun r_s r_t => iprop(
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
          (HelpDone (hhelp := hhelp) reqid r_s -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
              R_s R_t RR true false
              (ktr_s (Any.upcast (T := SchUnit.{g}) (ULift.up ()))) (ktr_t r_t))))
        true pt
        (SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (ITree.iter (fun arg =>
              Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) none ;;;
              SB.sandbox (msk_pure («Σ» := «Σ»)) (jobs arg)) arg)))
        itr_t -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
        R_s R_t RR ps pt
        (x_ <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (HelpingOn.help (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              mn jobs (Any.upcast (T := HelpNamespace.{g}) (ULift.up none)))) ;;
         ktr_s x_)
        (x <- itr_t ;; ktr_t x)) := by
  iintro Pend SIM
  unfold HelpingOn.help
  cStepsS
  cForceS (ULift.up reqid : EventNat.{g+1})
  cForceS (ULift.up (none : Option SAny.t.{g}))
  cForceS (ULift.up none : HelpNamespace.{g+1})
  cForceS (ULift.up arg : ULift.{g+2,g+1} SAny.t.{g})
  cForceS
  iframe Pend
  unfold option_Guarantee option_Assume
  cStepsS
  let QQ : retr_type.{g+1,g+1,rt} «Σ» SAny.t.{g} R :=
    fun r_s r_t => iprop(
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
      (HelpDone (hhelp := hhelp) reqid r_s -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g
          R_s R_t RR true false
          (ktr_s (Any.upcast (T := SchUnit.{g}) (ULift.up ()))) (ktr_t r_t)))
  cBind QQ [SIM] as (r_s r_t) Q
  icases Q with ⟨W, K⟩
  iapply (wsim_fold (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := R_s) (R_t := R_t) (g := g) (RR := RR)
    (ps := false) (pt := false) (Ew := E1) (E := E2))
  isplitl [W]
  · iexact W
  cStepsS
  iintro ASM
  cStepsS
  iapply K $$ ASM

end WSimRules

end
end CRIS
