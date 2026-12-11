/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Common.StatePredicate
public import CRIS.Modules.LMod
public import CRIS.Modules.Mod
public import CRIS.Simulations.MSim.MSim
public import CRIS.Simulations.MSim.MSimFacts
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.ISim
public import CRIS.Simulations.MSim.TacticsCommon
public import CRIS.Simulations.MSim.ITactics
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Iris simulation invariant framing

Lean port of `theories/simulations/msim/ISimFrame.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section ISIM_FRAME

universe g rs rt

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]

@[rocq_alias isim_ist_acc]
theorem isim_ist_acc
    (ctx : contextuality) (P Q R : iProp «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (fl_src : GMap fname (Option (fbody.{g} «Σ»)))
    (fl_tgt : GMap fname (Option (fbody.{g} «Σ»)))
    (ps pt : Bool)
    (i_s : itree (crisE.{g} «Σ») Rs)
    (i_t : itree (crisE.{g} «Σ») Rt) :
    iprop(□ (Q ∗-∗ P ∗ R)) ⊢
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := P) (ibot («Σ» := «Σ»)) RR ps pt i_s i_t -∗
      R -∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Q) (ibot («Σ» := «Σ»))
        (fun rs rt => iprop(R ∗ RR rs rt)) ps pt i_s i_t := by
  iintro ACC SIM HR
  ihave H : iprop(
      (((□ (Q ∗-∗ P ∗ R)) ∗ R) ∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := P) (ibot («Σ» := «Σ»)) RR ps pt i_s i_t))
      $$ [ACC HR SIM]
  · isplitl [ACC HR]
    · iframe
    · iexact SIM
  apply entails_pointwise
  intro fmr WF Hsep
  rcases Own_split (a := fmr)
      (P := iprop((□ (Q ∗-∗ P ∗ R)) ∗ R))
      (Q := isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := P) (ibot («Σ» := «Σ»)) RR ps pt i_s i_t)
      Hsep WF with
    ⟨fmrAR, fmr0, Hfmr, HAR, HSIM⟩
  let gf_old : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    fun r Rs Rt RR => _msim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := P) r RR
  let gf_new : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    fun r Rs Rt RR => _msim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Q) r RR
  have SIMbot :
      gpaco8 gf_old (cpn8 gf_old) Bot8 Bot8 Rs Rt RR ps pt i_s i_t fmr0 :=
    isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := P) (grel := ibot («Σ» := «Σ»)) (grel' := Bot8)
      (ps := ps) (pt := pt) (RR := RR) (sti_src := i_s) (sti_tgt := i_t)
      (iP := isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := P) (ibot («Σ» := «Σ»)) RR ps pt i_s i_t)
      (fmr := fmr0) .rfl HSIM (iunlift_ibot («Σ» := «Σ»))
  have SIMmsim :
      msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := P) RR ps pt i_s i_t fmr0 :=
    gpaco8_init gf_old (cpn8 gf_old)
      (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := P))
      (cpn8_wcompat gf_old
        (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := P)))
      Rs Rt RR ps pt i_s i_t fmr0 SIMbot
  have FMR : (Own fmr : iProp «Σ») ⊢ iprop(
      |==> (((□ (Q ∗-∗ P ∗ R)) ∗ R) ∗ Own fmr0)) := by
    rw [Hfmr, Own_op]
    iintro H
    icases H with ⟨HARown, Hfmr0⟩
    imodintro
    isplitl [HARown]
    · iapply HAR
      iexact HARown
    · iexact Hfmr0
  have SIMframed :
      msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Q) (fun rs rt => iprop(R ∗ RR rs rt))
        ps pt i_s i_t fmr :=
    msim_ist_frame (contextual := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (RR := RR) (P := P) (Q := Q) (R := R) (ps := ps) (pt := pt)
      (i_s := i_s) (i_t := i_t) (fmr0 := fmr0) (fmr := fmr) SIMmsim FMR
  have SIMseed :
      paco8 gf_new (iunlift (ibot.{g,rs,rt} («Σ» := «Σ»)))
        Rs Rt (fun rs rt => iprop(R ∗ RR rs rt)) ps pt i_s i_t fmr :=
    paco8_mon gf_new Rs Rt (fun rs rt => iprop(R ∗ RR rs rt))
      ps pt i_s i_t fmr Bot8 (iunlift (ibot.{g,rs,rt} («Σ» := «Σ»)))
      SIMframed (fun _ _ _ _ _ _ _ _ h => False.elim h)
  exact isim_final (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Q) (grel := ibot («Σ» := «Σ»)) (ps := ps) (pt := pt)
      (RR := fun rs rt => iprop(R ∗ RR rs rt))
      (sti_src := i_s) (sti_tgt := i_t) (fmr := fmr)
      (gpaco8_final gf_new (cpn8 gf_new)
        (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Q))
        Bot8 (iunlift (ibot.{g,rs,rt} («Σ» := «Σ»)))
        Rs Rt (fun rs rt => iprop(R ∗ RR rs rt)) ps pt i_s i_t fmr
        (Or.inr SIMseed))

@[rocq_alias isim_fsem_ist_acc]
private theorem isim_fsem_ist_acc
    (ctx : contextuality)
    (fl_src : GMap fname (Option (fbody.{g} «Σ»)))
    (fl_tgt : GMap fname (Option (fbody.{g} «Σ»)))
    (P Q : iProp «Σ») (fs ft : fbody.{g} «Σ») :
    ⊢@{iProp «Σ»} iprop((□ (Q -∗ P ∗ (P -∗ Q))) -∗
      isim_fsem (Γ := Γ) (α := α) (β := β) fl_src fl_tgt P ctx fs ft -∗
      isim_fsem (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Q ctx fs ft) := by
  iintro #ACC FSIM
  iunfold isim_fsem in FSIM
  icases FSIM with #FSIM
  iunfold isim_fsem
  iintro !# %arg HQ W
  ihave ACC' := ACC $$ HQ
  icases ACC' with ⟨HP, CLOSE⟩
  ihave SIM := FSIM $$ %arg
  ihave SIM := SIM $$ HP
  ihave SIM := SIM $$ W
  iapply (isim_mono (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Q) (grel := ibot («Σ» := «Σ»)) (ps := false) (pt := false)
    (RR0 := fun rs rt => iprop((P -∗ Q) ∗ ist_with_eq P rs rt))
    (RR1 := ist_with_eq Q) (i_src := fs arg) (i_tgt := ft arg))
  · intro rs rt
    unfold ist_with_eq
    iintro H
    icases H with ⟨CLOSE, ⟨%EQ, HP⟩⟩
    isplitl []
    · ipure_intro
      exact EQ
    · iapply CLOSE
      iexact HP
  · iapply (isim_ist_acc (ctx := ctx) (P := P) (Q := Q)
      (R := iprop(P -∗ Q)) (RR := ist_with_eq P)
      (fl_src := fl_src) (fl_tgt := fl_tgt) (ps := false) (pt := false)
      (i_s := fs arg) (i_t := ft arg)) $$ [] SIM CLOSE
    iintro !#
    isplit
    · iapply ACC
    · iintro H
      icases H with ⟨HP, CLOSE⟩
      iapply CLOSE
      iexact HP

end ISIM_FRAME

section ISIM_SIM_FUNS_FRAME

universe g

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]

@[rocq_alias ISim_sim_funs_ist_acc]
theorem ISim_sim_funs_ist_acc
    (ctx : contextuality) (Ks Kt : Mod.t.{g} «Σ»)
    (P Q : stateGS «Σ» → iProp «Σ»)
    (Ms Mt : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} iprop((□ ∀ STATE, Q STATE -∗ P STATE ∗ (P STATE -∗ Q STATE)) -∗
      ISim.sim_funs (Γ := Γ) (α := α) (β := β) ctx Ks Kt P Ms Mt -∗
      ISim.sim_funs (Γ := Γ) (α := α) (β := β) ctx Ks Kt Q Ms Mt) := by
  iintro #ACC SIM
  iunfold ISim.sim_funs in SIM
  iunfold ISim.sim_funs
  iintro %WF
  ispecialize SIM $$ [#]
  · ipure_intro
    exact WF
  icases SIM with ⟨%PURE, SIM⟩
  isplitl []
  · ipure_intro
    exact PURE
  · iintro %fn %IN
    ispecialize SIM $$ %fn
    ispecialize SIM $$ [#]
    · ipure_intro
      exact IN
    iunfold ISim.sim_fun in SIM
    iunfold ISim.sim_fun
    iintro %STATE %WFS %WFT %fs %LOOK
    ispecialize SIM $$ %STATE
    ispecialize SIM $$ [#]
    · ipure_intro
      exact WFS
    ispecialize SIM $$ [#]
    · ipure_intro
      exact WFT
    ispecialize SIM $$ %fs
    ispecialize SIM $$ [#]
    · ipure_intro
      exact LOOK
    icases SIM with ⟨%ft, ⟨%LOOKT, FSIM⟩⟩
    iexists ft
    isplitl []
    · ipure_intro
      exact LOOKT
    · iapply (isim_fsem_ist_acc (Γ := Γ) (α := α) (β := β)
        (ctx := ctx) (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
        (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt))
        (P := P STATE) (Q := Q STATE) (fs := fs) (ft := ft))
      · ispecialize ACC $$ %STATE
        iexact ACC
      · iexact FSIM

end ISIM_SIM_FUNS_FRAME

end CRIS
