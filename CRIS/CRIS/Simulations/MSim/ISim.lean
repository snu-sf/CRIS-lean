/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.MSim
public import CRIS.Simulations.MSim.FnsemLookup
public import CRIS.Modules.Mod
public import Iris.ProofMode
public import Paco.gpaco8
public import Paco.gpacotac
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Iris-level module simulation

Lean port of `theories/simulations/msim/ISim.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

section SIM

universe g rs rt u

variable {«Σ» : GRA.{g+1}}
variable [stateGS «Σ»]
variable (ctx : contextuality)
variable (fl_src : GMap fname (Option (fbody.{g} «Σ»)))
variable (fl_tgt : GMap fname (Option (fbody.{g} «Σ»)))
variable (Ist : iProp «Σ»)

/-- Iris-level module-simulation relation. -/
@[rocq_alias ISim.rel]
abbrev isim_rel («Σ» : GRA.{g+1}) :=
  (Rs : Type rs) -> (Rt : Type rt) -> retr_type.{g,rs,rt} «Σ» Rs Rt ->
    Bool -> Bool ->
    itree (crisE.{g} «Σ») Rs -> itree (crisE.{g} «Σ») Rt -> iProp «Σ»

/-- Unlift an Iris-level relation into a resource-indexed Paco relation. -/
@[rocq_alias iunlift]
inductive iunlift
    (r : isim_rel.{g,rs,rt} «Σ») :
    msim_rel.{g,rs,rt} «Σ» where
  | unlift_intro
      {Rs : Type rs} {Rt : Type rt}
      {RR : retr_type.{g,rs,rt} «Σ» Rs Rt}
      {ps pt : Bool}
      {sti_src : itree (crisE.{g} «Σ») Rs}
      {sti_tgt : itree (crisE.{g} «Σ») Rt}
      {res : GRAUR «Σ»}
      (WF : ✓ res)
      (REL : (Own res : iProp «Σ») ⊢ iprop(|==> r Rs Rt RR ps pt sti_src sti_tgt)) :
      iunlift r Rs Rt RR ps pt sti_src sti_tgt res

/-- Bottom Iris-level simulation relation. -/
@[rocq_alias ibot]
def ibot : isim_rel.{g,rs,rt} «Σ» :=
  fun _ _ _ _ _ _ _ => iprop(False)

/-- Iris-level wrapper around the Paco module simulation. -/
@[rocq_alias isim]
def isim
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) : iProp «Σ» where
  holds res :=
    gpaco8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)))
      Bot8 (iunlift grel) Rs Rt RR ps pt i_src i_tgt res
  invalid res Hinvalid := by
    guclo (msim_wfC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist))
    exact msim_wfC.msim_wfC_intro RR ps pt i_src i_tgt res (fun WF =>
      False.elim (Hinvalid WF))
  mono := by
    intro res res' SIM EXT
    guclo (msim_extendC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist))
    exact msim_extendC.msim_extendC_intro RR ps pt i_src i_tgt res res' SIM EXT

@[rocq_alias iunlift_ibot]
theorem iunlift_ibot :
    iunlift (ibot.{g,rs,rt} («Σ» := «Σ»)) <8= Bot8 := by
  intro Rs Rt RR ps pt sti_src sti_tgt res PR
  cases PR with
  | unlift_intro WF REL =>
      exact Own_bupd_pure_soundness (a := res) (P := False) WF REL

@[rocq_alias isim_init]
theorem isim_init
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (grel' : msim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (sti_src : itree (crisE.{g} «Σ») Rs)
    (sti_tgt : itree (crisE.{g} «Σ») Rt)
    (iP : iProp «Σ») (fmr : GRAUR «Σ»)
    (ENTAIL : iP ⊢ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt sti_src sti_tgt)
    (CUR : (Own fmr : iProp «Σ») ⊢ iP)
    (LEG : iunlift grel <8= grel') :
    gpaco8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)))
      Bot8 grel' Rs Rt RR ps pt sti_src sti_tgt fmr := by
  guclo (msim_wfC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine msim_wfC.msim_wfC_intro RR ps pt sti_src sti_tgt fmr ?_
  intro WF
  have SIMent :
      (Own fmr : iProp «Σ») ⊢ isim (ctx := ctx) (fl_src := fl_src)
        (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps pt sti_src sti_tgt :=
    CUR.trans ENTAIL
  exact gpaco8_mon
    (Own_general_soundness (a := fmr) (P := isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps pt sti_src sti_tgt) WF SIMent)
    (fun Rs Rt RR ps pt sti_src sti_tgt fmr h => False.elim h)
    LEG

@[rocq_alias isim_final]
theorem isim_final
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (sti_src : itree (crisE.{g} «Σ») Rs)
    (sti_tgt : itree (crisE.{g} «Σ») Rt)
    (fmr : GRAUR «Σ»)
    (SIM : gpaco8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)))
      Bot8 (iunlift grel) Rs Rt RR ps pt sti_src sti_tgt fmr) :
    (Own fmr : iProp «Σ») ⊢ isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps pt sti_src sti_tgt := by
  apply Own_general_completeness
  exact SIM

@[rocq_alias iunlift_mon]
theorem iunlift_mon
    (r0 r1 : isim_rel.{g,rs,rt} «Σ»)
    (MON : ∀ Rs Rt RR ps pt sti_src sti_tgt,
      r0 Rs Rt RR ps pt sti_src sti_tgt ⊢
        iprop(|==> r1 Rs Rt RR ps pt sti_src sti_tgt)) :
    iunlift r0 <8= iunlift r1 := by
  intro Rs Rt RR ps pt sti_src sti_tgt res PR
  cases PR with
  | unlift_intro WF REL =>
      refine iunlift.unlift_intro WF ?_
      exact REL.trans
        ((BIUpdate.mono (MON Rs Rt RR ps pt sti_src sti_tgt)).trans BIUpdate.trans)

@[rocq_alias isim_mono_knowledge]
theorem isim_mono_knowledge
    (g0 g1 : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (sti_src : itree (crisE.{g} «Σ») Rs)
    (sti_tgt : itree (crisE.{g} «Σ») Rt)
    (MON1 : ∀ Rs Rt RR ps pt sti_src sti_tgt,
      g0 Rs Rt RR ps pt sti_src sti_tgt ⊢
        iprop(|==> g1 Rs Rt RR ps pt sti_src sti_tgt)) :
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) g0 RR ps pt sti_src sti_tgt ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) g1 RR ps pt sti_src sti_tgt := by
  intro fmr WF SIM
  exact gpaco8_mon SIM
    (fun Rs Rt RR ps pt sti_src sti_tgt fmr h => False.elim h)
    (iunlift_mon (r0 := g0) (r1 := g1) MON1)

@[rocq_alias isim_mono]
theorem isim_mono
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR0 RR1 : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt)
    (MONO : ∀ ret_src ret_tgt,
      RR0 ret_src ret_tgt ⊢ RR1 ret_src ret_tgt) :
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR0 ps pt i_src i_tgt ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR1 ps pt i_src i_tgt := by
  intro fmr WF SIM
  rw [← itreeS.bind_ret_r i_src, ← itreeS.bind_ret_r i_tgt]
  guclo (msim_bindC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine msim_bindC.msim_bindC_intro (QQ := RR0) (ps := ps) (pt := pt)
    (i_src := i_src) (i_tgt := i_tgt) (fmr := fmr) (RR := RR1)
    (k_src := fun ret_src => Ret (E := crisE.{g} «Σ») ret_src)
    (k_tgt := fun ret_tgt => Ret (E := crisE.{g} «Σ») ret_tgt)
    SIM ?_
  intro ret_src ret_tgt fmr0 «RET»
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_ret True.intro false false fmr0 ret_src ret_tgt
    («RET».trans (BIUpdate.mono (MONO ret_src ret_tgt))))

@[rocq_alias isim_upd]
theorem isim_upd
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src i_tgt := by
  intro fmr WF SIM
  guclo (msim_updateC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact msim_updateC.msim_updateC_intro RR ps pt i_src i_tgt fmr
    (by
      intro WF'
      have SIM' : (UPred.bupd (isim (ctx := ctx) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps pt i_src i_tgt) : iProp «Σ»).holds fmr :=
        SIM
      rw [UPred.bupd_apply] at SIM'
      rcases SIM' with ⟨fmr0, Hsim⟩
      have Hunit := Hsim Discrete.CMRA.unit (by simpa [Discrete.CMRA.unit_right_id] using WF')
      refine ⟨fmr0, Hunit.2, Own_Upd ?_⟩
      intro mz Hmz
      cases mz with
      | none =>
          simpa [Discrete.CMRA.unit_right_id] using! (Hsim Discrete.CMRA.unit (by
            simpa [Discrete.CMRA.unit_right_id] using! Hmz)).1
      | some yf =>
          exact (Hsim yf Hmz).1)

@[rocq_alias isim_elim_upd]
instance isim_elim_upd
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt)
    (P : iProp «Σ») (p : Bool) :
    Iris.ProofMode.ElimModal True p io false (iprop(|==> P) : iProp «Σ») P
      (isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps pt i_src i_tgt)
      (isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps pt i_src i_tgt) where
  elim_modal _ :=
    (BI.sep_mono_left (P := iprop(□?p (|==> P))) (P' := iprop(|==> P))
      (Q := iprop((P : iProp «Σ») -∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps pt i_src i_tgt))
      BI.intuitionisticallyIf_elim).trans <|
    Iris.bupd_frame_right.trans <|
    (BIUpdate.mono BI.wand_elim_right).trans
      (isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel ps pt RR i_src i_tgt)

abbrev isim_wand_ctx
    {Rs : Type rs} {Rt : Type rt}
    (RR RR' : retr_type.{g,rs,rt} «Σ» Rs Rt) : iProp «Σ» :=
  iprop(∀ (ret_src : Rs) (ret_tgt : Rt),
    RR' ret_src ret_tgt -∗ RR ret_src ret_tgt)

@[rocq_alias isim_wand]
theorem isim_wand
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR RR' : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(isim_wand_ctx (RR := RR) (RR' := RR') ∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR' ps pt i_src i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src i_tgt := by
  intro fmrc WF H
  let CTX : iProp «Σ» := isim_wand_ctx (RR := RR) (RR' := RR')
  have Hsep :
      (UPred.sep CTX (isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR' ps pt i_src i_tgt)).holds fmrc := H
  rw [UPred.sep_apply] at Hsep
  rcases Hsep WF with ⟨fctx, fsim, hfmrc, HCTX, HSIM⟩
  have WFsim : ✓ fsim := by
    rw [hfmrc] at WF
    exact Discrete.CMRA.valid_op_right WF
  guclo (msim_frameC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine msim_frameC.msim_frameC_intro RR ps pt i_src i_tgt fsim fmrc CTX ?_ ?_
  · have SIMent :
        (Own fsim : iProp «Σ») ⊢
          isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) grel (fun s t => iprop(CTX -∗ RR s t)) ps pt i_src i_tgt := by
      refine (Own_general_completeness HSIM).trans ?_
      apply isim_mono (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel ps pt RR' (fun s t => iprop(CTX -∗ RR s t))
        i_src i_tgt
      intro ret_src ret_tgt
      apply BI.wand_intro
      have Hctx :
          CTX ⊢ iprop(RR' ret_src ret_tgt -∗ RR ret_src ret_tgt) := by
        exact (forall_elim ret_src).trans (forall_elim ret_tgt)
      exact BI.sep_symm.trans (BI.wand_elim Hctx)
    exact Own_general_soundness (a := fsim) (P := isim (ctx := ctx)
      (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist) grel
      (fun s t => iprop(CTX -∗ RR s t)) ps pt i_src i_tgt) WFsim SIMent
  · refine (Own_general_completeness ?_).trans BIUpdate.intro
    change (UPred.sep (Own fsim : iProp «Σ») CTX).holds fmrc
    rw [UPred.sep_apply]
    intro WF'
    refine ⟨fsim, fctx, ?_, ?_, HCTX⟩
    · rw [hfmrc, Discrete.CMRA.comm]
    · show (Own fsim : iProp «Σ»).holds fsim
      rw [Own_eq]
      unfold Own_def
      rw [UPred.ownM_apply]
      intro _
      exact inc_refl fsim

@[rocq_alias isim_frame]
theorem isim_frame
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt)
    (P : iProp «Σ») :
    iprop(P ∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel (fun ret_src ret_tgt => iprop(P ∗ RR ret_src ret_tgt))
      ps pt i_src i_tgt := by
  have HPctx : P ⊢
      isim_wand_ctx
        (RR := fun ret_src ret_tgt => iprop(P ∗ RR ret_src ret_tgt))
        (RR' := RR) := by
    unfold isim_wand_ctx
    apply forall_intro
    intro ret_src
    apply forall_intro
    intro ret_tgt
    apply BI.wand_intro
    exact .rfl
  exact (BI.sep_mono_left (P := P)
    (P' := isim_wand_ctx
      (RR := fun ret_src ret_tgt => iprop(P ∗ RR ret_src ret_tgt)) (RR' := RR))
    (Q := isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src i_tgt) HPctx).trans
    (isim_wand (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel ps pt
      (fun ret_src ret_tgt => iprop(P ∗ RR ret_src ret_tgt))
      RR i_src i_tgt)

@[rocq_alias isim_bind]
theorem isim_bind
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt} {Qs : Type rs} {Qt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (QQ : retr_type.{g,rs,rt} «Σ» Qs Qt)
    (i_src : itree (crisE.{g} «Σ») Qs)
    (i_tgt : itree (crisE.{g} «Σ») Qt)
    (k_src : Qs -> itree (crisE.{g} «Σ») Rs)
    (k_tgt : Qt -> itree (crisE.{g} «Σ») Rt) :
    iprop(isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel QQ ps pt i_src i_tgt ∗
      (∀ ret_src ret_tgt,
        QQ ret_src ret_tgt -∗
          isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) grel RR false false
            (k_src ret_src) (k_tgt ret_tgt))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (ret_src <- i_src ;; k_src ret_src)
      (ret_tgt <- i_tgt ;; k_tgt ret_tgt) := by
  intro fmrc WF H
  let CONT : iProp «Σ» :=
    iprop(∀ ret_src ret_tgt,
      QQ ret_src ret_tgt -∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR false false
          (k_src ret_src) (k_tgt ret_tgt))
  have Hsep :
      (UPred.sep
        (isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel QQ ps pt i_src i_tgt)
        CONT).holds fmrc := H
  rw [UPred.sep_apply] at Hsep
  rcases Hsep WF with ⟨fsim, fcont, hfmrc, HSIM, HCONT⟩
  have HCONTent : (Own fcont : iProp «Σ») ⊢ CONT :=
    Own_general_completeness HCONT
  let QQf : retr_type.{g,rs,rt} «Σ» Qs Qt :=
    fun ret_src ret_tgt => iprop(Own fcont ∗ QQ ret_src ret_tgt)
  guclo (msim_bindC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine msim_bindC.msim_bindC_intro (QQ := QQf) (ps := ps) (pt := pt)
    (i_src := i_src) (i_tgt := i_tgt) (fmr := fmrc) (RR := RR)
    (k_src := k_src) (k_tgt := k_tgt) ?_ ?_
  · apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel (iunlift grel) ps pt QQf i_src i_tgt
      iprop(Own fcont ∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel QQ ps pt i_src i_tgt) fmrc
    · exact isim_frame (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel QQ ps pt i_src i_tgt (Own fcont)
    · rw [hfmrc, Own_op]
      iintro ⟨Hsim, Hcont⟩
      isplitl [Hcont]
      · iexact Hcont
      · iapply (Own_general_completeness HSIM)
        iexact Hsim
    · intro Rs Rt RR ps pt i_src i_tgt fmr h
      exact h
  · intro ret_src ret_tgt fmr0 «RET»
    apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel (iunlift grel) false false RR
      (k_src ret_src) (k_tgt ret_tgt)
      iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR false false
        (k_src ret_src) (k_tgt ret_tgt)) fmr0
    · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel false false RR
        (k_src ret_src) (k_tgt ret_tgt)
    · have HCONTspec : (Own fcont : iProp «Σ») ⊢
          iprop(QQ ret_src ret_tgt -∗
            isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) grel RR false false
              (k_src ret_src) (k_tgt ret_tgt)) := by
        exact HCONTent.trans
          ((forall_elim ret_src).trans (forall_elim ret_tgt))
      iintro Hown
      imod «RET» $$ Hown with ⟨Hcont, HQQ⟩
      ihave Hwand := HCONTspec $$ Hcont
      imodintro
      iapply Hwand
      iexact HQQ
    · intro Rs Rt RR ps pt i_src i_tgt fmr h
      exact h

/- `isim_bind` is universe-polymorphic in Rocq.  Lean needs a separate bridge
when the intermediate return universes differ from the final ones.  The bottom
knowledge relation is the case used by closed CRIS simulations. -/
theorem isim_bind_ibot.{qs,qt}
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt} {Qs : Type qs} {Qt : Type qt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (QQ : retr_type.{g,qs,qt} «Σ» Qs Qt)
    (i_src : itree (crisE.{g} «Σ») Qs)
    (i_tgt : itree (crisE.{g} «Σ») Qt)
    (k_src : Qs → itree (crisE.{g} «Σ») Rs)
    (k_tgt : Qt → itree (crisE.{g} «Σ») Rt) :
    iprop(isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) (ibot («Σ» := «Σ»)) QQ ps pt i_src i_tgt ∗
      (∀ ret_src ret_tgt, QQ ret_src ret_tgt -∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) (ibot («Σ» := «Σ»)) RR false false
          (k_src ret_src) (k_tgt ret_tgt))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) (ibot («Σ» := «Σ»)) RR ps pt
      (ret_src <- i_src ;; k_src ret_src)
      (ret_tgt <- i_tgt ;; k_tgt ret_tgt) := by
  intro fmrc WF H
  let CONT : iProp «Σ» :=
    iprop(∀ ret_src ret_tgt, QQ ret_src ret_tgt -∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) (ibot («Σ» := «Σ»)) RR false false
        (k_src ret_src) (k_tgt ret_tgt))
  have Hsep :
      (UPred.sep
        (isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) (ibot («Σ» := «Σ»)) QQ ps pt i_src i_tgt)
        CONT).holds fmrc := H
  rw [UPred.sep_apply] at Hsep
  rcases Hsep WF with ⟨fsim, fcont, hfmrc, HSIM, HCONT⟩
  have HCONTent : (Own fcont : iProp «Σ») ⊢ CONT :=
    Own_general_completeness HCONT
  let QQf : retr_type.{g,qs,qt} «Σ» Qs Qt :=
    fun ret_src ret_tgt ↦ iprop(Own fcont ∗ QQ ret_src ret_tgt)
  let gfQ : msim_rel.{g,qs,qt} «Σ» → msim_rel.{g,qs,qt} «Σ» :=
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  let gfR : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  have HSIMbot :
      gpaco8 gfQ (cpn8 gfQ) Bot8 Bot8 Qs Qt QQf ps pt
        i_src i_tgt fmrc := by
    apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) (grel := ibot («Σ» := «Σ»)) (grel' := Bot8)
      (ps := ps) (pt := pt) (RR := QQf)
      (sti_src := i_src) (sti_tgt := i_tgt)
      (iP := iprop(Own fcont ∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) (ibot («Σ» := «Σ»)) QQ ps pt i_src i_tgt))
      (fmr := fmrc)
    · exact isim_frame (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) (grel := ibot («Σ» := «Σ»)) QQ ps pt
        i_src i_tgt (Own fcont)
    · rw [hfmrc, Own_op]
      iintro ⟨Hsim, Hcont⟩
      isplitl [Hcont]
      · iexact Hcont
      · iapply (Own_general_completeness HSIM)
        iexact Hsim
    · exact iunlift_ibot («Σ» := «Σ»)
  have HSIMmsim :
      msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) QQf ps pt i_src i_tgt fmrc :=
    gpaco8_init gfQ (cpn8 gfQ)
      (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8_wcompat gfQ
        (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist)))
      Qs Qt QQf ps pt i_src i_tgt fmrc HSIMbot
  have HCONTmsim :
      ∀ vret_src vret_tgt fmr0,
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> QQf vret_src vret_tgt)) →
        msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) RR false false
          (k_src vret_src) (k_tgt vret_tgt) fmr0 := by
    intro vret_src vret_tgt fmr0 «RET»
    have HCONTspec : (Own fcont : iProp «Σ») ⊢
        iprop(QQ vret_src vret_tgt -∗
          isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) (ibot («Σ» := «Σ»)) RR false false
            (k_src vret_src) (k_tgt vret_tgt)) := by
      exact HCONTent.trans
        ((forall_elim vret_src).trans (forall_elim vret_tgt))
    have Hupd : (Own fmr0 : iProp «Σ») ⊢
        iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) (ibot («Σ» := «Σ»)) RR false false
          (k_src vret_src) (k_tgt vret_tgt)) := by
      iintro Hown
      imod «RET» $$ Hown with ⟨Hcont, HQQ⟩
      ihave Hwand := HCONTspec $$ Hcont
      imodintro
      iapply Hwand
      iexact HQQ
    have Hbot :
        gpaco8 gfR (cpn8 gfR) Bot8 Bot8 Rs Rt RR false false
          (k_src vret_src) (k_tgt vret_tgt) fmr0 := by
      apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) (grel := ibot («Σ» := «Σ»)) (grel' := Bot8)
        (ps := false) (pt := false) (RR := RR)
        (sti_src := k_src vret_src) (sti_tgt := k_tgt vret_tgt)
        (iP := iprop(|==> isim (ctx := ctx) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist) (ibot («Σ» := «Σ»)) RR
          false false (k_src vret_src) (k_tgt vret_tgt)))
        (fmr := fmr0)
      · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) (grel := ibot («Σ» := «Σ»)) false false RR
          (k_src vret_src) (k_tgt vret_tgt)
      · exact Hupd
      · exact iunlift_ibot («Σ» := «Σ»)
    exact gpaco8_init gfR (cpn8 gfR)
      (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8_wcompat gfR
        (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist)))
      Rs Rt RR false false (k_src vret_src) (k_tgt vret_tgt) fmr0 Hbot
  have HSIMbind :
      msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) RR ps pt
        (ret_src <- i_src ;; k_src ret_src)
        (ret_tgt <- i_tgt ;; k_tgt ret_tgt) fmrc :=
    msim_bind (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) (QQ := QQf) (ps := ps) (pt := pt)
      (i_src := i_src) (i_tgt := i_tgt) (fmr := fmrc)
      (RR := RR) (k_src := k_src) (k_tgt := k_tgt) HSIMmsim HCONTmsim
  have HSIMseed :
      paco8 gfR (iunlift (ibot.{g,rs,rt} («Σ» := «Σ»))) Rs Rt RR ps pt
        (ret_src <- i_src ;; k_src ret_src)
        (ret_tgt <- i_tgt ;; k_tgt ret_tgt) fmrc :=
    paco8_mon gfR Rs Rt RR ps pt
      (ret_src <- i_src ;; k_src ret_src)
      (ret_tgt <- i_tgt ;; k_tgt ret_tgt) fmrc
      Bot8 (iunlift (ibot.{g,rs,rt} («Σ» := «Σ»))) HSIMbind
      (fun _ _ _ _ _ _ _ _ h ↦ False.elim h)
  exact Own_general_soundness (a := fmrc) WF
    (isim_final (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) (grel := ibot («Σ» := «Σ»)) (ps := ps) (pt := pt)
      (RR := RR)
      (sti_src := ret_src <- i_src ;; k_src ret_src)
      (sti_tgt := ret_tgt <- i_tgt ;; k_tgt ret_tgt) (fmr := fmrc)
      (gpaco8_final gfR (cpn8 gfR)
        (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist))
        Bot8 (iunlift (ibot.{g,rs,rt} («Σ» := «Σ»))) Rs Rt RR ps pt
        (ret_src <- i_src ;; k_src ret_src)
        (ret_tgt <- i_tgt ;; k_tgt ret_tgt) fmrc (Or.inr HSIMseed)))

/-! ## Simulation rules -/

@[rocq_alias isim_ret]
theorem isim_ret
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (v_src : Rs) (v_tgt : Rt) :
    RR v_src v_tgt ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (Ret (E := crisE.{g} «Σ») v_src)
      (Ret (E := crisE.{g} «Σ») v_tgt) := by
  intro fmr WF «RET»
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_ret True.intro ps pt fmr
    v_src v_tgt ((Own_general_completeness «RET»).trans BIUpdate.intro))

@[rocq_alias isim_tau_src]
theorem isim_tau_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt i_src i_tgt ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (Tau i_src) i_tgt := by
  intro fmr WF SIM
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_tau_src True.intro ps pt fmr
    i_src i_tgt SIM)

@[rocq_alias isim_tau_tgt]
theorem isim_tau_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src i_tgt ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (Tau i_tgt) := by
  intro fmr WF SIM
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_tau_tgt True.intro ps pt fmr
    i_src i_tgt SIM)

@[rocq_alias isim_io]
theorem isim_io
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (I O : Type (g+1))
    (k_src : O -> itree (crisE.{g} «Σ») Rs)
    (k_tgt : O -> itree (crisE.{g} «Σ») Rt)
    (fn : String) (varg : I) :
    iprop(∀ (vret : O),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src vret) (k_tgt vret)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (msim_io_src (I := I) (O := O) (fn := fn) (varg := varg) k_src)
      (msim_io_tgt (I := I) (O := O) (fn := fn) (varg := varg) k_tgt) := by
  intro fmr WF SIM
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_io True.intro ps pt fmr
    I O fn varg k_src k_tgt ?_)
  intro vret
  have Hent :
      iprop(∀ (vret : O),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true true (k_src vret) (k_tgt vret)) ⊢
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src vret) (k_tgt vret) :=
    forall_elim vret
  exact Hent fmr WF SIM

@[rocq_alias isim_take_src]
theorem isim_take_src
    (X : Type (g+1))
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : X -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(∀ (x : X),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src x) i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_take_src (X := X) k_src) i_tgt := by
  intro fmr WF SIM
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_take_src True.intro ps pt
    fmr X k_src i_tgt ?_)
  intro x
  have Hent :
      iprop(∀ (x : X),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true pt (k_src x) i_tgt) ⊢
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src x) i_tgt :=
    forall_elim x
  exact Hent fmr WF SIM

@[rocq_alias isim_take_src_fspec]
theorem isim_take_src_fspec
    (fsp : fspec.{g} «Σ»)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : FSpec.{g} «Σ» (fspec_to_rel fsp) -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(∀ (x : fsp.«meta»),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt
        (k_src (FSpec_mk (fsp.precond x) (fsp.postcond x)
          (fspec_to_rel_satisfy fsp x))) i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (msim_take_src (X := FSpec.{g} «Σ» (fspec_to_rel fsp)) k_src)
      i_tgt := by
  have Hprem :
      iprop(∀ (x : fsp.«meta»),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true pt
          (k_src (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x))) i_tgt) ⊢
      iprop(∀ (x : FSpec.{g} «Σ» (fspec_to_rel fsp)),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true pt (k_src x) i_tgt) := by
    apply forall_intro
    intro x
    cases x with
    | mk Pre Post related =>
        have hrelated := related
        rcases hrelated with ⟨m, hPre, hPost⟩
        subst Pre
        subst Post
        have hx :
            ({ Precond := fsp.precond m, Postcond := fsp.postcond m,
               related := related } : FSpec.{g} «Σ» (fspec_to_rel fsp)) =
              FSpec_mk (fsp.precond m) (fsp.postcond m)
                (fspec_to_rel_satisfy fsp m) := by
          congr
        rw [hx]
        exact forall_elim m
  exact Hprem.trans (isim_take_src (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist)
    (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
    grel ps pt RR k_src i_tgt)

@[rocq_alias isim_take_tgt]
theorem isim_take_tgt
    (X : Type (g+1))
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : X -> itree (crisE.{g} «Σ») Rt) :
    iprop(∃ (x : X),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src (k_tgt x)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (msim_take_tgt (X := X) k_tgt) := by
  intro fmr WF SIM
  have SIM' :
      (iprop(∃ (x : X),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_src (k_tgt x)) : iProp «Σ»).holds fmr :=
    SIM
  change (UPred.sExists (fun P : iProp «Σ» =>
      ∃ x : X,
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_src (k_tgt x) = P)).holds fmr at SIM'
  rcases SIM' WF with ⟨P, ⟨x, hP⟩, HP⟩
  subst P
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_take_tgt True.intro ps pt
    fmr X x i_src k_tgt HP)

@[rocq_alias isim_take_tgt_fspec]
theorem isim_take_tgt_fspec
    (fsp : fspec.{g} «Σ»)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : FSpec.{g} «Σ» (fspec_to_rel fsp) -> itree (crisE.{g} «Σ») Rt) :
    iprop(∃ (x : fsp.«meta»),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src
        (k_tgt (FSpec_mk (fsp.precond x) (fsp.postcond x)
          (fspec_to_rel_satisfy fsp x)))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src
      (msim_take_tgt (X := FSpec.{g} «Σ» (fspec_to_rel fsp)) k_tgt) := by
  iintro ⟨%x, H⟩
  iapply (isim_take_tgt (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
    grel ps pt RR i_src)
  iexists (FSpec_mk (fsp.precond x) (fsp.postcond x) (fspec_to_rel_satisfy fsp x))
  iexact H

@[rocq_alias isim_choose_src]
theorem isim_choose_src
    (X : Type (g+1))
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : X -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(∃ (x : X),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src x) i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_choose_src (X := X) k_src) i_tgt := by
  intro fmr WF SIM
  have SIM' :
      (iprop(∃ (x : X),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true pt (k_src x) i_tgt) : iProp «Σ»).holds fmr :=
    SIM
  change (UPred.sExists (fun P : iProp «Σ» =>
      ∃ x : X,
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true pt (k_src x) i_tgt = P)).holds fmr at SIM'
  rcases SIM' WF with ⟨P, ⟨x, hP⟩, HP⟩
  subst P
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_choose_src True.intro ps pt
    fmr X x k_src i_tgt HP)

@[rocq_alias isim_choose_src_fspec]
theorem isim_choose_src_fspec
    (fsp : fspec.{g} «Σ»)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : FSpec.{g} «Σ» (fspec_to_rel fsp) -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(∃ (x : fsp.«meta»),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt
        (k_src (FSpec_mk (fsp.precond x) (fsp.postcond x)
          (fspec_to_rel_satisfy fsp x))) i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (msim_choose_src (X := FSpec.{g} «Σ» (fspec_to_rel fsp)) k_src)
      i_tgt := by
  iintro ⟨%x, H⟩
  iapply (isim_choose_src (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
    grel ps pt RR)
  iexists (FSpec_mk (fsp.precond x) (fsp.postcond x) (fspec_to_rel_satisfy fsp x))
  iexact H

@[rocq_alias isim_choose_tgt]
theorem isim_choose_tgt
    (X : Type (g+1))
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : X -> itree (crisE.{g} «Σ») Rt) :
    iprop(∀ (x : X),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src (k_tgt x)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (msim_choose_tgt (X := X) k_tgt) := by
  intro fmr WF SIM
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_choose_tgt True.intro ps pt
    fmr X i_src k_tgt ?_)
  intro x
  have Hent :
      iprop(∀ (x : X),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_src (k_tgt x)) ⊢
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src (k_tgt x) :=
    forall_elim x
  exact Hent fmr WF SIM

@[rocq_alias isim_choose_tgt_fspec]
theorem isim_choose_tgt_fspec
    (fsp : fspec.{g} «Σ»)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : FSpec.{g} «Σ» (fspec_to_rel fsp) -> itree (crisE.{g} «Σ») Rt) :
    iprop(∀ (x : fsp.«meta»),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src
        (k_tgt (FSpec_mk (fsp.precond x) (fsp.postcond x)
          (fspec_to_rel_satisfy fsp x)))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src
      (msim_choose_tgt (X := FSpec.{g} «Σ» (fspec_to_rel fsp)) k_tgt) := by
  have Hprem :
      iprop(∀ (x : fsp.«meta»),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_src
          (k_tgt (FSpec_mk (fsp.precond x) (fsp.postcond x)
            (fspec_to_rel_satisfy fsp x)))) ⊢
      iprop(∀ (x : FSpec.{g} «Σ» (fspec_to_rel fsp)),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_src (k_tgt x)) := by
    apply forall_intro
    intro x
    cases x with
    | mk Pre Post related =>
        have hrelated := related
        rcases hrelated with ⟨m, hPre, hPost⟩
        subst Pre
        subst Post
        have hx :
            ({ Precond := fsp.precond m, Postcond := fsp.postcond m,
               related := related } : FSpec.{g} «Σ» (fspec_to_rel fsp)) =
              FSpec_mk (fsp.precond m) (fsp.postcond m)
                (fspec_to_rel_satisfy fsp m) := by
          congr
        rw [hx]
        exact forall_elim m
  exact Hprem.trans (isim_choose_tgt (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist)
    (X := FSpec.{g} «Σ» (fspec_to_rel fsp))
    grel ps pt RR i_src k_tgt)

@[rocq_alias isim_asm_src]
theorem isim_asm_src
    (P : Prop)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : Unit -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(∀ (_ : P),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src ()) i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (u <- assume (E := crisE.{g} «Σ») P ;; k_src u) i_tgt := by
  unfold assume
  simp only [itreeS.bind_bind, itreeS.bind_ret_l]
  have Hprem :
      iprop(∀ (_ : P),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true pt (k_src ()) i_tgt) ⊢
      iprop(∀ (_ : EventProp.{g} P),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true pt (k_src ()) i_tgt) := by
    apply forall_intro
    intro x
    exact forall_elim x.down.down
  exact Hprem.trans (isim_take_src (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (X := EventProp.{g} P)
    grel ps pt RR (fun _ => k_src ()) i_tgt)

@[rocq_alias isim_asm_tgt]
theorem isim_asm_tgt
    (P : Prop)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : Unit -> itree (crisE.{g} «Σ») Rt)
    (HP : P) :
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src (k_tgt ()) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src
      (u <- assume (E := crisE.{g} «Σ») P ;; k_tgt u) := by
  unfold assume
  simp only [itreeS.bind_bind, itreeS.bind_ret_l]
  have Hprem :
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src (k_tgt ()) ⊢
      iprop(∃ (_ : EventProp.{g} P),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_src (k_tgt ())) := by
    iintro H
    iexists ULift.up (PLift.up HP)
    iexact H
  exact Hprem.trans (isim_take_tgt (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (X := EventProp.{g} P)
    grel ps pt RR i_src (fun _ => k_tgt ()))

@[rocq_alias isim_guar_src]
theorem isim_guar_src
    (P : Prop)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : Unit -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(⌜P⌝ ∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src ()) i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (u <- guarantee (E := crisE.{g} «Σ») P ;; k_src u) i_tgt := by
  unfold guarantee
  simp only [itreeS.bind_bind, itreeS.bind_ret_l]
  have Hprem :
      iprop(⌜P⌝ ∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src ()) i_tgt) ⊢
      iprop(∃ (_ : EventProp.{g} P),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true pt (k_src ()) i_tgt) := by
    iintro ⟨%HP, H⟩
    iexists ULift.up (PLift.up HP)
    iexact H
  exact Hprem.trans (isim_choose_src (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (X := EventProp.{g} P)
    grel ps pt RR (fun _ => k_src ()) i_tgt)

@[rocq_alias isim_guar_tgt]
theorem isim_guar_tgt
    (P : Prop)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : Unit -> itree (crisE.{g} «Σ») Rt) :
    iprop(∀ (_ : P),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src (k_tgt ())) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src
      (u <- guarantee (E := crisE.{g} «Σ») P ;; k_tgt u) := by
  unfold guarantee
  simp only [itreeS.bind_bind, itreeS.bind_ret_l]
  have Hprem :
      iprop(∀ (_ : P),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_src (k_tgt ())) ⊢
      iprop(∀ (_ : EventProp.{g} P),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_src (k_tgt ())) := by
    apply forall_intro
    intro x
    exact forall_elim x.down.down
  exact Hprem.trans (isim_choose_tgt (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (X := EventProp.{g} P)
    grel ps pt RR i_src (fun _ => k_tgt ()))

@[rocq_alias isim_sput_src]
theorem isim_sput_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k : key) (v v' : Any.t.{g})
    (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop((k ↦src v) ∗
      ((k ↦src v') -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_sput_src k v' k_src) i_tgt := by
  apply entails_pointwise
  intro fmr WF Hx
  apply Own_general_completeness
  let FMR : iProp «Σ» :=
    iprop((k ↦src v') -∗ isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt)
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_sput_src True.intro ps pt fmr FMR
    k_src i_tgt k v v' (Hx.trans BIUpdate.intro) ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) true pt RR (k_src PUnit.unit) i_tgt
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel true pt RR (k_src PUnit.unit) i_tgt
  · iintro Hown
    imod NEW $$ Hown with ⟨Hnew, Hcont⟩
    imodintro
    iapply Hcont
    iexact Hnew
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_sput_tgt]
theorem isim_sput_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k : key) (v v' : Any.t.{g})
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt) :
    iprop((k ↦tgt v) ∗
      ((k ↦tgt v') -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (msim_sput_tgt k v' k_tgt) := by
  apply entails_pointwise
  intro fmr WF Hx
  apply Own_general_completeness
  let FMR : iProp «Σ» :=
    iprop((k ↦tgt v') -∗ isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit))
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_sput_tgt True.intro ps pt fmr FMR
    i_src k_tgt k v v' (Hx.trans BIUpdate.intro) ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) ps true RR i_src (k_tgt PUnit.unit)
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit)) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel ps true RR i_src (k_tgt PUnit.unit)
  · iintro Hown
    imod NEW $$ Hown with ⟨Hnew, Hcont⟩
    imodintro
    iapply Hcont
    iexact Hnew
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_sget_src]
theorem isim_sget_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k : key) (v : Any.t.{g})
    (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop((k ↦src v) ∗
      ((k ↦src v) -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src v) i_tgt)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_sget_src k k_src) i_tgt := by
  apply entails_pointwise
  intro fmr WF Hx
  apply Own_general_completeness
  let FMR : iProp «Σ» :=
    iprop((k ↦src v) -∗ isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR true pt (k_src v) i_tgt)
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_sget_src True.intro ps pt fmr FMR
    k_src i_tgt k v (Hx.trans BIUpdate.intro) ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) true pt RR (k_src v) i_tgt
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src v) i_tgt) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel true pt RR (k_src v) i_tgt
  · iintro Hown
    imod NEW $$ Hown with ⟨Hnew, Hcont⟩
    imodintro
    iapply Hcont
    iexact Hnew
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_sget_tgt]
theorem isim_sget_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k : key) (v : Any.t.{g})
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : Any.t.{g} -> itree (crisE.{g} «Σ») Rt) :
    iprop((k ↦tgt v) ∗
      ((k ↦tgt v) -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src (k_tgt v))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (msim_sget_tgt k k_tgt) := by
  apply entails_pointwise
  intro fmr WF Hx
  apply Own_general_completeness
  let FMR : iProp «Σ» :=
    iprop((k ↦tgt v) -∗ isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps true i_src (k_tgt v))
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_sget_tgt True.intro ps pt fmr FMR
    i_src k_tgt k v (Hx.trans BIUpdate.intro) ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) ps true RR i_src (k_tgt v)
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src (k_tgt v)) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel ps true RR i_src (k_tgt v)
  · iintro Hown
    imod NEW $$ Hown with ⟨Hnew, Hcont⟩
    imodintro
    iapply Hcont
    iexact Hnew
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_sput_src_uninit]
theorem isim_sput_src_uninit
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k : key) (v' : Any.t.{g})
    (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(uninit_src k ∗
      ((k ↦src v') -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_sput_src k v' k_src) i_tgt := by
  apply entails_pointwise
  intro fmr WF Hx
  apply Own_general_completeness
  let FMR : iProp «Σ» :=
    iprop((k ↦src v') -∗ isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt)
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_sput_src_uninit True.intro ps pt fmr FMR
    k_src i_tgt k v' (Hx.trans BIUpdate.intro) ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) true pt RR (k_src PUnit.unit) i_tgt
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel true pt RR (k_src PUnit.unit) i_tgt
  · iintro Hown
    imod NEW $$ Hown with ⟨Hnew, Hcont⟩
    imodintro
    iapply Hcont
    iexact Hnew
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_sput_tgt_uninit]
theorem isim_sput_tgt_uninit
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k : key) (v' : Any.t.{g})
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt) :
    iprop(uninit_tgt k ∗
      ((k ↦tgt v') -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (msim_sput_tgt k v' k_tgt) := by
  apply entails_pointwise
  intro fmr WF Hx
  apply Own_general_completeness
  let FMR : iProp «Σ» :=
    iprop((k ↦tgt v') -∗ isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit))
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_sput_tgt_uninit True.intro ps pt fmr FMR
    i_src k_tgt k v' (Hx.trans BIUpdate.intro) ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) ps true RR i_src (k_tgt PUnit.unit)
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit)) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel ps true RR i_src (k_tgt PUnit.unit)
  · iintro Hown
    imod NEW $$ Hown with ⟨Hnew, Hcont⟩
    imodintro
    iapply Hcont
    iexact Hnew
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_sget_src_uninit]
theorem isim_sget_src_uninit
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k : key)
    (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(uninit_src k ∗
      (uninit_src k -∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true pt
          (k_src (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))) i_tgt)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_sget_src k k_src) i_tgt := by
  apply entails_pointwise
  intro fmr WF Hx
  apply Own_general_completeness
  let unitAny : Any.t.{g} := Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())
  let FMR : iProp «Σ» :=
    iprop(uninit_src k -∗ isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR true pt (k_src unitAny) i_tgt)
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_sget_src_uninit True.intro ps pt fmr FMR
    k_src i_tgt k (Hx.trans BIUpdate.intro) ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) true pt RR (k_src unitAny) i_tgt
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src unitAny) i_tgt) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel true pt RR (k_src unitAny) i_tgt
  · iintro Hown
    imod NEW $$ Hown with ⟨Hnew, Hcont⟩
    imodintro
    iapply Hcont
    iexact Hnew
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_sget_tgt_uninit]
theorem isim_sget_tgt_uninit
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k : key)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : Any.t.{g} -> itree (crisE.{g} «Σ») Rt) :
    iprop(uninit_tgt k ∗
      (uninit_tgt k -∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_src
          (k_tgt (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (msim_sget_tgt k k_tgt) := by
  apply entails_pointwise
  intro fmr WF Hx
  apply Own_general_completeness
  let unitAny : Any.t.{g} := Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())
  let FMR : iProp «Σ» :=
    iprop(uninit_tgt k -∗ isim (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps true i_src (k_tgt unitAny))
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_sget_tgt_uninit True.intro ps pt fmr FMR
    i_src k_tgt k (Hx.trans BIUpdate.intro) ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) ps true RR i_src (k_tgt unitAny)
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src (k_tgt unitAny)) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel ps true RR i_src (k_tgt unitAny)
  · iintro Hown
    imod NEW $$ Hown with ⟨Hnew, Hcont⟩
    imodintro
    iapply Hcont
    iexact Hnew
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_assume_src]
theorem isim_assume_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (iP : iProp «Σ»)
    (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(iP -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_assume_src iP k_src) i_tgt := by
  intro fmr WF H
  have HWand : (Own fmr : iProp «Σ») ⊢
      iprop(iP -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt) :=
    Own_general_completeness H
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_assume_src True.intro ps pt
    fmr iP k_src i_tgt (Own fmr) BIUpdate.intro ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) true pt RR (k_src PUnit.unit) i_tgt
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel true pt RR (k_src PUnit.unit) i_tgt
  · iintro Hown
    imod NEW $$ Hown with ⟨HP, HF⟩
    ihave Hsim := HWand $$ HF
    imodintro
    iapply Hsim
    iexact HP
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_assume_res_src]
theorem isim_assume_res_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (a : GRAUR «Σ»)
    (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(Own a -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_assume_res_src a k_src) i_tgt := by
  intro fmr WF H
  have HWand : (Own fmr : iProp «Σ») ⊢
      iprop(Own a -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt) :=
    Own_general_completeness H
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_assume_res_src True.intro ps pt
    fmr a k_src i_tgt (Own fmr) BIUpdate.intro ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) true pt RR (k_src PUnit.unit) i_tgt
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel true pt RR (k_src PUnit.unit) i_tgt
  · iintro Hown
    imod NEW $$ Hown with ⟨HA, HF⟩
    ihave Hsim := HWand $$ HF
    imodintro
    iapply Hsim
    iexact HA
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_assume_tgt]
theorem isim_assume_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (iP : iProp «Σ»)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt) :
    iprop(iP ∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (msim_assume_tgt iP k_tgt) := by
  intro fmr WF H
  let SIM : iProp «Σ» := isim (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit)
  have HCUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (iP ∗ SIM)) :=
    (Own_general_completeness H).trans BIUpdate.intro
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_assume_tgt True.intro ps pt
    fmr iP i_src k_tgt SIM HCUR ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) ps true RR i_src (k_tgt PUnit.unit)
    iprop(|==> SIM) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel ps true RR i_src (k_tgt PUnit.unit)
  · exact NEW
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_assume_res_tgt]
theorem isim_assume_res_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (a : GRAUR «Σ»)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt) :
    iprop(Own a ∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (msim_assume_res_tgt a k_tgt) := by
  intro fmr WF H
  let SIM : iProp «Σ» := isim (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit)
  have HCUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (Own a ∗ SIM)) :=
    (Own_general_completeness H).trans BIUpdate.intro
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_assume_res_tgt True.intro ps pt
    fmr a i_src k_tgt SIM HCUR ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) ps true RR i_src (k_tgt PUnit.unit)
    iprop(|==> SIM) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel ps true RR i_src (k_tgt PUnit.unit)
  · exact NEW
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_guarantee_src]
theorem isim_guarantee_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (iP : iProp «Σ»)
    (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(iP ∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_guarantee_src iP k_src) i_tgt := by
  intro fmr WF H
  let SIM : iProp «Σ» := isim (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) grel RR true pt (k_src PUnit.unit) i_tgt
  have HCUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (iP ∗ SIM)) :=
    (Own_general_completeness H).trans BIUpdate.intro
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_guarantee_src True.intro ps pt
    fmr iP k_src i_tgt SIM HCUR ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) true pt RR (k_src PUnit.unit) i_tgt
    iprop(|==> SIM) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel true pt RR (k_src PUnit.unit) i_tgt
  · exact NEW
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_guarantee_tgt]
theorem isim_guarantee_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (iP : iProp «Σ»)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt) :
    iprop(iP -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src (msim_guarantee_tgt iP k_tgt) := by
  intro fmr WF H
  have HWand : (Own fmr : iProp «Σ») ⊢
      iprop(iP -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit)) :=
    Own_general_completeness H
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_guarantee_tgt True.intro ps pt
    fmr iP i_src k_tgt (Own fmr) BIUpdate.intro ?_)
  intro fmr0 WF0 NEW
  apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel (iunlift grel) ps true RR i_src (k_tgt PUnit.unit)
    iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src (k_tgt PUnit.unit)) fmr0
  · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel ps true RR i_src (k_tgt PUnit.unit)
  · iintro Hown
    imod NEW $$ Hown with ⟨HP, HF⟩
    ihave Hsim := HWand $$ HF
    imodintro
    iapply Hsim
    iexact HP
  · intro Rs Rt RR ps pt i_src i_tgt fmr h
    exact h

@[rocq_alias isim_triggerUB_src]
theorem isim_triggerUB_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (X : Type u)
    (k_src : X -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    ⊢@{iProp «Σ»} isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (x <- triggerUB (E := crisE.{g} «Σ») (A := X) ;; k_src x)
      i_tgt := by
  unfold triggerUB unwrapU impossibleU
  simp only [itreeS.bind_bind]
  refine BIBase.Entails.trans ?_ (isim_take_src (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (X := EventProp.{g} False) grel ps pt RR _ i_tgt)
  exact BI.forall_intro fun h => False.elim h.down.down

@[rocq_alias isim_triggerUB_src_trigger]
theorem isim_triggerUB_src_trigger
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    ⊢@{iProp «Σ»} isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (triggerUB (E := crisE.{g} «Σ») (A := Rs)) i_tgt := by
  rw [← itreeS.bind_ret_r (triggerUB (E := crisE.{g} «Σ») (A := Rs))]
  exact isim_triggerUB_src (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel RR ps pt Rs
    (fun x => Ret (E := crisE.{g} «Σ») x) i_tgt

@[rocq_alias isim_triggerNB_tgt]
theorem isim_triggerNB_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (X : Type u)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : X -> itree (crisE.{g} «Σ») Rt) :
    ⊢@{iProp «Σ»} isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src
      (x <- triggerNB (E := crisE.{g} «Σ») (A := X) ;; k_tgt x) := by
  unfold triggerNB unwrapN impossibleN
  simp only [itreeS.bind_bind]
  refine BIBase.Entails.trans ?_ (isim_choose_tgt (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (X := EventProp.{g} False) grel ps pt RR i_src _)
  exact BI.forall_intro fun h => False.elim h.down.down

@[rocq_alias isim_triggerNB_trigger]
theorem isim_triggerNB_trigger
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (i_src : itree (crisE.{g} «Σ») Rs) :
    ⊢@{iProp «Σ»} isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src
      (triggerNB (E := crisE.{g} «Σ») (A := Rt)) := by
  rw [← itreeS.bind_ret_r (triggerNB (E := crisE.{g} «Σ») (A := Rt))]
  exact isim_triggerNB_tgt (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel RR ps pt Rt i_src
    (fun x => Ret (E := crisE.{g} «Σ») x)

@[rocq_alias isim_unwrapU_src]
theorem isim_unwrapU_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (X : Type u) (x : Option X)
    (k_src : X -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(∀ x', ⌜x = some x'⌝ -∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps pt (k_src x') i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (x' <- unwrapU (E := crisE.{g} «Σ») x ;; k_src x') i_tgt := by
  cases x with
  | some x' =>
      simp [unwrapU, itreeS.bind_ret_l]
      iintro H
      iapply H
      ipure_intro
      rfl
  | none =>
      simp [unwrapU]
      exact BI.Affine.affine.trans (isim_triggerUB_src (ctx := ctx) (fl_src := fl_src)
        (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps pt X k_src i_tgt)

@[rocq_alias isim_unwrapN_src]
theorem isim_unwrapN_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (X : Type u) (x : Option X)
    (k_src : X -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    iprop(∃ x', ⌜x = some x'⌝ ∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps pt (k_src x') i_tgt) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (x' <- unwrapN (E := crisE.{g} «Σ») x ;; k_src x') i_tgt := by
  cases x with
  | some x' =>
      simp [unwrapN, itreeS.bind_ret_l]
      iintro ⟨%y, ⟨%hy, H⟩⟩
      cases hy
      iexact H
  | none =>
      iintro ⟨%y, ⟨%hy, _⟩⟩
      cases hy

@[rocq_alias isim_unwrapU_tgt]
theorem isim_unwrapU_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (X : Type u) (x : Option X)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : X -> itree (crisE.{g} «Σ») Rt) :
    iprop(∃ x', ⌜x = some x'⌝ ∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps pt i_src (k_tgt x')) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src
      (x' <- unwrapU (E := crisE.{g} «Σ») x ;; k_tgt x') := by
  cases x with
  | some x' =>
      simp [unwrapU, itreeS.bind_ret_l]
      iintro ⟨%y, ⟨%hy, H⟩⟩
      cases hy
      iexact H
  | none =>
      iintro ⟨%y, ⟨%hy, _⟩⟩
      cases hy

@[rocq_alias isim_unwrapN_tgt]
theorem isim_unwrapN_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (X : Type u) (x : Option X)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : X -> itree (crisE.{g} «Σ») Rt) :
    iprop(∀ x', ⌜x = some x'⌝ -∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps pt i_src (k_tgt x')) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src
      (x' <- unwrapN (E := crisE.{g} «Σ») x ;; k_tgt x') := by
  cases x with
  | some x' =>
      simp [unwrapN, itreeS.bind_ret_l]
      iintro H
      iapply H
      ipure_intro
      rfl
  | none =>
      simp [unwrapN]
      exact BI.Affine.affine.trans (isim_triggerNB_tgt (ctx := ctx) (fl_src := fl_src)
        (fl_tgt := fl_tgt) (Ist := Ist) grel RR ps pt X i_src k_tgt)

@[rocq_alias isim_call]
theorem isim_call
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
    (k_tgt : Any.t.{g} -> itree (crisE.{g} «Σ») Rt)
    (fn : String) (varg : Any.t.{g}) :
    iprop(Ist ∗
      (∀ vret, Ist -∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true true (k_src vret) (k_tgt vret))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (msim_call_src (fn := fn) (varg := varg) k_src)
      (msim_call_tgt (fn := fn) (varg := varg) k_tgt) := by
  intro fmrc WF H
  let CONT : iProp «Σ» :=
    iprop(∀ vret, Ist -∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src vret) (k_tgt vret))
  have Hsep : (UPred.sep Ist CONT).holds fmrc := H
  rw [UPred.sep_apply] at Hsep
  rcases Hsep WF with ⟨fist, fcont, hfmrc, HIst, HCONT⟩
  have HCONTent : (Own fcont : iProp «Σ») ⊢ CONT :=
    Own_general_completeness HCONT
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_call True.intro ps pt
    fmrc fn varg k_src k_tgt (Own fcont) ?_ ?_)
  · rw [hfmrc, Own_op]
    iintro ⟨Hfist, Hcont⟩
    imodintro
    isplitl [Hfist]
    · iapply (Own_general_completeness HIst)
      iexact Hfist
    · iexact Hcont
  · intro vret fmr0 WF0 INV
    apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel (iunlift grel) true true RR
      (k_src vret) (k_tgt vret)
      iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src vret) (k_tgt vret)) fmr0
    · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel true true RR (k_src vret) (k_tgt vret)
    · have HCONTspec : (Own fcont : iProp «Σ») ⊢
          iprop(Ist -∗
            isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) grel RR true true (k_src vret) (k_tgt vret)) := by
        exact HCONTent.trans (forall_elim vret)
      iintro Hown
      imod INV $$ Hown with ⟨HIst, Hcont⟩
      ihave Hsim := HCONTspec $$ Hcont
      imodintro
      iapply Hsim
      iexact HIst
    · intro Rs Rt RR ps pt i_src i_tgt fmr h
      exact h

@[rocq_alias isim_inline_src]
theorem isim_inline_src
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt)
    (f : fbody.{g} «Σ»)
    (fn : String) (varg : Any.t.{g})
    (FIND : PartialMap.get? fl_src (fname.funid fn) = some (some f)) :
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true pt
      (ret <- f varg ;; Tau (k_src ret)) i_tgt ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (msim_call_src (fn := fn) (varg := varg) k_src) i_tgt := by
  intro fmr WF SIM
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_inline_src True.intro ps pt
    fmr fn f varg k_src i_tgt FIND SIM)

@[rocq_alias isim_inline_tgt]
theorem isim_inline_tgt
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (k_tgt : Any.t.{g} -> itree (crisE.{g} «Σ») Rt)
    (f : fbody.{g} «Σ»)
    (fn : String) (varg : Any.t.{g})
    (FIND : PartialMap.get? fl_tgt (fname.funid fn) = some (some f)) :
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps true i_src
      (ret <- f varg ;; Tau (k_tgt ret)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src
      (msim_call_tgt (fn := fn) (varg := varg) k_tgt) := by
  intro fmr WF SIM
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_inline_tgt True.intro ps pt
    fmr fn f varg i_src k_tgt FIND SIM)

@[rocq_alias isim_spawn]
theorem isim_spawn
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : EventNat.{g} -> itree (crisE.{g} «Σ») Rs)
    (k_tgt : EventNat.{g} -> itree (crisE.{g} «Σ») Rt)
    (fn : String) (arg : Any.t.{g}) :
    iprop(∀ (tid : EventNat.{g}),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src tid) (k_tgt tid)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (msim_spawn_src (fn := fn) (varg := arg) k_src)
      (msim_spawn_tgt (fn := fn) (varg := arg) k_tgt) := by
  intro fmr WF SIM
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_spawn True.intro ps pt
    fmr fn arg k_src k_tgt ?_)
  intro tid
  have Hent :
      iprop(∀ (tid : EventNat.{g}),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true true (k_src tid) (k_tgt tid)) ⊢
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src tid) (k_tgt tid) :=
    forall_elim tid
  exact Hent fmr WF SIM

@[rocq_alias isim_yield]
theorem isim_yield
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
    (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt)
    (tid : Nat) :
    iprop(Ist ∗ (Ist -∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src PUnit.unit) (k_tgt PUnit.unit))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (msim_yield_src (tid := tid) k_src)
      (msim_yield_tgt (tid := tid) k_tgt) := by
  intro fmrc WF H
  let CONT : iProp «Σ» :=
    iprop(Ist -∗
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src PUnit.unit) (k_tgt PUnit.unit))
  have Hsep : (UPred.sep Ist CONT).holds fmrc := H
  rw [UPred.sep_apply] at Hsep
  rcases Hsep WF with ⟨fist, fcont, hfmrc, HIst, HCONT⟩
  have HCONTent : (Own fcont : iProp «Σ») ⊢ CONT :=
    Own_general_completeness HCONT
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_yield True.intro ps pt
    fmrc tid k_src k_tgt (Own fcont) ?_ ?_)
  · rw [hfmrc, Own_op]
    iintro ⟨Hfist, Hcont⟩
    imodintro
    isplitl [Hfist]
    · iapply (Own_general_completeness HIst)
      iexact Hfist
    · iexact Hcont
  · intro fmr0 WF0 INV
    apply isim_init (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel (iunlift grel) true true RR
      (k_src PUnit.unit) (k_tgt PUnit.unit)
      iprop(|==> isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src PUnit.unit) (k_tgt PUnit.unit)) fmr0
    · exact isim_upd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel true true RR (k_src PUnit.unit) (k_tgt PUnit.unit)
    · iintro Hown
      imod INV $$ Hown with ⟨HIst, Hcont⟩
      ihave Hsim := HCONTent $$ Hcont
      imodintro
      iapply Hsim
      iexact HIst
    · intro Rs Rt RR ps pt i_src i_tgt fmr h
      exact h

@[rocq_alias isim_gettid]
theorem isim_gettid
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : EventNat.{g} -> itree (crisE.{g} «Σ») Rs)
    (k_tgt : EventNat.{g} -> itree (crisE.{g} «Σ») Rt) :
    iprop(∀ (tid : EventNat.{g}),
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src tid) (k_tgt tid)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt (msim_gettid_src k_src) (msim_gettid_tgt k_tgt) := by
  intro fmr WF SIM
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  refine hsupd_incl _ _ (_msim'.msim_gettid True.intro ps pt
    fmr k_src k_tgt ?_)
  intro tid
  have Hent :
      iprop(∀ (tid : EventNat.{g}),
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR true true (k_src tid) (k_tgt tid)) ⊢
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true true (k_src tid) (k_tgt tid) :=
    forall_elim tid
  exact Hent fmr WF SIM

@[rocq_alias isim_call_none]
theorem isim_call_none
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt)
    (fn : String) (varg : Any.t.{g})
    (CLOSED : ctx = contextuality.closed)
    (FIND : (PartialMap.get? fl_src (fname.funid fn)).join = none) :
    ⊢@{iProp «Σ»} isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (msim_call_src (fn := fn) (varg := varg) k_src) i_tgt := by
  intro fmr WF _
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_call_none True.intro ps pt
    fmr fn varg k_src i_tgt CLOSED FIND)

@[rocq_alias isim_spawn_none]
theorem isim_spawn_none
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : EventNat.{g} -> itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt)
    (fn : String) (varg : Any.t.{g})
    (CLOSED : ctx = contextuality.closed)
    (FIND : (PartialMap.get? fl_src (fname.funid fn)).join = none) :
    ⊢@{iProp «Σ»} isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (msim_spawn_src (fn := fn) (varg := varg) k_src) i_tgt := by
  intro fmr WF _
  guclo (msimC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact hsupd_incl _ _ (_msim'.msim_spawn_none True.intro ps pt
    fmr fn varg k_src i_tgt CLOSED FIND)

@[rocq_alias isim_progress]
theorem isim_progress
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    grel Rs Rt RR false false i_src i_tgt ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR true true i_src i_tgt := by
  intro fmr WF SIM
  have Hbase : iunlift grel Rs Rt RR false false i_src i_tgt fmr :=
    iunlift.unlift_intro WF ((Own_general_completeness SIM).trans BIUpdate.intro)
  have Hprog :
      gpaco8
        (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
        (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist)))
        (iunlift grel) (iunlift grel) Rs Rt RR false false i_src i_tgt fmr := by
    gbase
    exact Hbase
  exact msim_progress_flag (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) RR Bot8 (iunlift grel) i_src i_tgt fmr Hprog

@[rocq_alias isim_flag_mon]
theorem isim_flag_mon
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt)
    (ps pt ps' pt' : Bool)
    (PSLE : ps' = true -> ps = true)
    (PTLE : pt' = true -> pt = true) :
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps' pt' i_src i_tgt ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src i_tgt := by
  intro fmr WF SIM
  guclo (msim_flagC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact msim_flagC.msim_flagC_intro ps' ps pt' pt i_src i_tgt
    fmr SIM PSLE PTLE

@[rocq_alias isim_reset]
theorem isim_reset
    (grel : isim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt) :
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR false false i_src i_tgt ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_src i_tgt := by
  intro fmr WF SIM
  exact msim_flag_down (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) RR Bot8 (iunlift grel) ps pt i_src i_tgt fmr SIM

@[rocq_alias isim_coind]
theorem isim_coind
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (A : Type u) (P : A → iProp «Σ»)
    (RsA : A → Type rs) (RtA : A → Type rt)
    (RRA : ∀ a, retr_type.{g,rs,rt} «Σ» (RsA a) (RtA a))
    (psA ptA : A → Bool)
    (srcA : ∀ a, itree (crisE.{g} «Σ») (RsA a))
    (tgtA : ∀ a, itree (crisE.{g} «Σ») (RtA a))
    (COIND : ∀ (g0 : isim_rel.{g,rs,rt} «Σ»),
      (∀ Rs Rt RR ps pt src tgt,
        grel Rs Rt RR ps pt src tgt ⊢ g0 Rs Rt RR ps pt src tgt) →
      (∀ a, P a ⊢ g0 (RsA a) (RtA a) (RRA a) (psA a) (ptA a)
        (srcA a) (tgtA a)) →
      ∀ a, P a ⊢ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) g0 (RRA a) (psA a) (ptA a) (srcA a) (tgtA a)) :
    ∀ a, P a ⊢ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel (RRA a) (psA a) (ptA a) (srcA a) (tgtA a) := by
  let pack :
      {Rs : Type rs} → {Rt : Type rt} →
        retr_type.{g,rs,rt} «Σ» Rs Rt → Bool → Bool →
        itree (crisE.{g} «Σ») Rs → itree (crisE.{g} «Σ») Rt →
        Sigma (fun p : Type rs × Type rt =>
          retr_type.{g,rs,rt} «Σ» p.1 p.2 × Bool × Bool ×
            itree (crisE.{g} «Σ») p.1 × itree (crisE.{g} «Σ») p.2) :=
    fun {Rs} {Rt} RR ps pt src tgt => ⟨(Rs, Rt), (RR, ps, pt, src, tgt)⟩
  let gf := _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  let clo := cpn8 gf
  let l : msim_rel.{g,rs,rt} «Σ» := fun Rs Rt RR ps pt src tgt res =>
    ∃ a, (iprop(|==> P a) : iProp «Σ»).holds res ∧
      pack RR ps pt src tgt = pack (RRA a) (psA a) (ptA a) (srcA a) (tgtA a)
  have Hcofix : l <8= gpaco8 gf clo Bot8 (iunlift grel) := by
    apply gpaco8_cofix gf clo
      (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      Bot8 (iunlift grel) l
    intro rr INC CIH Rs Rt RR ps pt src tgt res HL
    rcases HL with ⟨a, HPupd, Hpack⟩
    cases Hpack
    guclo (msim_updateC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist))
    refine msim_updateC.msim_updateC_intro (RRA a) (psA a) (ptA a) (srcA a)
      (tgtA a) res ?_
    intro WFres
    have HPupd' :
        (UPred.bupd (P a) : iProp «Σ»).holds res := HPupd
    rw [UPred.bupd_apply] at HPupd'
    rcases HPupd' with ⟨res', Hres'⟩
    have Hunit := Hres' Discrete.CMRA.unit (by simpa [Discrete.CMRA.unit_right_id] using WFres)
    have WFres' : ✓ res' := by
      simpa [Discrete.CMRA.unit_right_id] using Hunit.1
    refine ⟨res', ?_, ?_⟩
    · let g' : isim_rel.{g,rs,rt} «Σ» := fun Rs Rt RR ps pt src tgt =>
        iprop(grel Rs Rt RR ps pt src tgt ∨
          ∃ a : A, P a ∗
            ⌜pack RR ps pt src tgt =
              pack (RRA a) (psA a) (ptA a) (srcA a) (tgtA a)⌝)
      have Hsim : (P a : iProp «Σ») ⊢
          isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) g' (RRA a) (psA a) (ptA a) (srcA a) (tgtA a) := by
        apply COIND
        · intro Rs Rt RR ps pt src tgt
          dsimp [g']
          exact BI.or_intro_l
        · intro a0
          dsimp [g']
          iintro HP
          iright
          iexists a0
          isplitl [HP]
          · iexact HP
          · ipure_intro
            rfl
      have Hsim' :
          gpaco8 gf clo Bot8 (iunlift g') (RsA a) (RtA a) (RRA a) (psA a)
            (ptA a) (srcA a) (tgtA a) res' :=
        Own_general_soundness (a := res')
          (P := isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) g' (RRA a) (psA a) (ptA a) (srcA a) (tgtA a))
          WFres' ((Own_general_completeness Hunit.2).trans Hsim)
      refine gpaco8_mon Hsim'
        (fun Rs Rt RR ps pt src tgt res h => False.elim h) ?_
      intro Rs Rt RR ps pt src tgt res0 PR
      cases PR with
      | unlift_intro WF0 REL =>
          have Hown : (Own res0 : iProp «Σ»).holds res0 := by
            rw [Own_eq]
            unfold Own_def
            rw [UPred.ownM_apply]
            intro _
            exact inc_refl res0
          have Hrel :
              (UPred.bupd (g' Rs Rt RR ps pt src tgt) : iProp «Σ»).holds res0 :=
            REL res0 WF0 Hown
          rw [UPred.bupd_apply] at Hrel
          rcases Hrel with ⟨res1, Hres1⟩
          have Hunit1 := Hres1 Discrete.CMRA.unit (by simpa [Discrete.CMRA.unit_right_id] using WF0)
          have WFres1 : ✓ res1 := by
            simpa [Discrete.CMRA.unit_right_id] using Hunit1.1
          have Hg' : (g' Rs Rt RR ps pt src tgt).holds res1 := Hunit1.2
          dsimp [g'] at Hg'
          change ((UPred.or (grel Rs Rt RR ps pt src tgt)
            (iprop(∃ a : A, P a ∗
              ⌜pack RR ps pt src tgt =
                pack (RRA a) (psA a) (ptA a) (srcA a) (tgtA a)⌝))) :
            iProp «Σ»).holds res1 at Hg'
          rw [UPred.or_apply] at Hg'
          cases Hg' with
          | inl Hg =>
              have Hupd : res0 ~~>₀ res1 := by
                intro mz Hmz
                cases mz with
                | none =>
                    simpa [Discrete.CMRA.unit_right_id] using!
                      (Hres1 Discrete.CMRA.unit (by simpa [Discrete.CMRA.unit_right_id] using! Hmz)).1
                | some yf =>
                    exact (Hres1 yf Hmz).1
              have RELg :
                  (Own res0 : iProp «Σ») ⊢
                    iprop(|==> grel Rs Rt RR ps pt src tgt) :=
                (Own_Upd Hupd).trans
                  (BIUpdate.mono (Own_general_completeness Hg))
              exact INC Rs Rt RR ps pt src tgt res0
                (iunlift.unlift_intro WF0 RELg)
          | inr Hrec =>
              change (UPred.sExists (fun Q : iProp «Σ» =>
                ∃ a0 : A,
                  iprop(P a0 ∗
                    ⌜pack RR ps pt src tgt =
                      pack (RRA a0) (psA a0) (ptA a0) (srcA a0) (tgtA a0)⌝) =
                  Q)).holds res1 at Hrec
              rcases Hrec WFres1 with ⟨Q, ⟨a0, hQ⟩, HQ⟩
              subst Q
              have Hsep :
                  ((UPred.sep (P a0)
                    (UPred.pure
                      (pack RR ps pt src tgt =
                        pack (RRA a0) (psA a0) (ptA a0) (srcA a0) (tgtA a0)))) :
                    iProp «Σ»).holds res1 := HQ
              rw [UPred.sep_apply] at Hsep
              rcases Hsep WFres1 with ⟨resP, resPure, Hres1eq, HPpart, Hpure⟩
              have WFpure : ✓ resPure := by
                rw [Hres1eq] at WFres1
                exact Discrete.CMRA.valid_op_right WFres1
              have Hpure' :
                  ((UPred.pure
                    (pack RR ps pt src tgt =
                      pack (RRA a0) (psA a0) (ptA a0) (srcA a0) (tgtA a0))) :
                    iProp «Σ»).holds resPure := Hpure
              rw [UPred.pure_apply] at Hpure'
              have Hpack0 := Hpure' WFpure
              have HPres1 : (P a0).holds res1 :=
                (P a0).mono HPpart ⟨resPure, Hres1eq⟩
              have HPbupd : (UPred.bupd (P a0) : iProp «Σ»).holds res0 := by
                rw [UPred.bupd_apply]
                refine ⟨res1, ?_⟩
                intro yf Hyf
                exact ⟨(Hres1 yf Hyf).1, HPres1⟩
              exact CIH Rs Rt RR ps pt src tgt res0 ⟨a0, HPbupd, Hpack0⟩
    · apply Own_Upd
      intro mz Hmz
      cases mz with
      | none =>
          simpa [Discrete.CMRA.unit_right_id] using!
            (Hres' Discrete.CMRA.unit (by simpa [Discrete.CMRA.unit_right_id] using! Hmz)).1
      | some yf =>
          exact (Hres' yf Hmz).1
  intro a res WF HP
  have HPupd : (iprop(|==> P a) : iProp «Σ»).holds res :=
    (BIUpdate.intro (P := P a)) res WF HP
  exact Hcofix (RsA a) (RtA a) (RRA a) (psA a) (ptA a) (srcA a) (tgtA a)
    res ⟨a, HPupd, rfl⟩

end SIM

section FancyReal

universe g rs rt u

variable {«Σ» : GRA.{g+1}}
variable [stateGS «Σ»]
variable (ctx : contextuality)
variable (fl_src : GMap fname (Option (fbody.{g} «Σ»)))
variable (fl_tgt : GMap fname (Option (fbody.{g} «Σ»)))
variable (Ist : iProp «Σ»)

abbrev real_update_spec
    (pp : iProp «Σ» → iProp «Σ» → Prop) (pr : GRAUR «Σ») : iProp «Σ» :=
  iprop(∀ (pre post : iProp «Σ»), ⌜pp pre post⌝ → pre ==∗ Own pr ∗ post)

abbrev idx_real_update_spec {X : Type u}
    (pre post : X → iProp «Σ») (pr : GRAUR «Σ») : iProp «Σ» :=
  iprop(∀ (x : X), pre x ==∗ Own pr ∗ post x)

abbrev real_update_src_advanced_spec
    (pp : iProp «Σ» → iProp «Σ» → Prop) (I P : iProp «Σ») : iProp «Σ» :=
  iprop(∀ (pre post : iProp «Σ»), ⌜pp pre post⌝ →
    ∃ T : iProp «Σ»,
      (I -∗ pre -∗ □ T) ∗ (□ T -∗ pre ==∗ P ∗ post))

abbrev idx_real_update_src_advanced_spec {X : Type u}
    (pre post : X → iProp «Σ») (I P : iProp «Σ») : iProp «Σ» :=
  iprop(∀ (x : X),
    ∃ T : iProp «Σ»,
      (I -∗ pre x -∗ □ T) ∗ (□ T -∗ pre x ==∗ P ∗ post x))

abbrev real_update_src_simple_spec
    (pp : iProp «Σ» → iProp «Σ» → Prop) (P : iProp «Σ») : iProp «Σ» :=
  iprop(∀ (pre post : iProp «Σ»), ⌜pp pre post⌝ → pre ==∗ P ∗ post)

abbrev idx_real_update_src_simple_spec {X : Type u}
    (pre post : X → iProp «Σ») (P : iProp «Σ») : iProp «Σ» :=
  iprop(∀ (x : X), pre x ==∗ P ∗ post x)

@[rocq_alias isim_ru_src_advanced_general]
theorem isim_ru_src_advanced_general
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_s : Unit → itree (crisE.{g} «Σ») Rs)
    (i_t : itree (crisE.{g} «Σ») Rt) :
    iprop(∃ (I P : iProp «Σ»), I ∗ precise P ∗
      real_update_src_advanced_spec pp I P ∗
      (I -∗ P -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_s ()) i_t)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (u <- RealUpdate pp ;; k_s u) i_t := by
  unfold RealUpdate
  rw [CRIS.Seal.sealing_eq]
  simp only [itreeS.bind_bind, itreeS.bind_ret_l]
  let k_choose : EventResource.{g} «Σ» → itree (crisE.{g} «Σ») Rs :=
    fun pr =>
      msim_guarantee_src (real_update_spec pp pr)
        (fun _ : EventUnit.{g} =>
          msim_assume_res_src pr (fun _ : EventUnit.{g} => k_s ()))
  change _ ⊢ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel RR ps pt
    (msim_choose_src (X := EventResource.{g} «Σ») k_choose) i_t
  iintro ⟨%I, %P, HI, Hprec, Hsplit, Hsim⟩
  iunfold precise in Hprec
  icases Hprec with #⟨%pr, Hpre1, Hpre2⟩
  irevert Hsplit Hsim Hpre1 Hpre2
  apply entails_pointwise
  intro res _ Hres
  iintro Hown Hsplit Hsim #Hpre1 #Hpre2
  iapply (isim_choose_src (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) (X := EventResource.{g} «Σ») grel ps pt RR)
  iexists (pr • res)
  iapply (isim_guarantee_src (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel true pt RR (real_update_spec pp (pr • res)))
  isplitl [Hown Hsplit]
  · iintro %pre %post %VS Hpre
    ihave Hcase := Hsplit $$ %pre %post
    ihave ⟨%T, HT, HsplitT⟩ :
        iprop(∃ T : iProp «Σ»,
          (I -∗ pre -∗ □ T) ∗ (□ T -∗ pre ==∗ P ∗ post)) $$ [Hcase]
    · iapply Hcase
      ipure_intro
      exact VS
    ihave #HTbox := HT $$ [Hown] Hpre
    · iapply Hres
      iexact Hown
    ihave Hupd := HsplitT $$ HTbox Hpre
    imod Hupd with ⟨HP, Hpost⟩
    imod Hpre2 $$ HP with Hpr
    imodintro
    rw [Own_op]
    isplitl [Hpr Hown]
    · isplitl [Hpr]
      · iexact Hpr
      · iexact Hown
    · iexact Hpost
  · iapply (isim_assume_res_src (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel true pt RR (pr • res))
    iintro HownAll
    ieval (rewrite [Own_op]) in HownAll
    icases HownAll with ⟨Hpr, Hr⟩
    imod Hpre1 $$ Hpr with HP
    ihave HIres : I $$ [Hr]
    · iapply Hres
      iexact Hr
    iapply Hsim $$ HIres HP

@[rocq_alias isim_ru_src_advanced]
theorem isim_ru_src_advanced {X : Type u}
    (pre post : X → iProp «Σ»)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_s : Unit → itree (crisE.{g} «Σ») Rs)
    (i_t : itree (crisE.{g} «Σ») Rt) :
    iprop(∃ (I P : iProp «Σ»), I ∗ precise P ∗
      idx_real_update_src_advanced_spec pre post I P ∗
      (I -∗ P -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_s ()) i_t)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (u <- RealUpdate (idx_to_rel pre post) ;; k_s u) i_t := by
  iintro ⟨%I, %P, HI, Hprec, Hsplit, Hsim⟩
  iapply (isim_ru_src_advanced_general (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (pp := idx_to_rel pre post)
    grel ps pt RR k_s i_t)
  iexists I, P
  iframe
  iintro %P0 %Q0 %VS
  rcases VS with ⟨x, hP, hQ⟩
  subst P0
  subst Q0
  ihave Hx := Hsplit $$ %x
  iexact Hx

@[rocq_alias isim_ru_src_general]
theorem isim_ru_src_general
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_s : Unit → itree (crisE.{g} «Σ») Rs)
    (i_t : itree (crisE.{g} «Σ») Rt) :
    iprop(∃ P : iProp «Σ», precise P ∗
      real_update_src_simple_spec pp P ∗
      (P -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_s ()) i_t)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (u <- RealUpdate pp ;; k_s u) i_t := by
  iintro ⟨%P, Hprec, Hsplit, Hsim⟩
  iapply (isim_ru_src_advanced_general (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (pp := pp)
    grel ps pt RR k_s i_t)
  iexists iprop(True), P
  isplitl []
  · ipure_intro
    trivial
  isplitl [Hprec]
  · iexact Hprec
  isplitl [Hsplit]
  · iintro %pre %post %VS
    iexists iprop(True)
    isplitl []
    · iintro _ _
      ipure_intro
      trivial
    · iintro _ Hpre
      ihave Hcase := Hsplit $$ %pre %post
      iapply Hcase
      · ipure_intro
        exact VS
      · iexact Hpre
  · iintro _ HP
    iapply Hsim
    iexact HP

@[rocq_alias isim_ru_src]
theorem isim_ru_src {X : Type u}
    (pre post : X → iProp «Σ»)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_s : Unit → itree (crisE.{g} «Σ») Rs)
    (i_t : itree (crisE.{g} «Σ») Rt) :
    iprop(∃ P : iProp «Σ», precise P ∗
      idx_real_update_src_simple_spec pre post P ∗
      (P -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR true pt (k_s ()) i_t)) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt
      (u <- RealUpdate (idx_to_rel pre post) ;; k_s u) i_t := by
  iintro ⟨%P, Hprec, Hsplit, Hsim⟩
  iapply (isim_ru_src_general (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (pp := idx_to_rel pre post)
    grel ps pt RR k_s i_t)
  iexists P
  iframe
  iintro %P0 %Q0 %VS
  rcases VS with ⟨x, hP, hQ⟩
  subst P0
  subst Q0
  ihave Hx := Hsplit $$ %x
  iexact Hx

@[rocq_alias isim_ru_tgt_general]
theorem isim_ru_tgt_general
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_s : itree (crisE.{g} «Σ») Rs)
    (k_t : Unit → itree (crisE.{g} «Σ») Rt) :
    iprop(∀ (pr : GRAUR «Σ»),
      real_update_spec pp pr -∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_s
          (msim_assume_res_tgt pr (fun _ : EventUnit.{g} => k_t ()))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_s
      (u <- RealUpdate pp ;; k_t u) := by
  unfold RealUpdate
  rw [CRIS.Seal.sealing_eq]
  simp only [itreeS.bind_bind, itreeS.bind_ret_l]
  let k_choose : EventResource.{g} «Σ» → itree (crisE.{g} «Σ») Rt :=
    fun pr =>
      msim_guarantee_tgt (real_update_spec pp pr)
        (fun _ : EventUnit.{g} =>
          msim_assume_res_tgt pr (fun _ : EventUnit.{g} => k_t ()))
  change _ ⊢ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel RR ps pt i_s
    (msim_choose_tgt (X := EventResource.{g} «Σ») k_choose)
  refine (forall_intro (fun pr : EventResource.{g} «Σ» => ?_)).trans
    (isim_choose_tgt (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) (X := EventResource.{g} «Σ») grel ps pt RR i_s k_choose)
  refine Entails.trans ?_
    (isim_guarantee_tgt (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel ps true RR (real_update_spec pp pr) i_s
      (fun _ : EventUnit.{g} =>
        msim_assume_res_tgt pr (fun _ : EventUnit.{g} => k_t ())))
  iintro H UPD
  ihave SIM := H $$ %pr
  iapply SIM
  iexact UPD

@[rocq_alias isim_ru_tgt]
theorem isim_ru_tgt {X : Type u}
    (pre post : X → iProp «Σ»)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_s : itree (crisE.{g} «Σ») Rs)
    (k_t : Unit → itree (crisE.{g} «Σ») Rt) :
    iprop(∀ (pr : GRAUR «Σ»),
      idx_real_update_spec pre post pr -∗
        isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) grel RR ps true i_s
            (msim_assume_res_tgt pr (fun _ : EventUnit.{g} => k_t ()))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_s
      (u <- RealUpdate (idx_to_rel pre post) ;; k_t u) := by
  iintro H
  iapply (isim_ru_tgt_general (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) (pp := idx_to_rel pre post) grel ps pt RR i_s k_t)
  iintro %pr UPD
  ihave Hpr := H $$ %pr
  iapply Hpr
  iintro %x Hpre
  ihave UPDx := UPD $$ %(pre x) %(post x)
  iapply UPDx
  · ipure_intro
    exact ⟨x, rfl, rfl⟩
  · iexact Hpre

@[rocq_alias isim_ru_tgt_simple_general]
theorem isim_ru_tgt_simple_general
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_s : itree (crisE.{g} «Σ») Rs)
    (k_t : Unit → itree (crisE.{g} «Σ») Rt) :
    iprop(∃ pre post : iProp «Σ», ⌜pp pre post⌝ ∗ pre ∗
      (post -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_s (k_t ()))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_s
      (u <- RealUpdate pp ;; k_t u) := by
  iintro ⟨%pre, %post, %VS, Hpre, Hsim⟩
  iapply (isim_ru_tgt_general (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) (pp := pp) grel ps pt RR i_s k_t)
  iintro %pr U
  ihave Upre := U $$ %pre %post
  ihave Hupd : iprop(|==> (Own pr ∗ post)) $$ [Upre Hpre]
  · iapply Upre
    · ipure_intro
      exact VS
    · iexact Hpre
  imod Hupd with ⟨Hown, Hpost⟩
  iapply (isim_assume_res_tgt (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) grel ps true RR pr)
  iframe
  iapply Hsim
  iexact Hpost

@[rocq_alias isim_ru_tgt_simple]
theorem isim_ru_tgt_simple {X : Type u}
    (pre post : X → iProp «Σ»)
    (grel : isim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (i_s : itree (crisE.{g} «Σ») Rs)
    (k_t : Unit → itree (crisE.{g} «Σ») Rt) :
    iprop(∃ x : X, pre x ∗
      (post x -∗ isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) grel RR ps true i_s (k_t ()))) ⊢
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) grel RR ps pt i_s
      (u <- RealUpdate (idx_to_rel pre post) ;; k_t u) := by
  iintro ⟨%x, Hpre, Hsim⟩
  iapply (isim_ru_tgt_simple_general (ctx := ctx) (fl_src := fl_src)
    (fl_tgt := fl_tgt) (Ist := Ist) (pp := idx_to_rel pre post)
    grel ps pt RR i_s k_t)
  iexists pre x, post x
  isplit
  · ipure_intro
    exact ⟨x, rfl, rfl⟩
  iframe

end FancyReal

section FSEM

universe g

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]

@[rocq_alias isim_fsem]
noncomputable def isim_fsem
    (fl_src : GMap fname (Option (fbody.{g} «Σ»)))
    (fl_tgt : GMap fname (Option (fbody.{g} «Σ»)))
    (Ist : iProp «Σ») (ctx : contextuality)
    (fs ft : fbody.{g} «Σ») : iProp «Σ» :=
  iprop(□ ∀ arg,
    Ist -∗
    winv (Γ := Γ) (α := α) (β := β) (∅, ∅) -∗
    isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) (ibot («Σ» := «Σ»)) (ist_with_eq Ist)
      false false (fs arg) (ft arg))

end FSEM

@[rocq_alias sandbox_fnsemmap]
noncomputable def sandbox_fnsemmap.{g} {«Σ» : GRA.{g+1}}
    (fns : fnsemMap.{g} «Σ») : GMap fname (Option (fbody.{g} «Σ»)) :=
  Std.ExtTreeMap.map (fun _ => Option.map SB.sandbox_body) fns

@[rocq_alias fnsem_lookup_result_sandbox]
instance fnsem_lookup_result_sandbox.{g} {«Σ» : GRA.{g+1}}
    (m : Mod.t.{g} «Σ») (fn : fname)
    (result : Option (Option (mod_fnsem.{g} «Σ»)))
    [Hlookup : FnsemLookupResult (Mod.fnsems m) fn result] :
    FnsemLookupResult (sandbox_fnsemmap (Mod.fnsems m)) fn
      (Option.map (Option.map SB.sandbox_body) result) where
  fnsem_lookup_result_eq := by
    rw [sandbox_fnsemmap]
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
    change Option.map (Option.map SB.sandbox_body)
      (PartialMap.get? (Mod.fnsems m) fn) =
      Option.map (Option.map SB.sandbox_body) result
    rw [Hlookup.fnsem_lookup_result_eq]

@[simp, rocq_alias sandbox_fnsemmap_lookup]
theorem sandbox_fnsemmap_lookup.{g} {«Σ» : GRA.{g+1}}
    (fns : fnsemMap.{g} «Σ») (fn : fname) :
    PartialMap.get? (sandbox_fnsemmap («Σ» := «Σ») fns) fn =
      Option.map (Option.map SB.sandbox_body) (PartialMap.get? fns fn) := by
  simp [sandbox_fnsemmap, PartialMap.get?, Std.ExtTreeMap.getElem?_map]

namespace ISim

section ISim

universe g

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

section Internal
variable [STATE : stateGS «Σ»]

@[rocq_alias ISim.init_ist]
noncomputable def init_ist
    (Ms Mt : Mod.t.{g} «Σ»)
    (Ist : iProp «Σ») : iProp «Σ» :=
  iprop(⌜Mod.wf Mt⌝ →
    ⌜List.Subperm (Mod.scopes Ms) (Mod.scopes Mt)⌝ ∧
      (state_init_src
          (LawfulSet.ofList (Mod.scopes Ms) : GSet String)
          (Mod.initial_st Ms) STATE -∗
      state_init_tgt
          (LawfulSet.ofList (Mod.scopes Mt) : GSet String)
          (Mod.initial_st Mt) STATE -∗
      Ist))

@[rocq_alias ISim.sim_fun]
noncomputable def sim_fun
    (ctx : contextuality)
    (Ks Kt : Mod.t.{g} «Σ»)
    (Ist : iProp «Σ»)
    (fn : fname) : iProp «Σ» :=
  let fl_src := sandbox_fnsemmap (Mod.fnsems Ks)
  let fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt)
  iprop(⌜Mod.wf Ks⌝ →
    ⌜Mod.wf Kt⌝ →
    ∀ fs, ⌜PartialMap.get? fl_src fn = some (some fs)⌝ →
    ∃ ft, ⌜PartialMap.get? fl_tgt fn = some (some ft)⌝ ∧
      isim_fsem (Γ := Γ) (α := α) (β := β)
        fl_src fl_tgt Ist ctx fs ft)

@[rocq_alias ISim.sim_funs]
noncomputable def sim_funs
    (ctx : contextuality)
    (Ks Kt : Mod.t.{g} «Σ»)
    (Ist : iProp «Σ»)
    (Ms Mt : Mod.t.{g} «Σ») : iProp «Σ» :=
  iprop(⌜Mod.wf Mt⌝ →
    ⌜FinMap.map_Forall
        (fun _ (v : Option (mod_fnsem.{g} «Σ»)) => v.isSome = true)
        (Mod.fnsems Ms) ∧
      (∀ fn, fn ∈ FinMapDom.dom (Mod.fnsems Ms) →
        fn ∈ FinMapDom.dom (Mod.fnsems Mt))⌝ ∧
    ∀ fn, ⌜fn ∈ FinMapDom.dom (Mod.fnsems Ms)⌝ →
      sim_fun (Γ := Γ) (α := α) (β := β) ctx Ks Kt Ist fn)

end Internal

@[rocq_alias ISim.t]
noncomputable def t
    (ctx : contextuality)
    (Ms Mt : Mod.t.{g} «Σ») : iProp «Σ» :=
  iprop(∀ STATE : stateGS «Σ», ∃ Ist : iProp «Σ»,
    init_ist (STATE := STATE) Ms Mt Ist ∗
    sim_funs (Γ := Γ) (α := α) (β := β) (STATE := STATE) ctx Ms Mt Ist Ms Mt)

end ISim

end ISim

section ISIM_WELLFORMEDNESS

universe g

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias ISim_wf]
theorem ISim_wf
    (ctx : contextuality)
    (ms mt : Mod.t.{g} «Σ»)
    [pre : stateGpreS «Σ»] :
    ISim.t (Γ := Γ) (α := α) (β := β) ctx ms mt ⊢
      iprop(⌜Mod.wf mt → Mod.wf ms⌝) := by
  unfold ISim.t
  iintro H %WFT
  ihave ⟨%Ist, INIT, SIM⟩ := H $$ %(⟨Pos.P1, Pos.P1⟩ : stateGS «Σ»)
  iunfold ISim.init_ist in INIT
  ieval (simp [WFT]) in INIT
  ispecialize INIT $$ [#]
  · ipure_intro
    trivial
  icases INIT with ⟨%SCP, _⟩
  iunfold ISim.sim_funs in SIM
  ieval (simp [WFT]) in SIM
  ispecialize SIM $$ [#]
  · ipure_intro
    trivial
  icases SIM with ⟨%PURE, _⟩
  rcases PURE with ⟨SOME, _⟩
  ipure_intro
  exact
    { wf_fns := SOME
      wf_scopes := submseteq_NoDup (Mod.scopes mt) (Mod.scopes ms)
        SCP WFT.wf_scopes }

@[rocq_alias ISim_dom]
theorem ISim_dom
    (contextual : contextuality)
    (ms mt : Mod.t.{g} «Σ»)
    [pre : stateGpreS «Σ»] :
    ISim.t (Γ := Γ) (α := α) (β := β) contextual ms mt ⊢
      iprop(⌜Mod.wf mt →
        ∀ fn, fn ∈ FinMapDom.dom (Mod.fnsems ms) →
          fn ∈ FinMapDom.dom (Mod.fnsems mt)⌝) := by
  unfold ISim.t
  iintro H %WFT
  ihave ⟨%Ist, _, SIM⟩ := H $$ %(⟨Pos.P1, Pos.P1⟩ : stateGS «Σ»)
  iunfold ISim.sim_funs in SIM
  ieval (simp [WFT]) in SIM
  ispecialize SIM $$ [#]
  · ipure_intro
    trivial
  icases SIM with ⟨%PURE, _⟩
  rcases PURE with ⟨_, DOM⟩
  ipure_intro
  exact DOM

end ISIM_WELLFORMEDNESS

attribute [irreducible] isim

end CRIS
