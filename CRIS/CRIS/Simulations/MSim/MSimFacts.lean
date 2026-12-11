/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.StatePredicate
public import CRIS.Modules.Mod
public import CRIS.Modules.ModTr
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.MSim
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Module simulation facts

Lean port of `theories/simulations/msim/MSimFacts.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

section MSIM_IST_FRAME

universe g rs rt

variable {«Σ» : GRA.{g+1}}

private theorem msim_ist_frame_valid
    (C : iProp «Σ») (fmr fmr0 : GRAUR «Σ»)
    (FMR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmr0)))
    (WF : ✓ fmr) : ✓ fmr0 := by
  apply Own_wand_valid (a1 := fmr) (a2 := fmr0) (VALID := WF)
  iintro H
  imod FMR $$ H with ⟨_, Hown⟩
  iexact Hown

private theorem msim_ist_frame_update
    (C : iProp «Σ») (fmr fmr0 fmr1 : GRAUR «Σ»)
    (FMR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmr0)))
    (UPD : (Own fmr0 : iProp «Σ») ⊢ iprop(|==> Own fmr1)) :
    (Own fmr : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmr1)) := by
  iintro H
  imod FMR $$ H with ⟨HC, Hown⟩
  imod UPD $$ Hown with Hown'
  imodintro
  iframe

private theorem msim_ist_frame_ret
    (P Q R RR : iProp «Σ») (fmr fmr0 : GRAUR «Σ»)
    (FMR : (Own fmr : iProp «Σ») ⊢
      iprop(|==> (((□ (Q ∗-∗ P ∗ R)) ∗ R) ∗ Own fmr0)))
    («RET» : (Own fmr0 : iProp «Σ») ⊢ iprop(|==> RR)) :
    (Own fmr : iProp «Σ») ⊢ iprop(|==> (R ∗ RR)) := by
  iintro H
  imod FMR $$ H with ⟨⟨_, HR⟩, Hown⟩
  imod «RET» $$ Hown with HRR
  imodintro
  iframe

private theorem msim_ist_frame_inv
    (P Q R FR : iProp «Σ») (fmr fmr0 : GRAUR «Σ»)
    (FMR : (Own fmr : iProp «Σ») ⊢
      iprop(|==> (((□ (Q ∗-∗ P ∗ R)) ∗ R) ∗ Own fmr0)))
    (INV : (Own fmr0 : iProp «Σ») ⊢ iprop(|==> (P ∗ FR))) :
    (Own fmr : iProp «Σ») ⊢
      iprop(|==> (Q ∗ ((□ (Q ∗-∗ P ∗ R)) ∗ FR))) := by
  iintro H
  imod FMR $$ H with ⟨⟨ACCbox, HR⟩, Hown⟩
  ihave #ACC := ACCbox
  imod INV $$ Hown with ⟨HP, HFR⟩
  ihave HQ : iprop(Q) $$ [ACC HP HR]
  · iapply ACC
    iframe
  imodintro
  isplitl [HQ]
  · iexact HQ
  · isplitl []
    · exact .rfl
    · iexact HFR

private theorem msim_ist_frame_inv_back
    (P Q R FR : iProp «Σ») (fmr : GRAUR «Σ»)
    (INV : (Own fmr : iProp «Σ») ⊢
      iprop(|==> (Q ∗ ((□ (Q ∗-∗ P ∗ R)) ∗ FR)))) :
    (Own fmr : iProp «Σ») ⊢
      iprop(|==> (((□ (Q ∗-∗ P ∗ R)) ∗ R) ∗ (P ∗ FR))) := by
  iintro H
  imod INV $$ H with ⟨HQ, ⟨ACCbox, HFR⟩⟩
  ihave #ACC := ACCbox
  ihave HPR : iprop(P ∗ R) $$ [ACC HQ]
  · iapply ACC
    iexact HQ
  icases HPR with ⟨HP, HR⟩
  imodintro
  isplitl [ACC HR]
  · isplitl []
    · exact .rfl
    · iexact HR
  · iframe

private theorem msim_ist_frame_cur
    (C F : iProp «Σ») (fmr fmr0 : GRAUR «Σ»)
    (FMR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmr0)))
    (CUR : (Own fmr0 : iProp «Σ») ⊢ iprop(|==> F)) :
    (Own fmr : iProp «Σ») ⊢ iprop(|==> (C ∗ F)) := by
  iintro H
  imod FMR $$ H with ⟨HC, Hown⟩
  imod CUR $$ Hown with HF
  imodintro
  iframe

private theorem msim_ist_frame_cur_sep
    (C A F : iProp «Σ») (fmr fmr0 : GRAUR «Σ»)
    (FMR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmr0)))
    (CUR : (Own fmr0 : iProp «Σ») ⊢ iprop(|==> (A ∗ F))) :
    (Own fmr : iProp «Σ») ⊢ iprop(|==> (A ∗ (C ∗ F))) := by
  iintro H
  imod FMR $$ H with ⟨HC, Hown⟩
  imod CUR $$ Hown with ⟨HA, HF⟩
  imodintro
  isplitl [HA]
  · iexact HA
  · iframe

private theorem msim_ist_frame_new_sep
    (C A F : iProp «Σ») (fmr : GRAUR «Σ»)
    (NEW : (Own fmr : iProp «Σ») ⊢ iprop(|==> (A ∗ (C ∗ F)))) :
    (Own fmr : iProp «Σ») ⊢ iprop(|==> (C ∗ (A ∗ F))) := by
  iintro H
  imod NEW $$ H with ⟨HA, ⟨HC, HF⟩⟩
  imodintro
  isplitl [HC]
  · iexact HC
  · iframe

private theorem msim_ist_frame_make_fmr
    (C : iProp «Σ») (fmrc fmrC fmr0 : GRAUR «Σ»)
    (SPLIT : (Own fmrc : iProp «Σ») ⊢
      iprop(|==> (Own fmrC ∗ Own fmr0)))
    (HC : (Own fmrC : iProp «Σ») ⊢ C) :
    (Own fmrc : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmr0)) := by
  iintro H
  imod SPLIT $$ H with ⟨HCown, Hown⟩
  ihave HC' := HC $$ HCown
  imodintro
  iframe

variable [stateGS «Σ»]

@[rocq_alias msim_ist_frame]
theorem msim_ist_frame
    (contextual : contextuality)
    (fl_src : GMap fname (Option (fbody.{g} «Σ»)))
    (fl_tgt : GMap fname (Option (fbody.{g} «Σ»)))
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (P Q R : iProp «Σ») (ps pt : Bool)
    (i_s : itree (crisE.{g} «Σ») Rs)
    (i_t : itree (crisE.{g} «Σ») Rt)
    (fmr0 fmr : GRAUR «Σ»)
    (SIM : msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := P) RR ps pt i_s i_t fmr0)
    (FMR : (Own fmr : iProp «Σ») ⊢
      iprop(|==> (((□ (Q ∗-∗ P ∗ R)) ∗ R) ∗ Own fmr0))) :
    msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Q) (fun x y => iprop(R ∗ RR x y)) ps pt i_s i_t fmr := by
  classical
  let C : iProp «Σ» := iprop((□ (Q ∗-∗ P ∗ R)) ∗ R)
  let gf_old : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    fun r Rs Rt RR => _msim (ctx := contextual) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := P) r RR
  let gf_new : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    fun r Rs Rt RR => _msim (ctx := contextual) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Q) r RR
  let l : msim_rel.{g,rs,rt} «Σ» :=
    fun Rs Rt RRF ps pt i_src i_tgt fmr =>
      ∃ RR0 : retr_type.{g,rs,rt} «Σ» Rs Rt,
        RRF = (fun x y => iprop(R ∗ RR0 x y)) ∧
          ∃ fmr0,
            paco8 gf_old Bot8 Rs Rt RR0 ps pt i_src i_tgt fmr0 ∧
              ((Own fmr : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmr0)))
  refine paco8_acc gf_new l Bot8 ?_ Rs Rt
    (fun x y => iprop(R ∗ RR x y)) ps pt i_s i_t fmr ?_
  · intro rr _ CIH Rs Rt RRF ps pt i_src i_tgt fmrc HL
    rcases HL with ⟨RR0, rfl, fmr_old, SIM0, FMR0⟩
    let RRF : retr_type.{g,rs,rt} «Σ» Rs Rt :=
      fun x y => iprop(R ∗ RR0 x y)
    have STEP0 :
        gf_old (upaco8 gf_old Bot8) Rs Rt RR0 ps pt i_src i_tgt fmr_old :=
      paco8_unfold gf_old
        (_msim_mon (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := P))
        Bot8 Rs Rt RR0 ps pt i_src i_tgt fmr_old SIM0
    have UNFOLD {Rs' : Type rs} {Rt' : Type rt}
        {RR' : retr_type.{g,rs,rt} «Σ» Rs' Rt'} {ps' pt' : Bool}
        {src : itree (crisE.{g} «Σ») Rs'}
        {tgt : itree (crisE.{g} «Σ») Rt'} {fmr' : GRAUR «Σ»}
        (SIM' : paco8 gf_new rr Rs' Rt' RR' ps' pt' src tgt fmr') :
        gf_new (upaco8 gf_new rr) Rs' Rt' RR' ps' pt' src tgt fmr' :=
      paco8_unfold gf_new
        (_msim_mon (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Q))
        rr Rs' Rt' RR' ps' pt' src tgt fmr' SIM'
    let NEXT : msim_type.{g,rs,rt} «Σ» Rs Rt :=
      fun ps pt i_src i_tgt fmr0 =>
        ∀ fmrc,
          ((Own fmrc : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmr0))) →
            paco8 gf_new rr Rs Rt RRF ps pt i_src i_tgt fmrc
    refine _msim_tarski (ctx := contextual) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := P) (upaco8 gf_old Bot8) RR0 NEXT ?_
      ps pt i_src i_tgt fmr_old STEP0 fmrc FMR0
    intro ps0 pt0 i_src0 i_tgt0 fmr_old0 IN fmrc0 FMRcur
    apply paco8_fold
    apply _msim_intro_hsupd (ctx := contextual) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Q) (upaco8 gf_new rr) RRF
    intro NODFS NODFT WF
    have WFold : ✓ fmr_old0 :=
      msim_ist_frame_valid C fmrc0 fmr_old0 FMRcur WF
    rcases IN NODFS NODFT WFold with ⟨fmr_old1, STEP, UPD⟩
    have FMR1 :
        (Own fmrc0 : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmr_old1)) :=
      msim_ist_frame_update C fmrc0 fmr_old0 fmr_old1 FMRcur UPD
    refine ⟨fmrc0, ?_, BIUpdate.intro⟩
    cases STEP with
    | msim_ret MSIM_RET ps0 pt0 fmr1 v_src v_tgt «RET» =>
        exact _msim'.msim_ret MSIM_RET ps0 pt0 fmrc0 v_src v_tgt
          (msim_ist_frame_ret P Q R (RR0 v_src v_tgt)
            fmrc0 fmr_old1 (by simpa [C] using FMR1) «RET»)
    | msim_call MSIM_CALL ps0 pt0 fmr1 fn varg k_src k_tgt FR INV K =>
        apply _msim'.msim_call MSIM_CALL ps0 pt0 fmrc0 fn varg k_src k_tgt
          iprop((□ (Q ∗-∗ P ∗ R)) ∗ FR)
          (msim_ist_frame_inv P Q R FR fmrc0 fmr_old1
            (by simpa [C] using FMR1) INV)
        intro vret fmrc' VALID INV'
        have BACK := msim_ist_frame_inv_back P Q R FR fmrc' INV'
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HINV, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have INVold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> (P ∗ FR)) := by
          iintro H
          ihave H' := HINV $$ H
          imodintro
          iexact H'
        have FMRnew :
            (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmrOld)) :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT
            (by simpa [C] using HC)
        exact UNFOLD (K vret fmrOld WFold' INVold fmrc' FMRnew)
    | msim_io MSIM_IO ps0 pt0 fmr1 I O fn varg k_src k_tgt K =>
        apply _msim'.msim_io MSIM_IO ps0 pt0 fmrc0 I O fn varg k_src k_tgt
        intro vret
        exact UNFOLD (K vret fmrc0 FMR1)
    | msim_inline_src MSIM_INLINE_SRC ps0 pt0 fmr1 fn f varg k_src i_tgt FUN K =>
        exact _msim'.msim_inline_src MSIM_INLINE_SRC ps0 pt0 fmrc0 fn f
          varg k_src i_tgt0 FUN (UNFOLD (K fmrc0 FMR1))
    | msim_inline_tgt MSIM_INLINE_TGT ps0 pt0 fmr1 fn f varg i_src k_tgt FUN K =>
        exact _msim'.msim_inline_tgt MSIM_INLINE_TGT ps0 pt0 fmrc0 fn f
          varg i_src0 k_tgt FUN (UNFOLD (K fmrc0 FMR1))
    | msim_tau_src MSIM_TAU_SRC ps0 pt0 fmr1 i_src i_tgt K =>
        exact _msim'.msim_tau_src MSIM_TAU_SRC ps0 pt0 fmrc0 i_src i_tgt0
          (UNFOLD (K fmrc0 FMR1))
    | msim_tau_tgt MSIM_TAU_TGT ps0 pt0 fmr1 i_src i_tgt K =>
        exact _msim'.msim_tau_tgt MSIM_TAU_TGT ps0 pt0 fmrc0 i_src0 i_tgt
          (UNFOLD (K fmrc0 FMR1))
    | msim_choose_src MSIM_CHOOSE_SRC ps0 pt0 fmr1 X x k_src i_tgt K =>
        exact _msim'.msim_choose_src MSIM_CHOOSE_SRC ps0 pt0 fmrc0 X x
          k_src i_tgt0 (UNFOLD (K fmrc0 FMR1))
    | msim_choose_tgt MSIM_CHOOSE_TGT ps0 pt0 fmr1 X i_src k_tgt K =>
        apply _msim'.msim_choose_tgt MSIM_CHOOSE_TGT ps0 pt0 fmrc0 X i_src0 k_tgt
        intro x
        exact UNFOLD (K x fmrc0 FMR1)
    | msim_take_src MSIM_TAKE_SRC ps0 pt0 fmr1 X k_src i_tgt K =>
        apply _msim'.msim_take_src MSIM_TAKE_SRC ps0 pt0 fmrc0 X k_src i_tgt0
        intro x
        exact UNFOLD (K x fmrc0 FMR1)
    | msim_take_tgt MSIM_TAKE_TGT ps0 pt0 fmr1 X x i_src k_tgt K =>
        exact _msim'.msim_take_tgt MSIM_TAKE_TGT ps0 pt0 fmrc0 X x
          i_src0 k_tgt (UNFOLD (K fmrc0 FMR1))
    | msim_sput_src MSIM_SPUT_SRC ps0 pt0 fmr1 FMR k_src i_tgt k v v' CUR K =>
        apply _msim'.msim_sput_src MSIM_SPUT_SRC ps0 pt0 fmrc0
          iprop(C ∗ FMR) k_src i_tgt0 k v v'
          (msim_ist_frame_cur_sep C (k ↦src v) FMR
            fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C (k ↦src v') FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> ((k ↦src v') ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_sput_tgt MSIM_SPUT_TGT ps0 pt0 fmr1 FMR i_src k_tgt k v v' CUR K =>
        apply _msim'.msim_sput_tgt MSIM_SPUT_TGT ps0 pt0 fmrc0
          iprop(C ∗ FMR) i_src0 k_tgt k v v'
          (msim_ist_frame_cur_sep C (k ↦tgt v) FMR
            fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C (k ↦tgt v') FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v') ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_sget_src MSIM_SGET_SRC ps0 pt0 fmr1 FMR k_src i_tgt k v CUR K =>
        apply _msim'.msim_sget_src MSIM_SGET_SRC ps0 pt0 fmrc0
          iprop(C ∗ FMR) k_src i_tgt0 k v
          (msim_ist_frame_cur_sep C (k ↦src v) FMR
            fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C (k ↦src v) FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> ((k ↦src v) ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_sget_tgt MSIM_SGET_TGT ps0 pt0 fmr1 FMR i_src k_tgt k v CUR K =>
        apply _msim'.msim_sget_tgt MSIM_SGET_TGT ps0 pt0 fmrc0
          iprop(C ∗ FMR) i_src0 k_tgt k v
          (msim_ist_frame_cur_sep C (k ↦tgt v) FMR
            fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C (k ↦tgt v) FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v) ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps0 pt0 fmr1 FMR k_src i_tgt k v' CUR K =>
        apply _msim'.msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps0 pt0 fmrc0
          iprop(C ∗ FMR) k_src i_tgt0 k v'
          (msim_ist_frame_cur_sep C (uninit_src k) FMR
            fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C (k ↦src v') FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> ((k ↦src v') ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps0 pt0 fmr1 FMR i_src k_tgt k v' CUR K =>
        apply _msim'.msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps0 pt0 fmrc0
          iprop(C ∗ FMR) i_src0 k_tgt k v'
          (msim_ist_frame_cur_sep C (uninit_tgt k) FMR
            fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C (k ↦tgt v') FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v') ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps0 pt0 fmr1 FMR k_src i_tgt k CUR K =>
        apply _msim'.msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps0 pt0 fmrc0
          iprop(C ∗ FMR) k_src i_tgt0 k
          (msim_ist_frame_cur_sep C (uninit_src k) FMR
            fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C (uninit_src k) FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> (uninit_src k ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps0 pt0 fmr1 FMR i_src k_tgt k CUR K =>
        apply _msim'.msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps0 pt0 fmrc0
          iprop(C ∗ FMR) i_src0 k_tgt k
          (msim_ist_frame_cur_sep C (uninit_tgt k) FMR
            fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C (uninit_tgt k) FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> (uninit_tgt k ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_assume_src MSIM_ASSUME_SRC ps0 pt0 fmr1 iP k_src i_tgt FMR CUR K =>
        apply _msim'.msim_assume_src MSIM_ASSUME_SRC ps0 pt0 fmrc0 iP
          k_src i_tgt0 iprop(C ∗ FMR)
          (msim_ist_frame_cur C FMR fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C iP FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> (iP ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_assume_tgt MSIM_ASSUME_TGT ps0 pt0 fmr1 iP i_src k_tgt FMR CUR K =>
        apply _msim'.msim_assume_tgt MSIM_ASSUME_TGT ps0 pt0 fmrc0 iP
          i_src0 k_tgt iprop(C ∗ FMR)
          (msim_ist_frame_cur_sep C iP FMR fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        rcases Own_bupd_split NEW VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold : (Own fmrOld : iProp «Σ») ⊢ iprop(|==> FMR) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_assume_res_src MSIM_ASSUME_RES_SRC ps0 pt0 fmr1 r0 k_src i_tgt FMR CUR K =>
        apply _msim'.msim_assume_res_src MSIM_ASSUME_RES_SRC ps0 pt0 fmrc0
          r0 k_src i_tgt0 iprop(C ∗ FMR)
          (msim_ist_frame_cur C FMR fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C (Own r0) FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> (Own r0 ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps0 pt0 fmr1 r0 i_src k_tgt FMR CUR K =>
        apply _msim'.msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps0 pt0 fmrc0
          r0 i_src0 k_tgt iprop(C ∗ FMR)
          (msim_ist_frame_cur_sep C (Own r0) FMR
            fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        rcases Own_bupd_split NEW VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold : (Own fmrOld : iProp «Σ») ⊢ iprop(|==> FMR) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_guarantee_src MSIM_GUARANTEE_SRC ps0 pt0 fmr1 iP k_src i_tgt FMR CUR K =>
        apply _msim'.msim_guarantee_src MSIM_GUARANTEE_SRC ps0 pt0 fmrc0 iP
          k_src i_tgt0 iprop(C ∗ FMR)
          (msim_ist_frame_cur_sep C iP FMR fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        rcases Own_bupd_split NEW VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold : (Own fmrOld : iProp «Σ») ⊢ iprop(|==> FMR) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_guarantee_tgt MSIM_GUARANTEE_TGT ps0 pt0 fmr1 iP i_src k_tgt FMR CUR K =>
        apply _msim'.msim_guarantee_tgt MSIM_GUARANTEE_TGT ps0 pt0 fmrc0 iP
          i_src0 k_tgt iprop(C ∗ FMR)
          (msim_ist_frame_cur C FMR fmrc0 fmr_old1 FMR1 CUR)
        intro fmrc' VALID NEW
        have BACK := msim_ist_frame_new_sep C iP FMR fmrc' NEW
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HNEW, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have NEWold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> (iP ∗ FMR)) := by
          iintro H
          ihave H' := HNEW $$ H
          imodintro
          iexact H'
        have FMRnew :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT HC
        exact UNFOLD (K fmrOld WFold' NEWold fmrc' FMRnew)
    | msim_spawn MSIM_SPAWN ps0 pt0 fmr1 fn arg k_src k_tgt K =>
        apply _msim'.msim_spawn MSIM_SPAWN ps0 pt0 fmrc0 fn arg k_src k_tgt
        intro tid
        exact UNFOLD (K tid fmrc0 FMR1)
    | msim_yield MSIM_YIELD ps0 pt0 fmr1 tid k_src k_tgt FR INV K =>
        apply _msim'.msim_yield MSIM_YIELD ps0 pt0 fmrc0 tid k_src k_tgt
          iprop((□ (Q ∗-∗ P ∗ R)) ∗ FR)
          (msim_ist_frame_inv P Q R FR fmrc0 fmr_old1
            (by simpa [C] using FMR1) INV)
        intro fmrc' VALID INV'
        have BACK := msim_ist_frame_inv_back P Q R FR fmrc' INV'
        rcases Own_bupd_split BACK VALID with
          ⟨fmrC, fmrOld, SPLIT, HC, HINV, VALID'⟩
        have WFold' : ✓ fmrOld := Discrete.CMRA.valid_op_right VALID'
        have INVold :
            (Own fmrOld : iProp «Σ») ⊢ iprop(|==> (P ∗ FR)) := by
          iintro H
          ihave H' := HINV $$ H
          imodintro
          iexact H'
        have FMRnew :
            (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (C ∗ Own fmrOld)) :=
          msim_ist_frame_make_fmr C fmrc' fmrC fmrOld SPLIT
            (by simpa [C] using HC)
        exact UNFOLD (K fmrOld WFold' INVold fmrc' FMRnew)
    | msim_gettid MSIM_GETTID ps0 pt0 fmr1 k_src k_tgt K =>
        apply _msim'.msim_gettid MSIM_GETTID ps0 pt0 fmrc0 k_src k_tgt
        intro tid
        exact UNFOLD (K tid fmrc0 FMR1)
    | msim_call_none MSIM_CALL_NONE ps0 pt0 fmr1 fn varg k_src i_tgt CLOSED FUN =>
        exact _msim'.msim_call_none MSIM_CALL_NONE ps0 pt0 fmrc0 fn varg
          k_src i_tgt0 CLOSED FUN
    | msim_spawn_none MSIM_SPAWN_NONE ps0 pt0 fmr1 fn varg k_src i_tgt CLOSED FUN =>
        exact _msim'.msim_spawn_none MSIM_SPAWN_NONE ps0 pt0 fmrc0 fn varg
          k_src i_tgt0 CLOSED FUN
    | msim_progress MSIM_PROGRESS i_src i_tgt fmr1 SIM' =>
        apply _msim'.msim_progress MSIM_PROGRESS i_src0 i_tgt0 fmrc0
        cases SIM' with
        | inl SIM' =>
            exact Or.inr (CIH Rs Rt RRF false false i_src0 i_tgt0 fmrc0
              ⟨RR0, rfl, fmr_old1, SIM', FMR1⟩)
        | inr BOT => exact False.elim BOT
  · exact ⟨RR, rfl, fmr0, SIM, by simpa [C] using FMR⟩

end MSIM_IST_FRAME

end CRIS
