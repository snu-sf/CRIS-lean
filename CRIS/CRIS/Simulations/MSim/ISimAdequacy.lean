/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Common.StatePredicate
public import CRIS.Modules.Mod
public import CRIS.Modules.SMod
public import CRIS.Modules.Sp
public import CRIS.Simulations.LSim.LSim
public import CRIS.Simulations.LSim.LSimMod
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.MSim
public import CRIS.Simulations.MSim.MSimAdequacy
public import CRIS.Simulations.MSim.ISim
public import CRIS.Simulations.MSim.ISimFrame
public import CRIS.Simulations.MSim.TacticsCommon
public import CRIS.Simulations.MSim.ITactics
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Adequacy of Iris-level module simulation

Lean port of `theories/simulations/msim/ISimAdequacy.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped Iris.Algebra

local instance {PROP : Type _} [BI PROP] [BIPersistentlyForall PROP]
    (φ : Prop) (P : PROP) [Persistent P] : Persistent iprop(⌜φ⌝ → P) := by
  rw [BI.pure_imp_forall.to_eq]
  infer_instance

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe g u v

variable {«Σ» : GRA.{g+1}}

@[rocq_alias Own_exists_extract]
private theorem Own_exists_extract {X : Type u}
    (a : GRAUR «Σ») (P : X → iProp «Σ»)
    (VALID : ✓ a) (DERIV : (Own a : iProp «Σ») ⊢ iprop(∃ x, P x)) :
    ∃ x, (Own a : iProp «Σ») ⊢ P x := by
  have HOLDS := Own_general_soundness (a := a)
    (P := iprop(∃ x, P x)) VALID DERIV
  unfold BIBase.«exists» at HOLDS
  change (UPred.sExists (fun p => ∃ x, P x = p)).holds a at HOLDS
  rcases HOLDS VALID with ⟨p, ⟨x, rfl⟩, HOLDS⟩
  exact ⟨x, Own_general_completeness HOLDS⟩

@[rocq_alias Own_bupd_exists_split]
private theorem Own_bupd_exists_split {X : Type u} {Y : Type v}
    (a : GRAUR «Σ») (P : X → Y → iProp «Σ») (Q : iProp «Σ»)
    (VALID : ✓ a)
    (DERIV : (Own a : iProp «Σ») ⊢ iprop(|==> ((∃ x y, P x y) ∗ Q))) :
    ∃ x y a1 a2,
      ((Own a : iProp «Σ») ⊢ iprop(|==> (Own a1 ∗ Own a2))) ∧
      ((Own a1 : iProp «Σ») ⊢ P x y) ∧
      ((Own a2 : iProp «Σ») ⊢ Q) := by
  rcases Own_bupd_split DERIV VALID with
    ⟨a1, a2, UPD, HP, HQ, VALID12⟩
  have VALID1 : ✓ a1 := Discrete.CMRA.valid_op_left VALID12
  rcases Own_exists_extract a1 (fun x => iprop(∃ y, P x y)) VALID1 HP with ⟨x, HPx⟩
  rcases Own_exists_extract a1 (P x) VALID1 HPx with ⟨y, HPxy⟩
  exact ⟨x, y, a1, a2, UPD, HPxy, HQ⟩

section ISIM_ADEQUACY

variable {Γ : HRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [_crisG : crisG Γ «Σ» α β τ]

include τ _crisG in
@[rocq_alias ISim_adequacy]
theorem ISim_adequacy
    (contextual : contextuality) (ms mt : Mod.t.{g} «Σ») :
    ISim.t (Γ := Γ) (α := α) (β := β) contextual ms mt ⊢
      lsim_mod (Γ := Γ) (α := α) (β := β) ms mt := by
  apply entails_pointwise
  intro r VALID SIM
  rw [lsim_mod_unseal (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β)]
  apply Own_general_completeness
  intro _ WFT
  have WFS : Mod.wf ms := by
    apply Own_pure_soundness (a := r) VALID
    iintro H
    ihave HSIM := SIM $$ H
    ihave HWF := ISim_wf (Γ := Γ) (α := α) (β := β)
      (pre := _crisG.cris_state) contextual ms mt $$ HSIM
    icases HWF with %HWF
    ipure_intro
    exact HWF WFT
  refine ⟨WFS, ?_⟩
  intro rt rs WF SUB
  have NODUPS : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true)
      (Mod.initial_st ms) :=
    Mod.nodup_init ms WFS.wf_scopes
  have NODUPT : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true)
      (Mod.initial_st mt) :=
    Mod.nodup_init mt WFT.wf_scopes
  let fsimFor (STATE : stateGS «Σ») (Ist : iProp «Σ») : iProp «Σ» :=
    iprop(∀ fn, ⌜fn ∈ FinMapDom.dom (Mod.fnsems ms)⌝ →
      ISim.sim_fun (Γ := Γ) (α := α) (β := β)
        (STATE := STATE) contextual ms mt Ist fn)
  have SUB' : (Own rs : iProp «Σ») ⊢
      iprop(|==>
        ((∃ STATE : stateGS «Σ», ∃ Ist : iProp «Σ»,
          ((@SI_src «Σ» STATE (Mod.initial_st ms) ∗
            @SI_tgt «Σ» STATE (Mod.initial_st mt)) ∗
           (fsimFor STATE Ist ∗
            winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (∅, ∅) ∗
            Ist))) ∗ Own rt)) := by
    iintro Hrs
    ihave HSUB := SUB $$ Hrs
    icases HSUB with ⟨RT, R, WINV⟩
    ihave HSIM := SIM $$ R
    iunfold ISim.t in HSIM
    iunfold winv in WINV
    icases WINV with ⟨ADMIN, E, WSATS⟩
    ihave ALLOC := state_alloc
      (PRE := _crisG.cris_state)
      (LawfulSet.ofList (Mod.scopes ms))
      (LawfulSet.ofList (Mod.scopes mt))
      (Mod.initial_st ms) (Mod.initial_st mt)
      NODUPS NODUPT
    iunfold own_bupd in ALLOC
    imod ALLOC $$ ADMIN with ⟨ADMIN1, ALLOC1⟩
    icases ALLOC1 with ⟨%STATE, SIS, SIT, PTS, PTT⟩
    ihave ⟨%Ist, INIT, FUNS⟩ := HSIM $$ %STATE
    iunfold ISim.init_ist in INIT
    ieval (simp [WFT]) in INIT
    ispecialize INIT $$ [#]
    · ipure_intro
      trivial
    icases INIT with ⟨_, INIT⟩
    iunfold ISim.sim_funs in FUNS
    ieval (simp [WFT]) in FUNS
    ispecialize FUNS $$ [#]
    · ipure_intro
      trivial
    icases FUNS with ⟨_, FUNS⟩
    ispecialize INIT $$ PTS PTT
    imodintro
    isplitr [RT]
    · iexists STATE
      iexists Ist
      isplitl [SIS SIT]
      · iframe
      · iunfold winv
        dsimp only
        iframe
    · iexact RT
  rcases Own_bupd_exists_split rs
      (fun (STATE : stateGS «Σ») (Ist : iProp «Σ») =>
        iprop(((@SI_src «Σ» STATE (Mod.initial_st ms) ∗
          @SI_tgt «Σ» STATE (Mod.initial_st mt)) ∗
          (fsimFor STATE Ist ∗
            winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (∅, ∅) ∗
            Ist))))
      (Own rt) WF SUB' with
    ⟨STATE, Ist, rinit, rrt, SUBOWN, HINIT, HRT⟩
  let FSIM := fsimFor STATE Ist
  let _ : stateGS «Σ» := STATE
  have VALID_INIT : ✓ rinit := by
    have WAND : (Own rs : iProp «Σ») ⊢
        iprop(|==> Own (Discrete.CMRA.op rinit rrt)) := by
      iintro H
      imod SUBOWN $$ H with ⟨INIT, RT⟩
      imodintro
      rw [Own_op]
      iframe
    exact Discrete.CMRA.valid_op_left (Own_wand_valid WAND WF)
  have HINIT' : (Own rinit : iProp «Σ») ⊢
      iprop(|==>
        ((SI_src (Mod.initial_st ms) ∗ SI_tgt (Mod.initial_st mt)) ∗
          (FSIM ∗
            winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (∅, ∅) ∗
            Ist))) := by
    iintro H
    imodintro
    iapply HINIT
    iexact H
  rcases Own_bupd_split HINIT' VALID_INIT with
    ⟨state_res, fmr, INITOWN, HSTATE, HFMR, VALID_STATE⟩
  refine ⟨IstWorld iprop(FSIM ∗
    winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (∅, ∅) ∗
    Ist), ?_⟩
  refine
    { wf_nil := ?_
      wf_winit := ?_
      sim_fnsems := ?_ }
  · refine interp_inv.interp_inv_intro
      (Ist := iprop(FSIM ∗
        winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (∅, ∅) ∗
        Ist))
      (ctx := []) (mr_src := rs) (mr_tgt := rt)
      (st_src := Mod.initial_st ms) (st_tgt := Mod.initial_st mt)
      (mr := fmr) (state_res := state_res) WF ?_ ?_ ?_ NODUPS NODUPT
    · iintro H
      imod SUBOWN $$ H with ⟨INIT, RT⟩
      imod INITOWN $$ INIT with ⟨STATEOWN, FMROWN⟩
      imodintro
      simp [ctx_sem, Own_op]
      iframe
      isplitl []
      · iapply Own_unit
      iapply HRT
      iexact RT
    · iintro FMR
      imodintro
      iapply HFMR
      iexact FMR
    · iintro STATEOWN
      imodintro
      iapply HSTATE
      iexact STATEOWN
  · intro w st_src st_tgt INV
    change List (GRAUR «Σ») at w
    cases INV with
    | interp_inv_intro mr_src mr_tgt st_src st_tgt mr state_res
        WF' MRS MR STATE' NODUPS' NODUPT' =>
      refine interp_inv.interp_inv_intro
        (Ist := iprop(FSIM ∗
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (∅, ∅) ∗
          Ist))
        (ctx := w ++ [(Discrete.CMRA.unit : GRAUR «Σ»)])
        (mr_src := mr_src) (mr_tgt := mr_tgt)
        (st_src := st_src) (st_tgt := st_tgt)
        (mr := mr) (state_res := state_res)
        WF' ?_ MR STATE' NODUPS' NODUPT'
      have Hctx :
          ctx_sem (w ++ [(Discrete.CMRA.unit : GRAUR «Σ»)]) = ctx_sem w := by
        unfold ctx_sem
        rw [Iris.Algebra.BigOpL.bigOpL_snoc_eq]
        exact Discrete.CMRA.unit_right_id _
      simpa [Hctx] using MRS
  · intro fn fs Hfs
    rw [Mod.to_lmod_fnsems] at Hfs
    cases Hms : PartialMap.get? (Mod.fnsems ms) fn with
    | none => simp [Hms] at Hfs
    | some src =>
      cases src with
      | none =>
        have Hbad : (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
          WFS.wf_fns fn none Hms
        simp at Hbad
      | some src_body =>
        simp [Hms] at Hfs
        subst fs
        have TGT : ∃ ft,
            PartialMap.get? (sandbox_fnsemmap (Mod.fnsems mt)) fn =
              some (some ft) := by
          apply Own_pure_soundness (a := r) VALID
          iintro H
          ihave HSIM := SIM $$ H
          iunfold ISim.t in HSIM
          ihave ⟨%Ist', _, FUNS⟩ := HSIM $$ %STATE
          iunfold ISim.sim_funs in FUNS
          ieval (simp [WFT]) in FUNS
          ispecialize FUNS $$ [#]
          · ipure_intro
            trivial
          icases FUNS with ⟨_, FUNS⟩
          ispecialize FUNS $$ %fn
          ispecialize FUNS $$ [#]
          · ipure_intro
            exact Iris.Std.elem_of_dom_2 Hms
          iunfold ISim.sim_fun in FUNS
          ispecialize FUNS $$ [#]
          · ipure_intro
            exact WFS
          ispecialize FUNS $$ [#]
          · ipure_intro
            exact WFT
          ispecialize FUNS $$ %(SB.sandbox_body src_body)
          ispecialize FUNS $$ [#]
          · ipure_intro
            simp [sandbox_fnsemmap_lookup, Hms]
          icases FUNS with ⟨%ft, %Hft, _⟩
          ipure_intro
          exact ⟨ft, Hft⟩
        rcases TGT with ⟨ft, Hft⟩
        rw [sandbox_fnsemmap_lookup] at Hft
        cases Hmt : PartialMap.get? (Mod.fnsems mt) fn with
        | none => simp [Hmt] at Hft
        | some tgt =>
          cases tgt with
          | none =>
            have Hbad : (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
              WFT.wf_fns fn none Hmt
            simp at Hbad
          | some tgt_body =>
            simp [Hmt] at Hft
            subst ft
            have FLS :
                LMod.fnsems (Mod.to_lmod ms rs) =
                  Std.ExtTreeMap.map (fun _ f => ModTr.trans_fnsem f)
                    (omap_id (sandbox_fnsemmap (Mod.fnsems ms))) := by
              apply Std.ExtTreeMap.ext_getElem?_iff.mpr
              intro fn'
              unfold LMod.fnsems Mod.to_lmod sandbox_fnsemmap omap_id
              cases hfn : (Mod.fnsems ms)[fn']? with
              | none => simp [hfn, Std.ExtTreeMap.getElem?_map]
              | some src =>
                cases src with
                | none => simp [hfn, Std.ExtTreeMap.getElem?_map]
                | some body => simp [hfn, Std.ExtTreeMap.getElem?_map]
            have FLT :
                LMod.fnsems (Mod.to_lmod mt rt) =
                  Std.ExtTreeMap.map (fun _ f => ModTr.trans_fnsem f)
                    (omap_id (sandbox_fnsemmap (Mod.fnsems mt))) := by
              apply Std.ExtTreeMap.ext_getElem?_iff.mpr
              intro fn'
              unfold LMod.fnsems Mod.to_lmod sandbox_fnsemmap omap_id
              cases hfn : (Mod.fnsems mt)[fn']? with
              | none => simp [hfn, Std.ExtTreeMap.getElem?_map]
              | some tgt =>
                cases tgt with
                | none => simp [hfn, Std.ExtTreeMap.getElem?_map]
                | some body => simp [hfn, Std.ExtTreeMap.getElem?_map]
            have NODUPFS : FinMap.map_Forall
                (fun _ (v : Option (fbody.{g} «Σ»)) => v.isSome = true)
                (sandbox_fnsemmap (Mod.fnsems ms)) := by
              intro fn' v Hv
              unfold sandbox_fnsemmap at Hv
              simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at Hv
              cases hfn : (Mod.fnsems ms)[fn']? with
              | none => simp [hfn] at Hv
              | some src =>
                cases src with
                | none =>
                  have Hbad :
                      (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
                    WFS.wf_fns fn' none
                      (by simpa [PartialMap.get?] using hfn)
                  simp at Hbad
                | some body =>
                  simp [hfn] at Hv
                  cases Hv
                  rfl
            have NODUPFT : FinMap.map_Forall
                (fun _ (v : Option (fbody.{g} «Σ»)) => v.isSome = true)
                (sandbox_fnsemmap (Mod.fnsems mt)) := by
              intro fn' v Hv
              unfold sandbox_fnsemmap at Hv
              simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at Hv
              cases hfn : (Mod.fnsems mt)[fn']? with
              | none => simp [hfn] at Hv
              | some tgt =>
                cases tgt with
                | none =>
                  have Hbad :
                      (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
                    WFT.wf_fns fn' none
                      (by simpa [PartialMap.get?] using hfn)
                  simp at Hbad
                | some body =>
                  simp [hfn] at Hv
                  cases Hv
                  rfl
            refine ⟨ModTr.trans_fnsem (SB.sandbox_body tgt_body), ?_, ?_⟩
            · rw [Mod.to_lmod_fnsems, Hmt]
              rfl
            · intro my_tid w mrs_src mrs_tgt arg «TID» SIMMRS
              cases SIMMRS with
              | interp_inv_intro mr_src mr_tgt st_src st_tgt mr state_res
                  WF' MRS MR STATE' NODUPS' NODUPT' =>
                apply msim_adequacy
                  (contextual := contextual)
                  (fl_src := sandbox_fnsemmap (Mod.fnsems ms))
                  (fl_tgt := sandbox_fnsemmap (Mod.fnsems mt))
                  (Ist := iprop(FSIM ∗
                    winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (∅, ∅) ∗
                    Ist))
                  (my_tid := my_tid)
                  (fl_src0 := LMod.fnsems (Mod.to_lmod ms rs))
                  (fl_tgt0 := LMod.fnsems (Mod.to_lmod mt rt))
                  (FLS := FLS) (FLT := FLT)
                  (ps := false) (pt := false)
                  (st_src := st_src) (st_tgt := st_tgt)
                  (itr_src := SB.sandbox_body src_body arg)
                  (itr_tgt := SB.sandbox_body tgt_body arg)
                  (RR := iprop(FSIM ∗
                    winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (∅, ∅) ∗
                    Ist))
                  (ctx0 := w) (ctx := w)
                  (mr_src := mr_src) (mr_tgt := mr_tgt)
                  (fmr := mr) (state_res := state_res)
                  (NODUPFS := NODUPFS) (NODUPFT := NODUPFT)
                  (NODUPS := NODUPS') (NODUPT := NODUPT')
                  (CTXLE := le_mine_refl
                    (lw := IstWorld iprop(FSIM ∗
                      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (∅, ∅) ∗
                      Ist)) my_tid w)
                  («TID» := «TID»)
                  (SIM := by
                    let gf : msim_rel.{g,g+1,g+1} «Σ» →
                        msim_rel.{g,g+1,g+1} «Σ» :=
                      fun rel Rs Rt RR => _msim
                        (ctx := contextual)
                        (fl_src := sandbox_fnsemmap (Mod.fnsems ms))
                        (fl_tgt := sandbox_fnsemmap (Mod.fnsems mt))
                        (Ist := iprop(FSIM ∗
                          winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅) ∗
                          Ist)) rel RR
                    have ENTAIL :
                        iprop(|==> (FSIM ∗
                          winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅) ∗
                          Ist)) ⊢
                        isim (ctx := contextual)
                          (fl_src := sandbox_fnsemmap (Mod.fnsems ms))
                          (fl_tgt := sandbox_fnsemmap (Mod.fnsems mt))
                          (Ist := iprop(FSIM ∗
                            winv (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (∅, ∅) ∗
                            Ist))
                          (ibot («Σ» := «Σ»))
                          (fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗
                            FSIM ∗
                            winv (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (∅, ∅) ∗
                            Ist)) false false
                          (SB.sandbox_body src_body arg)
                          (SB.sandbox_body tgt_body arg) := by
                      iintro H
                      iapply isim_upd
                      imod H with ⟨FUNS, I, HIST⟩
                      imodintro
                      iunfold FSIM, fsimFor, ISim.sim_fun, isim_fsem in FUNS
                      icases FUNS with #FUNS
                      ihave FSIM := FUNS $$ %fn
                      ispecialize FSIM $$ [#]
                      · ipure_intro
                        exact Iris.Std.elem_of_dom_2 Hms
                      ispecialize FSIM $$ [#]
                      · ipure_intro
                        exact WFS
                      ispecialize FSIM $$ [#]
                      · ipure_intro
                        exact WFT
                      ispecialize FSIM $$ %(SB.sandbox_body src_body)
                      ispecialize FSIM $$ [#]
                      · ipure_intro
                        simp [sandbox_fnsemmap_lookup, Hms]
                      icases FSIM with ⟨%ft', %Hft', Hsim⟩
                      simp [sandbox_fnsemmap_lookup, Hmt] at Hft'
                      subst ft'
                      icases Hsim with #Hsim
                      ihave ISPLIT := winv_split_empty
                        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                        ((∅, ∅) : CoPset × CoPset) $$ I
                      icases ISPLIT with ⟨I, I'⟩
                      ispecialize Hsim $$ %arg HIST I
                      iapply (isim_mono
                        (ctx := contextual)
                        (fl_src := sandbox_fnsemmap (Mod.fnsems ms))
                        (fl_tgt := sandbox_fnsemmap (Mod.fnsems mt))
                        (Ist := iprop(FSIM ∗
                          winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅) ∗
                          Ist))
                        (grel := ibot («Σ» := «Σ»))
                        (ps := false) (pt := false)
                        (RR0 := fun r_src r_tgt => iprop(
                          (FSIM ∗ winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅)) ∗
                          ist_with_eq Ist r_src r_tgt))
                        (RR1 := fun r_src r_tgt => iprop(
                          ⌜r_src = r_tgt⌝ ∗ FSIM ∗
                          winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅) ∗
                          Ist))
                        (i_src := SB.sandbox_body src_body arg)
                        (i_tgt := SB.sandbox_body tgt_body arg))
                      · intro r_src r_tgt
                        iintro «RET»
                        iunfold ist_with_eq at «RET»
                        icases «RET» with ⟨⟨FUNS, I⟩, ⟨%EQ, HIST⟩⟩
                        isplitl []
                        · ipure_intro
                          exact EQ
                        · iframe
                      · ihave FRAME : iprop(FSIM ∗
                            winv (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (∅, ∅)) $$ [I']
                        · isplitl []
                          · iunfold FSIM, fsimFor, ISim.sim_fun, isim_fsem
                            iexact FUNS
                          · iexact I'
                        iapply (isim_ist_acc
                          (ctx := contextual)
                          (P := Ist)
                          (Q := iprop(FSIM ∗
                            winv (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (∅, ∅) ∗
                            Ist))
                          (R := iprop(FSIM ∗
                            winv (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (∅, ∅)))
                          (RR := ist_with_eq Ist)
                          (fl_src := sandbox_fnsemmap (Mod.fnsems ms))
                          (fl_tgt := sandbox_fnsemmap (Mod.fnsems mt))
                          (ps := false) (pt := false)
                          (i_s := SB.sandbox_body src_body arg)
                          (i_t := SB.sandbox_body tgt_body arg)) $$ [] Hsim FRAME
                        iintro !#
                        isplit
                        · iintro NEW
                          icases NEW with ⟨FUNS, I, HIST⟩
                          isplitl [HIST]
                          · iexact HIST
                          · iframe
                        · iintro OLD
                          icases OLD with ⟨HIST, FUNS, I⟩
                          iframe
                    have SIMbot : gpaco8 gf (cpn8 gf) Bot8 Bot8
                        Any.t.{g} Any.t.{g}
                        (fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗
                          FSIM ∗
                          winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅) ∗
                          Ist)) false false
                        (SB.sandbox_body src_body arg)
                        (SB.sandbox_body tgt_body arg) mr :=
                      isim_init
                        (ctx := contextual)
                        (fl_src := sandbox_fnsemmap (Mod.fnsems ms))
                        (fl_tgt := sandbox_fnsemmap (Mod.fnsems mt))
                        (Ist := iprop(FSIM ∗
                          winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅) ∗
                          Ist))
                        (grel := ibot («Σ» := «Σ»)) (grel' := Bot8)
                        (ps := false) (pt := false)
                        (RR := fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗
                          FSIM ∗
                          winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅) ∗
                          Ist))
                        (sti_src := SB.sandbox_body src_body arg)
                        (sti_tgt := SB.sandbox_body tgt_body arg)
                        (iP := iprop(|==> (FSIM ∗
                          winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅) ∗
                          Ist)))
                        (fmr := mr) ENTAIL MR
                        (iunlift_ibot («Σ» := «Σ»))
                    exact gpaco8_init gf (cpn8 gf)
                      (_msim_mon
                        (ctx := contextual)
                        (fl_src := sandbox_fnsemmap (Mod.fnsems ms))
                        (fl_tgt := sandbox_fnsemmap (Mod.fnsems mt))
                        (Ist := iprop(FSIM ∗
                          winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (∅, ∅) ∗
                          Ist)))
                      (cpn8_wcompat gf
                        (_msim_mon
                          (ctx := contextual)
                          (fl_src := sandbox_fnsemmap (Mod.fnsems ms))
                          (fl_tgt := sandbox_fnsemmap (Mod.fnsems mt))
                          (Ist := iprop(FSIM ∗
                            winv (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (∅, ∅) ∗
                            Ist))))
                      Any.t.{g} Any.t.{g}
                      (fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗
                        FSIM ∗
                        winv (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) (∅, ∅) ∗
                        Ist)) false false
                      (SB.sandbox_body src_body arg)
                      (SB.sandbox_body tgt_body arg) mr SIMbot)
                  (WF := WF') (FMR := MRS) (STATE := STATE')

end ISIM_ADEQUACY

end CRIS
