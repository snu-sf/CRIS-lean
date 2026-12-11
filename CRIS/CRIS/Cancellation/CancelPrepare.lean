/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.GSim.GSimAux
public import CRIS.Simulations.MSim.WSimFacts
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Cancellation preparation simulation

Lean port of `theories/cancellation/CancelPrepare.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedTactic false

noncomputable section

attribute [local instance_reducible] IstEq SMod.to_mod SMod.to_mod_cancel SModTr.trans

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]

set_option maxHeartbeats 8000000 in
@[rocq_alias prepare_sim]
theorem prepare_sim (spt sps : specmap.{g} «Σ») (md : SMod.t.{g} «Σ»)
    (SP1 :
      ∀ fn arg (msk : emask.{g} «Σ»)
          (p : Option (fspec_rel.{g} «Σ») × fbody.{g} «Σ»),
        PartialMap.get? (SMod.fnsems md) fn = some (some (msk, p)) →
        ∀ fc : String,
          PartialMap.get? spt.1 (fname.funid fc) ≠
            PartialMap.get? sps.1 (fname.funid fc) →
          msk Any.t.{g}
              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                Any.t.{g} (callE.Call fc arg)) = false ∧
            msk EventNat.{g}
              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                EventNat.{g} (callE.Spawn fc arg)) = false)
    (SPS : sps.2 = true)
    (SP2 :
      spt.2 = false →
        ∀ fn (msk : emask.{g} «Σ»)
            (p : Option (fspec_rel.{g} «Σ») × fbody.{g} «Σ»),
          PartialMap.get? (SMod.fnsems md) fn = some (some (msk, p)) →
          ∀ T (e : callE.{g} T),
            msk_sys T
                (subevent (E := callE.{g}) (F := crisE.{g} «Σ») T e) = true →
            msk T
                (subevent (E := callE.{g}) (F := crisE.{g} «Σ») T e) = false) :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sps md)
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) spt md)
      (IstEq (SMod.to_mod (Γ := Γ) (α := α) (β := β) spt md)) := by
  iunfold ISim.t
  isplitl []
  · iunfold ISim.init_ist
    iintro %Hwf
    isplitl []
    · ipure_intro
      exact List.Subperm.refl (SMod.scopes md)
    · iintro %STATE SRC TGT
      ihave EQ := (state_eq_init_same (STATE := STATE)
        (LawfulSet.ofList (SMod.scopes md)) (SMod.initial_st md)) $$ SRC TGT
      iexact EQ
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · intro k v hlookup
        unfold SMod.to_mod_cancel Mod.fnsems SMod.fnsems at hlookup
        simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hlookup
        cases hfn : (SMod.fnsems md)[k]? with
        | none =>
            simp [hfn] at hlookup
        | some opt =>
            have hbase : (Option.map
                (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) spt)
                opt).isSome = true := by
              exact Hwf.wf_fns k
                (Option.map
                  (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) spt)
                  opt) (by
                unfold SMod.to_mod Mod.fnsems SMod.fnsems
                simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, hfn])
            cases opt with
            | none =>
                simp at hbase
            | some sem =>
                simp [hfn] at hlookup
                subst v
                rfl
      · intro fn Hfn
        rw [Iris.Std.elem_of_dom] at Hfn ⊢
        simpa [SMod.to_mod_cancel, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          PartialMap.get?, Std.ExtTreeMap.getElem?_map] using Hfn
    · iintro %fn %Hfn
      iunfold ISim.sim_fun
      iintro %STATE %WFS %WFT %fs %Hfs
      rw [sandbox_fnsemmap_lookup] at Hfs
      unfold SMod.to_mod_cancel Mod.fnsems SMod.fnsems at Hfs
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at Hfs
      cases Hlookup : (SMod.fnsems md)[fn]? with
      | none =>
          simp [Hlookup] at Hfs
      | some opt =>
          cases opt with
          | none =>
              simp [Hlookup] at Hfs
          | some sem =>
              rcases sem with ⟨msk, fspo, fbd⟩
              simp [Hlookup, SMod.fnsem_to_mod_cancel] at Hfs
              subst fs
              have Hlookup_omap :
                  PartialMap.get? (omap_id (SMod.fnsems md)) fn =
                    some (msk, (fspo, fbd)) := by
                rw [lookup_omap_id]
                simp [PartialMap.get?, Hlookup]
              have HSCOPED :=
                SMod.well_scoped_fns md fn (msk, (fspo, fbd)) Hlookup_omap
              rcases HSCOPED with ⟨HPUT, HGET⟩
              iexists SB.sandbox_body
                (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
                  spt (fspo, fbd))
              isplitl []
              · ipure_intro
                rw [sandbox_fnsemmap_lookup]
                unfold SMod.to_mod Mod.fnsems SMod.fnsems
                simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hlookup,
                  SMod.fnsem_to_mod]
              · iunfold isim_fsem
                imodintro
                iintro %arg IST
                iapply wsim_isim
                unfold SB.sandbox_body
                dsimp only [Prod.fst, Prod.snd]
                unfold SModTr.trans_cancel SModTr.trans_fnsem SModTr.HoareFun
                dsimp only
                have HYP (ps pt : Bool)
                    (itr : itree (crisE.{g} «Σ») Any.t.{g}) :
                    (IstEq (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                      spt md) STATE) ⊢
                      wsim (Γ := Γ) (α := α) (β := β)
                        (sandbox_fnsemmap
                          (Mod.fnsems (SMod.to_mod_cancel (Γ := Γ)
                            (α := α) (β := β) sps md)))
                        (sandbox_fnsemmap
                          (Mod.fnsems (SMod.to_mod (Γ := Γ)
                            (α := α) (β := β) spt md)))
                        (IstEq (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                          spt md) STATE) ((∅, ∅) : CoPset × CoPset)
                        (ibot («Σ» := «Σ»)) Any.t.{g} Any.t.{g}
                        (ist_with_eq (IstEq (SMod.to_mod (Γ := Γ)
                          (α := α) (β := β) spt md) STATE)) ps pt
                        (SB.sandbox msk
                          (SModTr._trans (Γ := Γ) (α := α) (β := β)
                            sps (some msk) itr))
                        (SB.sandbox msk
                          (SModTr._trans (Γ := Γ) (α := α) (β := β)
                            spt none itr)) := by
                  iintro IST
                  cCoind CIH grel LEg with (ps pt itr)
                  istart
                  iintro IST
                  rcases case_itrH (R := Any.t.{g}) itr with
                    ⟨v, Hit⟩ | ⟨itr_tau, Hit⟩ | Hrest
                  · subst itr
                    rw [SRed._ret, SRed._ret]
                    cStep
                    iunfold ist_with_eq
                    isplitl []
                    · ipure_intro
                      rfl
                    · iexact IST
                  · subst itr
                    rw [SRed._tau, SRed._tau]
                    cStepsS
                    cStepsT
                    have CIH_tau := CIH false (false, itr_tau)
                    cByCoind CIH_tau
                  · rcases Hrest with ⟨P, itrH, Hit⟩ | Hrest
                    · rw [Hit, SRed._bind, SRed._bind, SRed._ag, SRed._ag]
                      cStepsS
                      cStepsT
                      let ev :=
                        subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
                          EventUnit.{g} (agE.Assume P)
                      by_cases Hmsk :
                          (msk EventUnit.{g} ev ||
                            SB.msk_default EventUnit.{g} ev) = true
                      · letI : CMaskPass msk ev := ⟨Hmsk⟩
                        have Hdirect : msk EventUnit.{g} ev = true := by
                          simpa only [ev, SB.msk_default,
                            subevent_ag_cris_eq, Bool.or_false] using Hmsk
                        simp only [ev, Hdirect]
                        cStepsS
                        iintro ASM
                        cForceT
                        iframe
                        cStepsT
                        have CIH_assume := CIH false (false, itrH)
                        cByCoind CIH_assume
                      · have Hfail :
                            (msk EventUnit.{g} ev ||
                              SB.msk_default EventUnit.{g} ev) = false := by
                          cases h : (msk EventUnit.{g} ev ||
                              SB.msk_default EventUnit.{g} ev) <;>
                            simp_all
                        letI : HNormBool
                            (msk EventUnit.{g} ev ||
                              SB.msk_default EventUnit.{g} ev) false :=
                          ⟨Hfail⟩
                        have Hdirect : msk EventUnit.{g} ev = false := by
                          simpa only [ev, SB.msk_default,
                            subevent_ag_cris_eq, Bool.or_false] using Hfail
                        cNormS
                        simp only [ev, Hdirect]
                        cNormS
                        iapply wsim_take_src
                        iintro %empty
                        exact False.elim empty.down.down
                    · rcases Hrest with ⟨r, ktrH, Hit⟩ | Hrest
                      · rw [Hit, SRed._bind, SRed._bind, SRed._ag, SRed._ag]
                        cStepsS
                        iintro ASM
                        cStepsT
                        cForceT
                        iframe
                        cStepsT
                        have CIH_assume_res := CIH false (false, ktrH PUnit.unit)
                        cByCoind CIH_assume_res
                      · rcases Hrest with ⟨P, itrH, Hit⟩ | Hrest
                        · rw [Hit, SRed._bind, SRed._bind, SRed._ag, SRed._ag]
                          cStepsS
                          cStepsT
                          iintro GRT
                          cForceS
                          iframe
                          cStepsS
                          have CIH_guarantee := CIH false (false, itrH)
                          cByCoind CIH_guarantee
                        · rcases Hrest with ⟨V, c, ktrH, Hit⟩ | Hrest
                          · cases c with
                            | Call fn0 args =>
                                rw [Hit, SRed._bind, SRed._bind,
                                  SRed._call, SRed._call]
                                unfold SModTr.HoareCall
                                cStepsS
                                cStepsT
                                cases Lsps : PartialMap.get? sps.1
                                    (fname.funid fn0) with
                                | none =>
                                    cases Lspt : PartialMap.get? spt.1
                                        (fname.funid fn0) with
                                    | none =>
                                        simp only [Lsps, Lspt]
                                        cStepsS
                                        cStepsT
                                        let ev :=
                                          subevent (E := callE.{g})
                                            (F := crisE.{g} «Σ») Any.t.{g}
                                            (callE.Call fn0 args)
                                        by_cases Hmsk :
                                            (msk Any.t.{g} ev ||
                                              SB.msk_default Any.t.{g} ev) = true
                                        · letI : CMaskPass msk ev := ⟨Hmsk⟩
                                          have Hdirect :
                                              msk Any.t.{g} ev = true := by
                                            simpa only [ev, SB.msk_default,
                                              subevent_call_cris_eq,
                                              Bool.or_false] using Hmsk
                                          cStepsS
                                          cStepsT
                                          cCall [IST] as (vret) IST
                                          cStepsS
                                          cStepsT
                                          have CIH_call :=
                                            CIH false (false, ktrH vret)
                                          cByCoind CIH_call
                                        · have Hfail :
                                              (msk Any.t.{g} ev ||
                                                SB.msk_default Any.t.{g} ev) =
                                                  false := by
                                            cases h : (msk Any.t.{g} ev ||
                                                SB.msk_default Any.t.{g} ev) <;>
                                              simp_all
                                          letI : HNormBool
                                              (msk Any.t.{g} ev ||
                                                SB.msk_default Any.t.{g} ev)
                                              false := ⟨Hfail⟩
                                          have Hdirect :
                                              msk Any.t.{g} ev = false := by
                                            simpa only [ev, SB.msk_default,
                                              subevent_call_cris_eq,
                                              Bool.or_false] using Hfail
                                          cNormS
                                          cNormS
                                          iapply wsim_take_src
                                          iintro %empty
                                          exact False.elim empty.down.down
                                    | some f =>
                                        have Hdiff :
                                            PartialMap.get? spt.1
                                                (fname.funid fn0) ≠
                                              PartialMap.get? sps.1
                                                (fname.funid fn0) := by
                                          simp [Lspt, Lsps]
                                        have Lmsk :=
                                          (SP1 fn args msk (fspo, fbd)
                                            (by simpa [PartialMap.get?] using
                                              Hlookup) fn0 Hdiff).1
                                        simp only [Lsps, Lspt]
                                        let ev :=
                                          subevent (E := callE.{g})
                                            (F := crisE.{g} «Σ») Any.t.{g}
                                            (callE.Call fn0 args)
                                        have Hfail :
                                            (msk Any.t.{g} ev ||
                                              SB.msk_default Any.t.{g} ev) =
                                                false := by
                                          simpa only [ev, SB.msk_default,
                                            subevent_call_cris_eq,
                                            Bool.or_false] using Lmsk
                                        letI : HNormBool
                                            (msk Any.t.{g} ev ||
                                              SB.msk_default Any.t.{g} ev)
                                            false := ⟨Hfail⟩
                                        cNormS
                                        cNormS
                                        iapply wsim_take_src
                                        iintro %empty
                                        exact False.elim empty.down.down
                                | some f =>
                                    cases Lspt : PartialMap.get? spt.1
                                        (fname.funid fn0) with
                                    | none =>
                                        have Hdiff :
                                            PartialMap.get? spt.1
                                                (fname.funid fn0) ≠
                                              PartialMap.get? sps.1
                                                (fname.funid fn0) := by
                                          simp [Lspt, Lsps]
                                        have Lmsk :=
                                          (SP1 fn args msk (fspo, fbd)
                                            (by simpa [PartialMap.get?] using
                                              Hlookup) fn0 Hdiff).1
                                        simp only [Lsps, Lspt]
                                        let ev :=
                                          subevent (E := callE.{g})
                                            (F := crisE.{g} «Σ») Any.t.{g}
                                            (callE.Call fn0 args)
                                        have Hfail :
                                            (msk Any.t.{g} ev ||
                                              SB.msk_default Any.t.{g} ev) =
                                                false := by
                                          simpa only [ev, SB.msk_default,
                                            subevent_call_cris_eq,
                                            Bool.or_false] using Lmsk
                                        letI : HNormBool
                                            (msk Any.t.{g} ev ||
                                              SB.msk_default Any.t.{g} ev)
                                            false := ⟨Hfail⟩
                                        cNormS
                                        have LmaskCheck :
                                            SModTr.omask_check (some msk) ev =
                                              false := by
                                          exact Lmsk
                                        rw [LmaskCheck]
                                        cForceS PUnit.unit
                                        cStepsS
                                        cForcesS
                                        isplitl []
                                        · iunfold fspec_trivial, fspec_mk
                                          ipure_intro
                                          rfl
                                        · cStepsS
                                          cNormS
                                          cNormS
                                          iintro %empty
                                          exact False.elim empty.down.down
                                    | some f0 =>
                                        by_cases Ef_f0 : f = f0
                                        · subst f0
                                          simp only [Lsps, Lspt]
                                          let ev :=
                                            subevent (E := callE.{g})
                                              (F := crisE.{g} «Σ») Any.t.{g}
                                              (callE.Call fn0 args)
                                          by_cases Lmsk :
                                              msk Any.t.{g} ev = true
                                          · have LmaskCheck :
                                                SModTr.omask_check (some msk) ev =
                                                  true := by
                                              exact Lmsk
                                            rw [LmaskCheck]
                                            cNormS
                                            cStepsT
                                            simp only [SModTr.omask_check,
                                              ite_true]
                                            cStepsT
                                            iintro %q
                                            cForceS q
                                            cStepsS
                                            cStepsT
                                            iintro %q0
                                            cForceS q0
                                            cStepsS
                                            cStepsT
                                            iintro GRT
                                            cForceS
                                            iframe
                                            cStepsS
                                            let callEv :=
                                              subevent (E := callE.{g})
                                                (F := crisE.{g} «Σ») Any.t.{g}
                                                (callE.Call fn0 q0)
                                            by_cases Hcall :
                                                (msk Any.t.{g} callEv ||
                                                  SB.msk_default Any.t.{g}
                                                    callEv) = true
                                            · have Hcall_direct :
                                                  msk Any.t.{g} callEv = true := by
                                                simpa only [callEv,
                                                  SB.msk_default,
                                                  subevent_call_cris_eq,
                                                  Bool.or_false] using Hcall
                                              simp only [callEv, Hcall_direct]
                                              cStepsS
                                              cStepsT
                                              cStepsT
                                              simp only [callEv] at Hcall_direct
                                              rw [Hcall_direct]
                                              cCall [IST] as (vret) IST
                                              let takeEv :=
                                                subevent (E := coreE.{g})
                                                  (F := crisE.{g} «Σ») Any.t.{g}
                                                  (coreE.Take Any.t.{g})
                                              by_cases Htake :
                                                  (msk Any.t.{g} takeEv ||
                                                    SB.msk_default Any.t.{g}
                                                      takeEv) = true
                                              · simp only [takeEv, Htake,
                                                  ite_true]
                                                letI : CMaskPass msk takeEv :=
                                                  ⟨Htake⟩
                                                cStepsS
                                                iintro %q1
                                                cForceT q1
                                                cStepsT
                                                let assumeEv :=
                                                  subevent (E := agE.{g} «Σ»)
                                                    (F := crisE.{g} «Σ»)
                                                    EventUnit.{g}
                                                    (agE.Assume
                                                      (q.Postcond q1 vret))
                                                by_cases Hassume :
                                                    (msk EventUnit.{g} assumeEv ||
                                                      SB.msk_default EventUnit.{g}
                                                        assumeEv) = true
                                                · have Hassume_direct :
                                                      msk EventUnit.{g}
                                                        assumeEv = true := by
                                                    simpa only [assumeEv,
                                                      SB.msk_default,
                                                      subevent_ag_cris_eq,
                                                      Bool.or_false] using Hassume
                                                  cNormS
                                                  simp only [assumeEv,
                                                    Hassume_direct]
                                                  cStepsS
                                                  iintro ASM
                                                  cForceT
                                                  iframe
                                                  cStepsT
                                                  cStepsS
                                                  have CIH_call :=
                                                    CIH false
                                                      (false, ktrH q1)
                                                  cByCoind CIH_call
                                                · have Hassume_false :
                                                      (msk EventUnit.{g}
                                                          assumeEv ||
                                                        SB.msk_default
                                                          EventUnit.{g}
                                                          assumeEv) = false := by
                                                    cases h :
                                                        (msk EventUnit.{g}
                                                            assumeEv ||
                                                          SB.msk_default
                                                            EventUnit.{g}
                                                            assumeEv) <;>
                                                      simp_all
                                                  letI : HNormBool
                                                      (msk EventUnit.{g}
                                                          assumeEv ||
                                                        SB.msk_default
                                                          EventUnit.{g}
                                                          assumeEv) false :=
                                                    ⟨Hassume_false⟩
                                                  have Hassume_direct :
                                                      msk EventUnit.{g}
                                                        assumeEv = false := by
                                                    simpa only [assumeEv,
                                                      SB.msk_default,
                                                      subevent_ag_cris_eq,
                                                      Bool.or_false] using
                                                        Hassume_false
                                                  cNormS
                                                  simp only [assumeEv,
                                                    Hassume_direct]
                                                  cNormS
                                                  iapply wsim_take_src
                                                  iintro %empty
                                                  exact False.elim empty.down.down
                                              · have Htake_false :
                                                    (msk Any.t.{g} takeEv ||
                                                      SB.msk_default Any.t.{g}
                                                        takeEv) = false := by
                                                  cases h :
                                                      (msk Any.t.{g} takeEv ||
                                                        SB.msk_default Any.t.{g}
                                                          takeEv) <;> simp_all
                                                letI : HNormBool
                                                    (msk Any.t.{g} takeEv ||
                                                      SB.msk_default Any.t.{g}
                                                        takeEv) false :=
                                                  ⟨Htake_false⟩
                                                simp only [takeEv, Htake_false,
                                                  Bool.false_eq_true, ite_false]
                                                cNormS
                                                iapply wsim_take_src
                                                iintro %empty
                                                exact False.elim empty.down.down
                                            · have Hcall_false :
                                                  (msk Any.t.{g} callEv ||
                                                    SB.msk_default Any.t.{g}
                                                      callEv) = false := by
                                                cases h :
                                                    (msk Any.t.{g} callEv ||
                                                      SB.msk_default Any.t.{g}
                                                        callEv) <;> simp_all
                                              letI : HNormBool
                                                  (msk Any.t.{g} callEv ||
                                                    SB.msk_default Any.t.{g}
                                                      callEv) false :=
                                                ⟨Hcall_false⟩
                                              have Hcall_direct :
                                                  msk Any.t.{g} callEv = false := by
                                                simpa only [callEv,
                                                  SB.msk_default,
                                                  subevent_call_cris_eq,
                                                  Bool.or_false] using
                                                    Hcall_false
                                              simp only [callEv, Hcall_direct]
                                              cNormS
                                              iapply wsim_take_src
                                              iintro %empty
                                              exact False.elim empty.down.down
                                          · have Lmsk_false :
                                                msk Any.t.{g} ev = false := by
                                              cases h : msk Any.t.{g} ev <;>
                                                simp_all
                                            have Hfail :
                                                (msk Any.t.{g} ev ||
                                                  SB.msk_default Any.t.{g} ev) =
                                                    false := by
                                              simpa only [ev, SB.msk_default,
                                                subevent_call_cris_eq,
                                                Bool.or_false] using Lmsk_false
                                            letI : HNormBool
                                                (msk Any.t.{g} ev ||
                                                  SB.msk_default Any.t.{g} ev)
                                                false := ⟨Hfail⟩
                                            cNormS
                                            have LmaskCheck :
                                                SModTr.omask_check (some msk) ev =
                                                  false := by
                                              exact Lmsk_false
                                            rw [LmaskCheck]
                                            cForceS PUnit.unit
                                            cStepsS
                                            cForcesS
                                            isplitl []
                                            · iunfold fspec_trivial, fspec_mk
                                              ipure_intro
                                              rfl
                                            · cStepsS
                                              cNormS
                                              cNormS
                                              iintro %empty
                                              exact False.elim empty.down.down
                                        · have Hdiff :
                                              PartialMap.get? spt.1
                                                  (fname.funid fn0) ≠
                                                PartialMap.get? sps.1
                                                  (fname.funid fn0) := by
                                            intro Hsame
                                            rw [Lspt, Lsps] at Hsame
                                            exact Ef_f0
                                              (Option.some.inj Hsame).symm
                                          have Lmsk :=
                                            (SP1 fn args msk (fspo, fbd)
                                              (by simpa [PartialMap.get?] using
                                                Hlookup) fn0 Hdiff).1
                                          simp only [Lsps, Lspt]
                                          let ev :=
                                            subevent (E := callE.{g})
                                              (F := crisE.{g} «Σ») Any.t.{g}
                                              (callE.Call fn0 args)
                                          have Hfail :
                                              (msk Any.t.{g} ev ||
                                                SB.msk_default Any.t.{g} ev) =
                                                  false := by
                                            simpa only [ev, SB.msk_default,
                                              subevent_call_cris_eq,
                                              Bool.or_false] using Lmsk
                                          letI : HNormBool
                                              (msk Any.t.{g} ev ||
                                                SB.msk_default Any.t.{g} ev)
                                              false := ⟨Hfail⟩
                                          cNormS
                                          have LmaskCheck :
                                              SModTr.omask_check (some msk) ev =
                                                false := by
                                            exact Lmsk
                                          rw [LmaskCheck]
                                          cForceS PUnit.unit
                                          cStepsS
                                          cForcesS
                                          isplitl []
                                          · iunfold fspec_trivial, fspec_mk
                                            ipure_intro
                                            rfl
                                          · cStepsS
                                            cNormS
                                            cNormS
                                            iintro %empty
                                            exact False.elim empty.down.down
                            | Spawn fn0 args =>
                                rw [Hit, SRed._bind, SRed._bind,
                                  SRed._spawn, SRed._spawn]
                                unfold SModTr.HoareSpawn
                                rw [SPS]
                                cStepsS
                                cStepsT
                                by_cases EQf_f0 :
                                    PartialMap.get? spt.1
                                        (fname.funid fn0) =
                                      PartialMap.get? sps.1
                                        (fname.funid fn0)
                                · by_cases Espt : spt.2 = true
                                  · simp only [Espt, ite_true]
                                    cStepsS
                                    cStepsT
                                    iintro %q
                                    cForceS q
                                    cStepsS
                                    let spawnEv :=
                                      subevent (E := callE.{g})
                                        (F := crisE.{g} «Σ») EventNat.{g}
                                        (callE.Spawn fn0 q)
                                    by_cases Hspawn :
                                        (msk EventNat.{g} spawnEv ||
                                          SB.msk_default EventNat.{g}
                                            spawnEv) = true
                                    · letI : CMaskPass msk spawnEv := ⟨Hspawn⟩
                                      have Hspawn_direct :
                                          msk EventNat.{g} spawnEv = true := by
                                        simpa only [spawnEv, SB.msk_default,
                                          subevent_call_cris_eq,
                                          Bool.or_false] using Hspawn
                                      cNormS
                                      simp only [spawnEv, Hspawn_direct]
                                      cStepsS
                                      cStepsT
                                      cStepsT
                                      cSpawn as (ntid)
                                      let assumeEv :=
                                        subevent (E := agE.{g} «Σ»)
                                          (F := crisE.{g} «Σ»)
                                          EventUnit.{g}
                                          (agE.Assume (YIELD ntid.down))
                                      by_cases Hassume :
                                          (msk EventUnit.{g} assumeEv ||
                                            SB.msk_default EventUnit.{g}
                                              assumeEv) = true
                                      · have Hassume_direct :
                                            msk EventUnit.{g} assumeEv = true := by
                                          simpa only [assumeEv, SB.msk_default,
                                            subevent_ag_cris_eq,
                                            Bool.or_false] using Hassume
                                        cNormS
                                        simp only [assumeEv, Hassume_direct]
                                        cStepsS
                                        iintro ASM
                                        cForceT
                                        iframe
                                        cStepsT
                                        cStepsT
                                        iapply wsim_choose_tgt
                                        iintro %q0
                                        rw [← EQf_f0]
                                        cNormS
                                        cStepsS
                                        iapply wsim_choose_src
                                        iexists q0
                                        cStepsS
                                        cStepsT
                                        iintro GRT
                                        cForceS
                                        iframe
                                        cStepsS
                                        cStepsT
                                        cStepsS
                                        have CIH_spawn :=
                                          CIH false
                                            (false, ktrH ntid)
                                        cByCoind CIH_spawn
                                      · have Hassume_false :
                                            (msk EventUnit.{g} assumeEv ||
                                              SB.msk_default EventUnit.{g}
                                                assumeEv) = false := by
                                          cases h :
                                              (msk EventUnit.{g} assumeEv ||
                                                SB.msk_default EventUnit.{g}
                                                  assumeEv) <;> simp_all
                                        letI : HNormBool
                                            (msk EventUnit.{g} assumeEv ||
                                              SB.msk_default EventUnit.{g}
                                                assumeEv) false :=
                                          ⟨Hassume_false⟩
                                        have Hassume_direct :
                                            msk EventUnit.{g} assumeEv = false := by
                                          simpa only [assumeEv, SB.msk_default,
                                            subevent_ag_cris_eq,
                                            Bool.or_false] using Hassume_false
                                        cNormS
                                        simp only [assumeEv, Hassume_direct]
                                        cNormS
                                        iapply wsim_take_src
                                        iintro %empty
                                        exact False.elim empty.down.down
                                    · have Hspawn_false :
                                          (msk EventNat.{g} spawnEv ||
                                            SB.msk_default EventNat.{g}
                                              spawnEv) = false := by
                                        cases h :
                                            (msk EventNat.{g} spawnEv ||
                                              SB.msk_default EventNat.{g}
                                                spawnEv) <;> simp_all
                                      letI : HNormBool
                                          (msk EventNat.{g} spawnEv ||
                                            SB.msk_default EventNat.{g}
                                              spawnEv) false :=
                                        ⟨Hspawn_false⟩
                                      have Hspawn_direct :
                                          msk EventNat.{g} spawnEv = false := by
                                        simpa only [spawnEv, SB.msk_default,
                                          subevent_call_cris_eq,
                                          Bool.or_false] using Hspawn_false
                                      cNormS
                                      simp only [spawnEv, Hspawn_direct]
                                      cNormS
                                      iapply wsim_take_src
                                      iintro %empty
                                      exact False.elim empty.down.down
                                  · have Espt_false : spt.2 = false := by
                                      cases h : spt.2 <;> simp_all
                                    simp only [Espt_false, ite_false]
                                    have Lmsk :=
                                      SP2 Espt_false fn msk (fspo, fbd)
                                        (by simpa [PartialMap.get?] using
                                          Hlookup)
                                        EventNat.{g} (callE.Spawn fn0 args)
                                        (by rfl)
                                    cStepsS
                                    cForceS args
                                    cStepsS
                                    let ev :=
                                      subevent (E := callE.{g})
                                        (F := crisE.{g} «Σ») EventNat.{g}
                                        (callE.Spawn fn0 args)
                                    have Hfail :
                                        (msk EventNat.{g} ev ||
                                          SB.msk_default EventNat.{g} ev) =
                                            false := by
                                      simpa only [ev, SB.msk_default,
                                        subevent_call_cris_eq,
                                        Bool.or_false] using Lmsk
                                    letI : HNormBool
                                        (msk EventNat.{g} ev ||
                                          SB.msk_default EventNat.{g} ev)
                                        false := ⟨Hfail⟩
                                    cNormS
                                    simp only [ev, Lmsk]
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                                · have Lmsk :=
                                    (SP1 fn args msk (fspo, fbd)
                                      (by simpa [PartialMap.get?] using
                                        Hlookup) fn0 EQf_f0).2
                                  by_cases Espt : spt.2 = true
                                  · simp only [Espt, ite_true]
                                    cStepsS
                                    cForceS args
                                    cStepsS
                                    let ev :=
                                      subevent (E := callE.{g})
                                        (F := crisE.{g} «Σ») EventNat.{g}
                                        (callE.Spawn fn0 args)
                                    have Hfail :
                                        (msk EventNat.{g} ev ||
                                          SB.msk_default EventNat.{g} ev) =
                                            false := by
                                      simpa only [ev, SB.msk_default,
                                        subevent_call_cris_eq,
                                        Bool.or_false] using Lmsk
                                    letI : HNormBool
                                        (msk EventNat.{g} ev ||
                                          SB.msk_default EventNat.{g} ev)
                                        false := ⟨Hfail⟩
                                    cNormS
                                    simp only [ev, Lmsk]
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                                  · have Espt_false : spt.2 = false := by
                                      cases h : spt.2 <;> simp_all
                                    simp only [Espt_false, ite_false]
                                    have Lmsk' :=
                                      SP2 Espt_false fn msk (fspo, fbd)
                                        (by simpa [PartialMap.get?] using
                                          Hlookup)
                                        EventNat.{g} (callE.Spawn fn0 args)
                                        (by rfl)
                                    cStepsS
                                    cForceS args
                                    cStepsS
                                    let ev :=
                                      subevent (E := callE.{g})
                                        (F := crisE.{g} «Σ») EventNat.{g}
                                        (callE.Spawn fn0 args)
                                    have Hfail :
                                        (msk EventNat.{g} ev ||
                                          SB.msk_default EventNat.{g} ev) =
                                            false := by
                                      simpa only [ev, SB.msk_default,
                                        subevent_call_cris_eq,
                                        Bool.or_false] using Lmsk'
                                    letI : HNormBool
                                        (msk EventNat.{g} ev ||
                                          SB.msk_default EventNat.{g} ev)
                                        false := ⟨Hfail⟩
                                    cNormS
                                    simp only [ev, Lmsk']
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                            | Yield tid =>
                                rw [Hit, SRed._bind, SRed._bind,
                                  SRed._yield, SRed._yield]
                                unfold SModTr.HoareYield
                                rw [SPS]
                                cStepsS
                                cStepsT
                                let yieldEv :=
                                  subevent (E := callE.{g})
                                    (F := crisE.{g} «Σ») EventUnit.{g}
                                    (callE.Yield tid)
                                by_cases Emsk :
                                    msk EventUnit.{g} yieldEv = true
                                · by_cases Espt : spt.2 = true
                                  · simp only [Espt, ite_true]
                                    cStepsS
                                    cStepsT
                                    iintro %q
                                    cForceS q
                                    cStepsS
                                    have LmaskCheck :
                                        SModTr.omask_check (some msk) yieldEv =
                                          true := by
                                      exact Emsk
                                    rw [LmaskCheck]
                                    cStepsT
                                    iintro GRT
                                    cForceS
                                    iframe
                                    cStepsS
                                    have HyieldPass :
                                        (msk EventUnit.{g} yieldEv ||
                                          SB.msk_default EventUnit.{g}
                                            yieldEv) = true := by
                                      simpa only [yieldEv, SB.msk_default,
                                        subevent_call_cris_eq,
                                        Bool.or_false] using Emsk
                                    letI : CMaskPass msk yieldEv :=
                                      ⟨HyieldPass⟩
                                    cNormS
                                    simp only [yieldEv, Emsk]
                                    cStepsS
                                    cStepsT
                                    cStepsT
                                    cYield [IST] IST
                                    let assumeEv :=
                                      subevent (E := agE.{g} «Σ»)
                                        (F := crisE.{g} «Σ») EventUnit.{g}
                                        (agE.Assume iprop(
                                          (TID q.down) ∗ (YIELD q.down) ∗
                                            (winv (α := α) (β := β)
                                              ((⊤ : CoPset),
                                                (⊤ : CoPset)))))
                                    by_cases Hassume :
                                        (msk EventUnit.{g} assumeEv ||
                                          SB.msk_default EventUnit.{g}
                                            assumeEv) = true
                                    · have Hassume_direct :
                                          msk EventUnit.{g} assumeEv = true := by
                                        simpa only [assumeEv, SB.msk_default,
                                          subevent_ag_cris_eq,
                                          Bool.or_false] using Hassume
                                      letI : HNormBool
                                          (msk EventUnit.{g} assumeEv) true :=
                                        ⟨Hassume_direct⟩
                                      cNormS
                                      simp only [assumeEv] at Hassume_direct
                                      rw [Hassume_direct]
                                      cStepsS
                                      iintro ASM
                                      cForceT
                                      iframe
                                      cStepsT
                                      cStepsS
                                      have CIH_yield :=
                                        CIH false
                                          (false, ktrH PUnit.unit)
                                      cByCoind CIH_yield
                                    · have Hassume_false :
                                          (msk EventUnit.{g} assumeEv ||
                                            SB.msk_default EventUnit.{g}
                                              assumeEv) = false := by
                                        cases h :
                                            (msk EventUnit.{g} assumeEv ||
                                              SB.msk_default EventUnit.{g}
                                                assumeEv) <;> simp_all
                                      letI : HNormBool
                                          (msk EventUnit.{g} assumeEv ||
                                            SB.msk_default EventUnit.{g}
                                              assumeEv) false :=
                                        ⟨Hassume_false⟩
                                      have Hassume_direct :
                                          msk EventUnit.{g} assumeEv = false := by
                                        simpa only [assumeEv, SB.msk_default,
                                          subevent_ag_cris_eq,
                                          Bool.or_false] using Hassume_false
                                      letI : HNormBool
                                          (msk EventUnit.{g} assumeEv) false :=
                                        ⟨Hassume_direct⟩
                                      cNormS
                                      simp only [assumeEv] at Hassume_direct
                                      rw [Hassume_direct]
                                      cNormS
                                      iapply wsim_take_src
                                      iintro %empty
                                      exact False.elim empty.down.down
                                  · have Espt_false : spt.2 = false := by
                                      cases h : spt.2 <;> simp_all
                                    have Lmsk :=
                                      SP2 Espt_false fn msk (fspo, fbd)
                                        (by simpa [PartialMap.get?] using
                                          Hlookup)
                                        EventUnit.{g} (callE.Yield tid)
                                        (by rfl)
                                    exact absurd Emsk (by simpa [yieldEv, Lmsk])
                                · have Emsk_false :
                                      msk EventUnit.{g} yieldEv = false := by
                                    cases h : msk EventUnit.{g} yieldEv <;>
                                      simp_all
                                  cStepsS
                                  cForceS (⟨tid⟩ : EventNat.{g})
                                  cStepsS
                                  have LmaskCheck :
                                      SModTr.omask_check (some msk) yieldEv =
                                        false := by
                                    exact Emsk_false
                                  rw [LmaskCheck]
                                  cForceS
                                  isplitl []
                                  · iemp_intro
                                  · cStepsS
                                    have Hfail :
                                        (msk EventUnit.{g} yieldEv ||
                                          SB.msk_default EventUnit.{g}
                                            yieldEv) = false := by
                                      simpa only [yieldEv, SB.msk_default,
                                        subevent_call_cris_eq,
                                        Bool.or_false] using Emsk_false
                                    letI : HNormBool
                                        (msk EventUnit.{g} yieldEv ||
                                          SB.msk_default EventUnit.{g}
                                            yieldEv) false := ⟨Hfail⟩
                                    cNormS
                                    simp only [yieldEv, Emsk_false]
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                            | GetTid =>
                                rw [Hit, SRed._bind, SRed._bind,
                                  SRed._gettid, SRed._gettid]
                                unfold SModTr.HoareGetTid
                                rw [SPS]
                                cStepsS
                                cStepsT
                                let gettidEv :=
                                  subevent (E := callE.{g})
                                    (F := crisE.{g} «Σ») EventNat.{g}
                                    callE.GetTid
                                by_cases Emsk :
                                    msk EventNat.{g} gettidEv = true
                                · by_cases Espt : spt.2 = true
                                  · simp only [Espt, ite_true]
                                    cStepsS
                                    cStepsT
                                    iintro %q
                                    cForceS q
                                    cStepsS
                                    have LmaskCheck :
                                        SModTr.omask_check (some msk) gettidEv =
                                          true := by
                                      exact Emsk
                                    rw [LmaskCheck]
                                    cStepsT
                                    iintro GRT
                                    cForceS
                                    iframe
                                    cStepsS
                                    have HgettidPass :
                                        (msk EventNat.{g} gettidEv ||
                                          SB.msk_default EventNat.{g}
                                            gettidEv) = true := by
                                      simpa only [gettidEv, SB.msk_default,
                                        subevent_call_cris_eq,
                                        Bool.or_false] using Emsk
                                    letI : CMaskPass msk gettidEv :=
                                      ⟨HgettidPass⟩
                                    cNormS
                                    simp only [gettidEv, Emsk]
                                    cStepsS
                                    cStepsT
                                    cStepsT
                                    cNormS
                                    cNormT
                                    iapply wsim_gettid
                                    iintro %ntid
                                    let assumeEv :=
                                      subevent (E := agE.{g} «Σ»)
                                        (F := crisE.{g} «Σ») EventUnit.{g}
                                        (agE.Assume iprop(
                                          ⌜ntid.down = q.down⌝ ∗ (TID q.down)))
                                    by_cases Hassume :
                                        (msk EventUnit.{g} assumeEv ||
                                          SB.msk_default EventUnit.{g}
                                            assumeEv) = true
                                    · have Hassume_direct :
                                          msk EventUnit.{g} assumeEv = true := by
                                        simpa only [assumeEv, SB.msk_default,
                                          subevent_ag_cris_eq,
                                          Bool.or_false] using Hassume
                                      letI : HNormBool
                                          (msk EventUnit.{g} assumeEv) true :=
                                        ⟨Hassume_direct⟩
                                      cStepsS
                                      iintro ASM
                                      cForceT
                                      iframe
                                      cStepsT
                                      cStepsS
                                      have CIH_gettid :=
                                        CIH false
                                          (false, ktrH ntid)
                                      cByCoind CIH_gettid
                                    · have Hassume_false :
                                          (msk EventUnit.{g} assumeEv ||
                                            SB.msk_default EventUnit.{g}
                                              assumeEv) = false := by
                                        cases h :
                                            (msk EventUnit.{g} assumeEv ||
                                              SB.msk_default EventUnit.{g}
                                                assumeEv) <;> simp_all
                                      letI : HNormBool
                                          (msk EventUnit.{g} assumeEv ||
                                            SB.msk_default EventUnit.{g}
                                              assumeEv) false :=
                                        ⟨Hassume_false⟩
                                      have Hassume_direct :
                                          msk EventUnit.{g} assumeEv = false := by
                                        simpa only [assumeEv, SB.msk_default,
                                          subevent_ag_cris_eq,
                                          Bool.or_false] using Hassume_false
                                      letI : HNormBool
                                          (msk EventUnit.{g} assumeEv) false :=
                                        ⟨Hassume_direct⟩
                                      cNormS
                                      iapply wsim_take_src
                                      iintro %empty
                                      exact False.elim empty.down.down
                                  · have Espt_false : spt.2 = false := by
                                      cases h : spt.2 <;> simp_all
                                    have Lmsk :=
                                      SP2 Espt_false fn msk (fspo, fbd)
                                        (by simpa [PartialMap.get?] using
                                          Hlookup)
                                        EventNat.{g} callE.GetTid
                                        (by rfl)
                                    exact absurd Emsk
                                      (by simpa [gettidEv, Lmsk])
                                · have Emsk_false :
                                      msk EventNat.{g} gettidEv = false := by
                                    cases h : msk EventNat.{g} gettidEv <;>
                                      simp_all
                                  cStepsS
                                  cForceS (⟨0⟩ : EventNat.{g})
                                  cStepsS
                                  have LmaskCheck :
                                      SModTr.omask_check (some msk) gettidEv =
                                        false := by
                                    exact Emsk_false
                                  rw [LmaskCheck]
                                  cForceS
                                  isplitl []
                                  · iemp_intro
                                  · cStepsS
                                    have Hfail :
                                        (msk EventNat.{g} gettidEv ||
                                          SB.msk_default EventNat.{g}
                                            gettidEv) = false := by
                                      simpa only [gettidEv, SB.msk_default,
                                        subevent_call_cris_eq,
                                        Bool.or_false] using Emsk_false
                                    letI : HNormBool
                                        (msk EventNat.{g} gettidEv ||
                                          SB.msk_default EventNat.{g}
                                            gettidEv) false := ⟨Hfail⟩
                                    cNormS
                                    simp only [gettidEv, Emsk_false]
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                          · rcases Hrest with
                              ⟨V, s, ktrH, Hit⟩ | ⟨V, e, ktrH, Hit⟩
                            · cases s with
                              | SPut k v =>
                                  rw [Hit, SRed._bind, SRed._bind,
                                    SRed._pg, SRed._pg]
                                  cStepsS
                                  cStepsT
                                  let ev :=
                                    subevent (E := pgE.{g})
                                      (F := crisE.{g} «Σ») EventUnit.{g}
                                      (pgE.SPut k v)
                                  by_cases Hmsk :
                                      (msk EventUnit.{g} ev ||
                                        SB.msk_default EventUnit.{g} ev) = true
                                  · letI : CMaskPass msk ev := ⟨Hmsk⟩
                                    have Hdirect :
                                        msk EventUnit.{g} ev = true := by
                                      simpa [ev, SB.msk_default,
                                        subevent_pg_cris_eq] using Hmsk
                                    simp only [ev, Hdirect]
                                    cNormS
                                    cNormT
                                    iapply (wsim_sput_eq
                                      (STATE := STATE)
                                      (fl_s := sandbox_fnsemmap
                                        (Mod.fnsems (SMod.to_mod_cancel
                                          (Γ := Γ) (α := α) (β := β)
                                          sps md)))
                                      (fl_t := sandbox_fnsemmap
                                        (Mod.fnsems (SMod.to_mod
                                          (Γ := Γ) (α := α) (β := β)
                                          spt md)))
                                      (S := LawfulSet.ofList
                                        (Mod.scopes (SMod.to_mod
                                          (Γ := Γ) (α := α) (β := β)
                                          spt md)))
                                      (Ep := ((∅, ∅) : CoPset × CoPset))
                                      (g := grel)
                                      (Rs := Any.t.{g}) (Rt := Any.t.{g})
                                      (RR := ist_with_eq
                                        (IstEq (SMod.to_mod (Γ := Γ)
                                          (α := α) (β := β) spt md) STATE))
                                      (ps := ps) (pt := pt) (k := k)
                                      (v' := v)
                                      (k_s := fun u : EventUnit.{g} =>
                                        SB.sandbox msk
                                          (SModTr._trans (Γ := Γ)
                                            (α := α) (β := β) sps
                                            (some msk)
                                            (ktrH u)))
                                      (k_t := fun u : EventUnit.{g} =>
                                        SB.sandbox msk
                                          (SModTr._trans (Γ := Γ)
                                            (α := α) (β := β) spt none
                                            (ktrH u))))
                                    · rw [← LawfulSet.mem_ofList]
                                      exact HPUT k v Hdirect
                                    · isplitl [IST]
                                      · iexact IST
                                      · iintro IST
                                        cStepsS
                                        cStepsT
                                        have CIH_sput :=
                                          CIH false
                                            (false, ktrH PUnit.unit)
                                        cByCoind CIH_sput
                                  · have Hfail :
                                        (msk EventUnit.{g} ev ||
                                          SB.msk_default EventUnit.{g} ev) =
                                            false := by
                                      cases h :
                                          (msk EventUnit.{g} ev ||
                                            SB.msk_default EventUnit.{g} ev) <;>
                                        simp_all
                                    letI : HNormBool
                                        (msk EventUnit.{g} ev ||
                                          SB.msk_default EventUnit.{g} ev)
                                        false := ⟨Hfail⟩
                                    have Hdirect :
                                        msk EventUnit.{g} ev = false := by
                                      simpa [ev, SB.msk_default,
                                        subevent_pg_cris_eq] using Hfail
                                    simp only [ev, Hdirect]
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                              | SGet k =>
                                  rw [Hit, SRed._bind, SRed._bind,
                                    SRed._pg, SRed._pg]
                                  cStepsS
                                  cStepsT
                                  let ev :=
                                    subevent (E := pgE.{g})
                                      (F := crisE.{g} «Σ») Any.t.{g}
                                      (pgE.SGet k)
                                  by_cases Hmsk :
                                      (msk Any.t.{g} ev ||
                                        SB.msk_default Any.t.{g} ev) = true
                                  · letI : CMaskPass msk ev := ⟨Hmsk⟩
                                    have Hdirect :
                                        msk Any.t.{g} ev = true := by
                                      simpa [ev, SB.msk_default,
                                        subevent_pg_cris_eq] using Hmsk
                                    simp only [ev, Hdirect]
                                    cNormS
                                    cNormT
                                    iapply (wsim_sget_eq
                                      (STATE := STATE)
                                      (fl_s := sandbox_fnsemmap
                                        (Mod.fnsems (SMod.to_mod_cancel
                                          (Γ := Γ) (α := α) (β := β)
                                          sps md)))
                                      (fl_t := sandbox_fnsemmap
                                        (Mod.fnsems (SMod.to_mod
                                          (Γ := Γ) (α := α) (β := β)
                                          spt md)))
                                      (S := LawfulSet.ofList
                                        (Mod.scopes (SMod.to_mod
                                          (Γ := Γ) (α := α) (β := β)
                                          spt md)))
                                      (Ep := ((∅, ∅) : CoPset × CoPset))
                                      (g := grel)
                                      (RR := ist_with_eq
                                        (IstEq (SMod.to_mod (Γ := Γ)
                                          (α := α) (β := β) spt md) STATE))
                                      (ps := ps) (pt := pt) (k := k))
                                    · rw [← LawfulSet.mem_ofList]
                                      exact HGET k Hdirect
                                    · isplitl [IST]
                                      · iexact IST
                                      · iintro %v IST
                                        cStepsS
                                        cStepsT
                                        have CIH_sget :=
                                          CIH false (false, ktrH v)
                                        cByCoind CIH_sget
                                  · have Hfail :
                                        (msk Any.t.{g} ev ||
                                          SB.msk_default Any.t.{g} ev) =
                                            false := by
                                      cases h :
                                          (msk Any.t.{g} ev ||
                                            SB.msk_default Any.t.{g} ev) <;>
                                        simp_all
                                    letI : HNormBool
                                        (msk Any.t.{g} ev ||
                                          SB.msk_default Any.t.{g} ev)
                                        false := ⟨Hfail⟩
                                    have Hdirect : msk Any.t.{g} ev = false := by
                                      simpa [ev, SB.msk_default,
                                        subevent_pg_cris_eq] using Hfail
                                    simp only [ev, Hdirect]
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                            · cases e with
                              | Choose X =>
                                  rw [Hit, SRed._bind, SRed._bind,
                                    SRed._core, SRed._core]
                                  cStepsT
                                  iintro %q
                                  cForceS q
                                  have CIH_choose :=
                                    CIH false (false, ktrH q)
                                  cByCoind CIH_choose
                              | Take X =>
                                  rw [Hit, SRed._bind, SRed._bind,
                                    SRed._core, SRed._core]
                                  let ev :=
                                    subevent (E := coreE.{g})
                                      (F := crisE.{g} «Σ») V
                                      (coreE.Take V)
                                  by_cases Hmsk :
                                      (msk V ev || SB.msk_default V ev) = true
                                  · letI : CMaskPass msk ev := ⟨Hmsk⟩
                                    cNormS
                                    cNormT
                                    cStepsS
                                    iintro %q
                                    cForceT q
                                    cStepsT
                                    have CIH_take :=
                                      CIH false (false, ktrH q)
                                    cByCoind CIH_take
                                  · have Hfail :
                                        (msk V ev || SB.msk_default V ev) =
                                          false := by
                                      cases h :
                                          (msk V ev ||
                                            SB.msk_default V ev) <;> simp_all
                                    letI : HNormBool
                                        (msk V ev || SB.msk_default V ev)
                                        false := ⟨Hfail⟩
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                              | IO fn0 arg0 =>
                                  rw [Hit, SRed._bind, SRed._bind,
                                    SRed._core, SRed._core]
                                  cStepsS
                                  cStepsT
                                  let ev :=
                                    subevent (E := coreE.{g})
                                      (F := crisE.{g} «Σ») V
                                      (coreE.IO fn0 arg0)
                                  by_cases Hmsk :
                                      (msk V ev || SB.msk_default V ev) = true
                                  · letI : CMaskPass msk ev := ⟨Hmsk⟩
                                    have Hdirect : msk V ev = true := by
                                      simpa only [ev, SB.msk_default,
                                        subevent_core_cris_eq,
                                        Bool.or_false] using Hmsk
                                    simp only [ev, Hdirect]
                                    cNormS
                                    cNormT
                                    iapply wsim_io
                                    iintro %ret
                                    cStepsS
                                    cStepsT
                                    have CIH_io :=
                                      CIH false (false, ktrH ret)
                                    cByCoind CIH_io
                                  · have Hfail :
                                        (msk V ev || SB.msk_default V ev) =
                                          false := by
                                      cases h :
                                          (msk V ev ||
                                            SB.msk_default V ev) <;> simp_all
                                    letI : HNormBool
                                        (msk V ev || SB.msk_default V ev)
                                        false := ⟨Hfail⟩
                                    have Hdirect : msk V ev = false := by
                                      simpa only [ev, SB.msk_default,
                                        subevent_core_cris_eq,
                                        Bool.or_false] using Hfail
                                    simp only [ev, Hdirect]
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %empty
                                    exact False.elim empty.down.down
                cases fspo with
                | none =>
                    cStepsS
                    cStepsT
                    iapply (HYP true true (fbd arg))
                    iexact IST
                | some fsp =>
                    simp only
                    cStepsS
                    cStepsT
                    let takeFSpecEv :=
                      subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
                        (FSpec.{g} «Σ» fsp)
                        (coreE.Take (FSpec.{g} «Σ» fsp))
                    by_cases HtakeFSpec :
                        (msk (FSpec.{g} «Σ» fsp) takeFSpecEv ||
                          SB.msk_default (FSpec.{g} «Σ» fsp)
                            takeFSpecEv) = true
                    · letI : CMaskPass msk takeFSpecEv := ⟨HtakeFSpec⟩
                      cNormS
                      cNormT
                      iapply wsim_take_src
                      iintro %PQ
                      iapply wsim_take_tgt
                      iexists PQ
                      cStepsS
                      cStepsT
                      let takeAnyEv :=
                        subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
                          Any.t.{g} (coreE.Take Any.t.{g})
                      by_cases HtakeAny :
                          (msk Any.t.{g} takeAnyEv ||
                            SB.msk_default Any.t.{g} takeAnyEv) = true
                      · letI : CMaskPass msk takeAnyEv := ⟨HtakeAny⟩
                        cNormS
                        cNormT
                        iapply wsim_take_src
                        iintro %varg
                        iapply wsim_take_tgt
                        iexists varg
                        cStepsS
                        cStepsT
                        let assumeEv :=
                          subevent (E := agE.{g} «Σ»)
                            (F := crisE.{g} «Σ») EventUnit.{g}
                            (agE.Assume (PQ.Precond varg arg))
                        by_cases Hassume :
                            (msk EventUnit.{g} assumeEv ||
                              SB.msk_default EventUnit.{g} assumeEv) = true
                        · letI : CMaskPass msk assumeEv := ⟨Hassume⟩
                          have Hassume_direct :
                              msk EventUnit.{g} assumeEv = true := by
                            simpa only [assumeEv, SB.msk_default,
                              subevent_ag_cris_eq, Bool.or_false] using Hassume
                          simp only [assumeEv, Hassume_direct]
                          cNormS
                          cNormT
                          iapply wsim_assume_src
                          iintro PRE
                          iapply wsim_assume_tgt
                          isplitl [PRE]
                          · iexact PRE
                          · cStepsS
                            cStepsT
                            iapply (wsim_bind_ibot
                              (QQ := ist_with_eq
                                (IstEq (SMod.to_mod (Γ := Γ)
                                  (α := α) (β := β) spt md) STATE)))
                            isplitl [IST]
                            · iapply (HYP true true (fbd varg))
                              iexact IST
                            · iintro %vret_src %vret_tgt Q
                              iunfold ist_with_eq in Q
                              icases Q with ⟨%Hvret, IST⟩
                              subst vret_tgt
                              cStepsT
                              iintro %ret
                              cForceS ret
                              cStepsS
                              cStepsT
                              iintro POST
                              iapply wsim_guarantee_src
                              isplitl [POST]
                              · iexact POST
                              · cStepsS
                                cStepsT
                                iapply wsim_ret
                                iunfold ist_with_eq
                                isplitl []
                                · ipure_intro
                                  rfl
                                · iexact IST
                        · have Hassume_false :
                              (msk EventUnit.{g} assumeEv ||
                                SB.msk_default EventUnit.{g} assumeEv) =
                                  false := by
                            cases h :
                                (msk EventUnit.{g} assumeEv ||
                                  SB.msk_default EventUnit.{g} assumeEv) <;>
                              simp_all
                          letI : HNormBool
                              (msk EventUnit.{g} assumeEv ||
                                SB.msk_default EventUnit.{g} assumeEv)
                              false := ⟨Hassume_false⟩
                          have Hassume_direct :
                              msk EventUnit.{g} assumeEv = false := by
                            simpa only [assumeEv, SB.msk_default,
                              subevent_ag_cris_eq, Bool.or_false] using
                                Hassume_false
                          simp only [assumeEv, Hassume_direct]
                          cNormS
                          iapply wsim_take_src
                          iintro %empty
                          exact False.elim empty.down.down
                      · have HtakeAny_false :
                            (msk Any.t.{g} takeAnyEv ||
                              SB.msk_default Any.t.{g} takeAnyEv) = false := by
                          cases h :
                              (msk Any.t.{g} takeAnyEv ||
                                SB.msk_default Any.t.{g} takeAnyEv) <;>
                            simp_all
                        letI : HNormBool
                            (msk Any.t.{g} takeAnyEv ||
                              SB.msk_default Any.t.{g} takeAnyEv) false :=
                          ⟨HtakeAny_false⟩
                        cNormS
                        iapply wsim_take_src
                        iintro %empty
                        exact False.elim empty.down.down
                    · have HtakeFSpec_false :
                          (msk (FSpec.{g} «Σ» fsp) takeFSpecEv ||
                            SB.msk_default (FSpec.{g} «Σ» fsp)
                              takeFSpecEv) = false := by
                        cases h :
                            (msk (FSpec.{g} «Σ» fsp) takeFSpecEv ||
                              SB.msk_default (FSpec.{g} «Σ» fsp)
                                takeFSpecEv) <;> simp_all
                      letI : HNormBool
                          (msk (FSpec.{g} «Σ» fsp) takeFSpecEv ||
                            SB.msk_default (FSpec.{g} «Σ» fsp)
                              takeFSpecEv) false := ⟨HtakeFSpec_false⟩
                      cNormS
                      iapply wsim_take_src
                      iintro %empty
                      exact False.elim empty.down.down

end

end CRIS
