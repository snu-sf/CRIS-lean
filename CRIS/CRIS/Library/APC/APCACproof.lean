/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.APC.APCC
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Lean.Elab.Tactic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # APC contextual-to-abstract proof

Lean port of `library/apc/APCACproof.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open Lean Elab Tactic Meta Qq
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace APCAC

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ]

variable (sp_c sp_a sp_pure : specmap.{g+1} «Σ»)
variable (md : Mod.t.{g+1} «Σ»)

private theorem is_Some_proj_spec.{u} {α : Type u} {mx : Option α}
    (h : is_Some mx) : mx = some (is_Some_proj h) := by
  cases mx with
  | some _ => rfl
  | none => exact False.elim (is_Some_None h)

omit Γ α β τ hsub hinv hcris in
private theorem find_body_dom_of_lookup
    {md : Mod.t.{g+1} «Σ»} {fn : String} {body : fbody.{g+1} «Σ»}
    (Hlookup : find_body md fn = some (some body)) :
    fname.funid fn ∈ FinMapDom.dom (Mod.fnsems md) := by
  change (PartialMap.get? (Mod.fnsems md) (fname.funid fn)).isSome = true
  change PartialMap.get? (sandbox_fnsemmap (Mod.fnsems md)) (fname.funid fn) =
    some (some body) at Hlookup
  rw [sandbox_fnsemmap_lookup] at Hlookup
  cases hget : PartialMap.get? (Mod.fnsems md) (fname.funid fn) with
  | none =>
      simp [hget] at Hlookup
  | some opt =>
      simp [hget]

omit Γ α β τ hsub hinv hcris in
private theorem find_body_eq_sandbox_lookup
    {md : Mod.t.{g+1} «Σ»} {fn : String} {body : fbody.{g+1} «Σ»}
    (Hlookup : find_body md fn = some (some body)) :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems md)) (fname.funid fn) =
      some (some body) := by
  change PartialMap.get? (sandbox_fnsemmap (Mod.fnsems md)) (fname.funid fn) =
    some (some body) at Hlookup
  exact Hlookup

private theorem PureIsPure_of_is_Some
    (PureIsPure :
      ∀ fn fsp,
        PartialMap.get? sp_pure.1 (fname.funid fn) = some fsp →
          ∃ msk : emask.{g+1} «Σ»,
            find_body md fn =
              some (some (pure_specbody (Γ := Γ) (α := α) (β := β)
                sp_a msk (some fsp))) ∧
            (∀ arg : Any.t.{g+1},
              msk _ (subevent (E := callE.{g+1})
                (F := crisE.{g+1} «Σ») Any.t.{g+1}
                (callE.Call (fn_name APC.apc.{g}) arg)) = true) ∧
            (∀ X : Type (g+2),
              msk _ (subevent (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ») X (coreE.Take X)) = true) ∧
            (∀ X : Type (g+2),
              msk _ (subevent (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ») X (coreE.Choose X)) = true) ∧
            (∀ P : iProp «Σ»,
              msk _ (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume P)) = true) ∧
            (∀ P : iProp «Σ»,
              msk _ (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee P)) = true))
    {fn : String}
    (Hsome : is_Some (PartialMap.get? sp_pure.1 (fname.funid fn))) :
      ∃ msk : emask.{g+1} «Σ»,
        find_body md fn =
          some (some (pure_specbody (Γ := Γ) (α := α) (β := β)
            sp_a msk (some (is_Some_proj Hsome)))) ∧
        (∀ arg : Any.t.{g+1},
          msk _ (subevent (E := callE.{g+1})
            (F := crisE.{g+1} «Σ») Any.t.{g+1}
            (callE.Call (fn_name APC.apc.{g}) arg)) = true) ∧
        (∀ X : Type (g+2),
          msk _ (subevent (E := coreE.{g+1})
            (F := crisE.{g+1} «Σ») X (coreE.Take X)) = true) ∧
        (∀ X : Type (g+2),
          msk _ (subevent (E := coreE.{g+1})
            (F := crisE.{g+1} «Σ») X (coreE.Choose X)) = true) ∧
        (∀ P : iProp «Σ»,
          msk _ (subevent (E := agE.{g+1} «Σ»)
            (F := crisE.{g+1} «Σ») EventUnit.{g+1}
            (agE.Assume P)) = true) ∧
        (∀ P : iProp «Σ»,
          msk _ (subevent (E := agE.{g+1} «Σ»)
            (F := crisE.{g+1} «Σ») EventUnit.{g+1}
            (agE.Guarantee P)) = true) := by
  exact PureIsPure fn (is_Some_proj Hsome) (is_Some_proj_spec Hsome)

@[rocq_alias APCAC.Ist]
def Ist (_ : stateGS «Σ») : iProp «Σ» := iprop(True)

abbrev APCCMod (SpC : specmap.{g+1} «Σ») (md : Mod.t.{g+1} «Σ») :
    Mod.t.{g+1} «Σ» :=
  APCC.t (Γ := Γ) (α := α) (β := β) SpC ★ md

abbrev APCAMod (SpA SpPure : specmap.{g+1} «Σ») (md : Mod.t.{g+1} «Σ») :
    Mod.t.{g+1} «Σ» :=
  APCA.t (Γ := Γ) (α := α) (β := β) SpPure SpA ★ md

abbrev IstFull (md : Mod.t.{g+1} «Σ») (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(Ist STATE ∗ IstEq (STATE := STATE) md)

private theorem APCC_fnsems_dom (SpC : specmap.{g+1} «Σ») :
    FinMapDom.dom (Mod.fnsems (APCC.t (Γ := Γ) (α := α) (β := β) SpC)) =
      fun fn => fn = fname.funid (fn_name APC.apc.{g}) := by
  funext fn
  apply propext
  change
    (PartialMap.get? (Mod.fnsems (APCC.t (Γ := Γ) (α := α) (β := β) SpC))
      fn).isSome = true ↔ fn = fname.funid (fn_name APC.apc.{g})
  unfold APCC.t SMod.to_mod Mod.fnsems APCC.smod SMod.fnsems APCC.fnsems
  rw [cStart_lookup_extTreeMap_map]
  by_cases hfn : fn = fname.funid (fn_name APC.apc.{g})
  · subst fn
    rw [Iris.Std.lookup_singleton]
    simp
  · have hne : fname.funid (fn_name APC.apc.{g}) ≠ fn := by
      intro h
      exact hfn h.symm
    rw [Iris.Std.lookup_singleton_ne hne]
    simp [hfn]

private theorem APCA_fnsems_dom (SpA SpPure : specmap.{g+1} «Σ») :
    FinMapDom.dom
        (Mod.fnsems (APCA.t (Γ := Γ) (α := α) (β := β) SpPure SpA)) =
      fun fn => fn = fname.funid (fn_name APC.apc.{g}) := by
  funext fn
  apply propext
  change
    (PartialMap.get? (Mod.fnsems (APCA.t (Γ := Γ) (α := α) (β := β) SpPure SpA))
      fn).isSome = true ↔ fn = fname.funid (fn_name APC.apc.{g})
  unfold APCA.t SMod.to_mod Mod.fnsems APCA.smod SMod.fnsems APCA.fnsems
  rw [cStart_lookup_extTreeMap_map]
  by_cases hfn : fn = fname.funid (fn_name APC.apc.{g})
  · subst fn
    rw [Iris.Std.lookup_singleton]
    simp
  · have hne : fname.funid (fn_name APC.apc.{g}) ≠ fn := by
      intro h
      exact hfn h.symm
    rw [Iris.Std.lookup_singleton_ne hne]
    simp [hfn]

private theorem APCC_fnsems_all_some (SpC : specmap.{g+1} «Σ») :
    FinMap.map_Forall
      (fun _ (v : Option (mod_fnsem.{g+1} «Σ»)) => v.isSome = true)
      (Mod.fnsems (APCC.t (Γ := Γ) (α := α) (β := β) SpC)) := by
  intro k v Hlookup
  unfold APCC.t SMod.to_mod Mod.fnsems APCC.smod SMod.fnsems APCC.fnsems at Hlookup
  rw [cStart_lookup_extTreeMap_map] at Hlookup
  cases hget :
      PartialMap.get?
        (PartialMap.singleton (fname.funid (fn_name APC.apc.{g}))
          (some (msk_scp APCI.scp msk_true,
            (fsp_some (APCA.apc_spec («Σ» := «Σ»)), fbody_trivial))) :
          fnsemmap.{g+1} «Σ») k with
  | none =>
      simp [hget] at Hlookup
  | some a =>
      simp [hget] at Hlookup
      rw [Iris.Std.lookup_singleton_Some] at hget
      rcases hget with ⟨_, ha⟩
      subst a
      subst v
      rfl

private theorem APCC_initial_st (SpC : specmap.{g+1} «Σ») :
    Mod.initial_st (APCC.t (Γ := Γ) (α := α) (β := β) SpC) = ∅ := by
  rfl

private theorem APCA_initial_st (SpA SpPure : specmap.{g+1} «Σ») :
    Mod.initial_st (APCA.t (Γ := Γ) (α := α) (β := β) SpPure SpA) = ∅ := by
  rfl

set_option maxHeartbeats 1600000

@[rocq_alias APCAC.simF_apc]
theorem simF_apc [STATE : stateGS «Σ»]
    (APCInSpA : APCA.sp («Σ» := «Σ») ⊆ sp_a)
    (PureInSpA : sp_pure ⊆ sp_a)
    (PureIsPure :
      ∀ fn fsp,
        PartialMap.get? sp_pure.1 (fname.funid fn) = some fsp →
          ∃ msk : emask.{g+1} «Σ»,
            find_body md fn =
              some (some (pure_specbody (Γ := Γ) (α := α) (β := β)
                sp_a msk (some fsp))) ∧
            (∀ arg : Any.t.{g+1},
              msk _ (subevent (E := callE.{g+1})
                (F := crisE.{g+1} «Σ») Any.t.{g+1}
                (callE.Call (fn_name APC.apc.{g}) arg)) = true) ∧
            (∀ X : Type (g+2),
              msk _ (subevent (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ») X (coreE.Take X)) = true) ∧
            (∀ X : Type (g+2),
              msk _ (subevent (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ») X (coreE.Choose X)) = true) ∧
            (∀ P : iProp «Σ»,
              msk _ (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume P)) = true) ∧
            (∀ P : iProp «Σ»,
              msk _ (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee P)) = true)) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open (APCCMod (τ := τ) sp_c md)
      (APCAMod (τ := τ) sp_a sp_pure md)
      (IstFull md STATE) (fname.funid (fn_name APC.apc.{g})) := by
  letI : concGS «Σ» := crisG_conc (Γ := Γ) (α := α) (β := β) (τ := τ)
  cStartFunSim
  rename_i WFS WFT arg
  · unfold APCA.apc_body
    cNormS
    iapply wsim_take_src_fspec
    iintro %ordMeta
    change APCOrd.{g} at ordMeta
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold APCA.apc_spec, fspec_mk in ASM
    ipure ASM
    rcases ASM with ⟨Hvarg, Harg⟩
    rw [Harg, Hvarg]
    cNormT
    iapply wsim_take_tgt
    iexists (FSpec_mk (APCA.apc_spec.precond ordMeta)
      (APCA.apc_spec.postcond ordMeta)
      (fspec_to_rel_satisfy APCA.apc_spec ordMeta))
    cNormT
    iapply wsim_take_tgt
    iexists (apcOrdAny ordMeta.down)
    cNormT
    iapply wsim_assume_tgt
    isplitl []
    · iunfold APCA.apc_spec, fspec_mk
      ipure_intro
      constructor <;> rfl
    · unfold APC
      simp only [apcOrdAny, Any.upcast_downcast]
      cNormT
      cNormT
      iapply wsim_choose_tgt
      iintro %widOrd
      cNormT
      prependRetS (PUnit.unit : PUnit.{1})
      cBind (fun _ _ => IstFull md STATE) as (ret_src ret_tgt) R
      · iapply wsim_reset
        istop
        revert widOrd
        induction ordMeta.down using Ord.lt_well_founded.induction
        case h depOrd IHdep =>
          intro widOrd
          istart
          iintro IST
          iapply wsim_reset
          istop
          induction widOrd.down using Ord.lt_well_founded.induction
          case h widOrd0 IHwid =>
            istart
            iintro IST
            rw [unfold_APC]
            cNormT
            iapply wsim_choose_tgt
            iintro %tagStep
            cNormT
            by_cases hbrk : tagStep.down = true
            · rw [ite_eq_left hbrk]
              cNormT
              iapply wsim_ret
              iexact IST
            · rw [ite_eq_right hbrk]
              cNormT
              iapply wsim_choose_tgt
              iintro %widNext
              cNormT
              iapply wsim_choose_tgt
              iintro %widLt
              cNormT
              iapply wsim_choose_tgt
              iintro %fnSel
              cNormT
              iapply wsim_choose_tgt
              iintro %callOrd
              cNormT
              iapply wsim_guar_tgt
              iintro %GRT
              rcases GRT with ⟨Hsome, HltDep⟩
              let fsp := is_Some_proj Hsome
              have HPure :=
                PureIsPure_of_is_Some (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) (sp_a := sp_a) (sp_pure := sp_pure)
                  (md := md) PureIsPure (fn := fnSel.down) Hsome
              rcases HPure with
                ⟨msk, Hlookup, Hcall, Htake, Hchoose, Hassume, Hguarantee⟩
              letI : CMaskPass msk
                  (subevent (E := coreE.{g+1})
                    (F := crisE.{g+1} «Σ»)
                    (FSpec.{g+1} «Σ» fsp)
                    (coreE.Take (FSpec.{g+1} «Σ» fsp))) :=
                ⟨by
                  rw [Bool.or_eq_true]
                  exact Or.inl (Htake (FSpec.{g+1} «Σ» fsp))⟩
              letI : CMaskPass msk
                  (subevent (E := coreE.{g+1})
                    (F := crisE.{g+1} «Σ») Any.t.{g+1}
                    (coreE.Take Any.t.{g+1})) :=
                ⟨by
                  rw [Bool.or_eq_true]
                  exact Or.inl (Htake Any.t.{g+1})⟩
              have HfspA :
                  PartialMap.get? sp_a.1 (fname.funid fnSel.down) = some fsp :=
                PureInSpA.1 (fname.funid fnSel.down) fsp
                  (is_Some_proj_spec Hsome)
              cNormT
              iapply wsim_tau_tgt
              rw [HfspA]
              cNormT
              cNormT
              iapply wsim_choose_tgt
              iintro %callSpec
              cNormT
              cNormT
              iapply wsim_choose_tgt
              iintro %callArg
              cNormT
              iapply wsim_guarantee_tgt
              iintro PRE
              cNormT
              cNormT
              have HfindT :
                  PartialMap.get?
                    (sandbox_fnsemmap
                      (Mod.fnsems (APCAMod (Γ := Γ) (α := α) (β := β)
                        (τ := τ) sp_a sp_pure md)))
                    (fname.funid fnSel.down) =
                      some (some (pure_specbody (Γ := Γ) (α := α) (β := β)
                        sp_a msk (some fsp))) := by
                have Hdom :
                    fname.funid fnSel.down ∈ FinMapDom.dom (Mod.fnsems md) := by
                  exact find_body_dom_of_lookup (Hlookup := Hlookup)
                rw [cStart_sandbox_lookup_fnsems_r_2]
                · exact find_body_eq_sandbox_lookup (Hlookup := Hlookup)
                · exact WFT
                · exact Hdom
              iapply (wsim_inline_tgt
                (f_t := pure_specbody (Γ := Γ) (α := α) (β := β)
                  sp_a msk (some fsp))
                (FIND := HfindT))
              unfold pure_specbody SB.sandbox_body SModTr.trans_fnsem SModTr.HoareFun
              cNormT
              cNormT
              iapply wsim_take_tgt
              iexists callSpec
              cNormT
              cNormT
              iapply wsim_take_tgt
              iexists (apcOrdAny callOrd.down)
              letI : CMaskPass msk
                  (subevent (E := agE.{g+1} «Σ»)
                    (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                    (agE.Assume (callSpec.Precond (apcOrdAny callOrd.down) callArg))) :=
                ⟨by
                  rw [Bool.or_eq_true]
                  exact Or.inl (Hassume _)⟩
              cNormT
              iapply wsim_assume_tgt
              isplitl [PRE]
              · iexact PRE
              ·
                have HAPCSpec :
                    PartialMap.get? sp_a.1 (fname.funid (fn_name APC.apc)) =
                      some (APCA.apc_spec («Σ» := «Σ») : fspec_rel «Σ») := by
                  apply APCInSpA.1
                  unfold APCA.sp
                  exact Iris.Std.lookup_singleton
                unfold pure_body cfunN
                simp only [apcOrdAny, Any.upcast_downcast, itreeS.bind_ret_l]
                cNormT
                cNormT
                iapply wsim_tau_tgt
                rw [HAPCSpec]
                cNormT
                cNormT
                iapply wsim_choose_tgt
                iintro %calleeSpec
                cNormT
                cNormT
                iapply wsim_choose_tgt
                iintro %calleeArg
                cNormT
                iapply wsim_guarantee_tgt
                iintro PRE2
                have Hrel := calleeSpec.related
                simp only [fspec_to_rel, idx_to_rel] at Hrel
                rcases Hrel with ⟨calleeOrd, HpreEq, HpostEq⟩
                ieval (rewrite [HpreEq]) in PRE2
                iunfold APCA.apc_spec, fspec_mk in PRE2
                icases PRE2 with ⟨%Hvarg2, %Harg2⟩
                have HcalleeOrd : calleeOrd.down = callOrd.down := by
                  have Hdown :=
                    congrArg (Any.downcast (T := APCOrd.{g})) Hvarg2.symm
                  simp [apcOrdAny, Any.upcast_downcast] at Hdown
                  exact Hdown
                letI : CMaskPass msk
                    (subevent (E := callE.{g+1})
                      (F := crisE.{g+1} «Σ») Any.t.{g+1}
                      (callE.Call (fn_name APC.apc) calleeArg)) :=
                  ⟨by
                    rw [Bool.or_eq_true]
                    exact Or.inl (Hcall calleeArg)⟩
                letI :
                    (P : iProp «Σ») →
                      CMaskPass msk
                        (subevent (E := agE.{g+1} «Σ»)
                          (F := crisE.{g+1} «Σ») EventUnit.{g+1} (agE.Assume P)) :=
                  fun P =>
                    ⟨by
                      rw [Bool.or_eq_true]
                      exact Or.inl (Hassume P)⟩
                cNormT
                cNormT
                let ftAPC : fbody.{g+1} «Σ» :=
                  SB.sandbox_body
                    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_a
                      (msk_scp APCI.scp msk_true,
                        (fsp_some (APCA.apc_spec («Σ» := «Σ»)),
                          cfunN (E := crisE.{g+1} «Σ») (fntyp APCOrd.{g} APCUnit.{g})
                            (APCA.apc_body (SpPure := sp_pure)))))
                have HfindAPC :
                    PartialMap.get?
                      (sandbox_fnsemmap
                        (Mod.fnsems (APCAMod (Γ := Γ) (α := α) (β := β)
                          (τ := τ) sp_a sp_pure md)))
                      (fname.funid (fn_name APC.apc)) = some (some ftAPC) := by
                  have HgetAPC :
                      PartialMap.get?
                        (Mod.fnsems
                          (APCA.t (Γ := Γ) (α := α) (β := β)
                            sp_pure sp_a))
                        (fname.funid (fn_name APC.apc)) =
                          some (some
                            (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_a
                              (msk_scp APCI.scp msk_true,
                                (fsp_some (APCA.apc_spec («Σ» := «Σ»)),
                                  cfunN (E := crisE.{g+1} «Σ»)
                                    (fntyp APCOrd.{g} APCUnit.{g})
                                    (APCA.apc_body (SpPure := sp_pure)))))) := by
                    unfold APCA.t SMod.to_mod Mod.fnsems SMod.fnsems APCA.smod
                      APCA.fnsems
                    rw [cStart_lookup_extTreeMap_map]
                    rw [Iris.Std.lookup_singleton]
                    rfl
                  have HdomAPC :
                      (fname.funid (fn_name APC.apc)) ∈
                        FinMapDom.dom
                          (Mod.fnsems (APCA.t (Γ := Γ) (α := α) (β := β)
                            sp_pure sp_a)) := by
                    change
                      (PartialMap.get?
                        (Mod.fnsems
                          (APCA.t (Γ := Γ) (α := α) (β := β) sp_pure sp_a))
                        (fname.funid (fn_name APC.apc))).isSome = true
                    rw [HgetAPC]
                    rfl
                  rw [cStart_sandbox_lookup_fnsems_l_2]
                  · rw [sandbox_fnsemmap_lookup, HgetAPC]
                    rfl
                  · exact WFT
                  · exact HdomAPC
                iapply wsim_inline_tgt (f_t := ftAPC)
                · exact HfindAPC
                dsimp only [ftAPC]
                unfold SB.sandbox_body SMod.fnsem_to_mod SModTr.trans_fnsem
                  SModTr.HoareFun fsp_some
                cNormT
                cNormT
                iapply wsim_take_tgt
                iexists (FSpec_mk (APCA.apc_spec.precond calleeOrd)
                  (APCA.apc_spec.postcond calleeOrd)
                  (fspec_to_rel_satisfy APCA.apc_spec calleeOrd))
                cNormT
                cNormT
                iapply wsim_take_tgt
                iexists (apcOrdAny callOrd.down)
                cNormT
                iapply wsim_assume_tgt
                isplitl []
                · iunfold APCA.apc_spec, fspec_mk
                  ipure_intro
                  constructor
                  · rw [HcalleeOrd]
                  · simpa [apcOrdAny] using Harg2
                · unfold APCA.apc_body
                  unfold APC
                  unfold cfunN
                  simp only [apcOrdAny, Any.upcast_downcast, itreeS.bind_ret_l]
                  cNormT
                  cNormT
                  iapply (wsim_bind_src_ret_ibot (srcRet := (PUnit.unit : PUnit.{1}))
                    (QQ := fun _ _ => IstFull md STATE))
                  isplitl
                  · cNormT
                    iapply wsim_choose_tgt
                    iintro %chosenWid
                    cNormT
                    iapply wsim_ret
                    iexact IST
                  · iintro %ret_src_choose %chosenWidRet ISTchoose
                    cNormT
                    iapply (wsim_bind_src_ret_ibot (srcRet := (PUnit.unit : PUnit.{1}))
                      (QQ := fun _ _ => IstFull md STATE))
                    isplitl
                    · cNormT
                      iapply wsim_reset
                      istop
                      exact IHdep callOrd.down HltDep chosenWidRet
                    · iintro %ret_src_dep %ret_tgt_dep ISTdep
                      cNormT
                      cNormT
                      iapply wsim_choose_tgt
                      iintro %retCall
                      cNormT
                      iapply wsim_guarantee_tgt
                      iintro APC_POST
                      cNormT
                      iapply wsim_tau_tgt
                      cNormT
                      cNormT
                      iapply wsim_take_tgt
                      iexists retCall
                      cNormT
                      iapply wsim_assume_tgt
                      isplitl [APC_POST]
                      · ieval (rewrite [HpostEq])
                        simp only [APCA.apc_spec, fspec_mk]
                        iexact APC_POST
                      · cNormT
                        cNormT
                        iapply wsim_choose_tgt
                        iintro %retAny
                        cNormT
                        iapply wsim_guarantee_tgt
                        iintro CALL_POST
                        cNormT
                        iapply wsim_tau_tgt
                        cNormT
                        cNormT
                        iapply wsim_take_tgt
                        iexists (Any.upcast (T := APCUnit.{g}) (ULift.up ()))
                        cNormT
                        iapply wsim_assume_tgt
                        isplitl [CALL_POST]
                        · iexact CALL_POST
                        · cNormT
                          iapply wsim_reset
                          istop
                          exact IHwid widNext.down widLt.down.down
      · cNormS
        cNormT
        iapply wsim_choose_tgt
        iintro %retAny
        iapply wsim_choose_src
        iexists retAny
        cNormS
        iapply wsim_choose_src
        iexists retAny
        cNormS
        iapply wsim_guarantee_src
        isplitl []
        · iunfold APCA.apc_spec, fspec_mk
          ipure_intro
          trivial
        · cNormS
          cNormT
          iapply wsim_guarantee_tgt
          iintro TGT_POST
          cNormT
          iapply wsim_ret
          iunfold ist_with_eq
          isplit
          · ipure_intro
            rfl
          · iexact R

@[rocq_alias APCAC.sim]
theorem sim
    (APCInSpA : APCA.sp («Σ» := «Σ») ⊆ sp_a)
    (PureInSpA : sp_pure ⊆ sp_a)
    (PureIsPure :
      ∀ fn fsp,
        PartialMap.get? sp_pure.1 (fname.funid fn) = some fsp →
          ∃ msk : emask.{g+1} «Σ»,
            find_body md fn =
              some (some (pure_specbody (Γ := Γ) (α := α) (β := β)
                sp_a msk (some fsp))) ∧
            (∀ arg : Any.t.{g+1},
              msk _ (subevent (E := callE.{g+1})
                (F := crisE.{g+1} «Σ») Any.t.{g+1}
                (callE.Call (fn_name APC.apc.{g}) arg)) = true) ∧
            (∀ X : Type (g+2),
              msk _ (subevent (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ») X (coreE.Take X)) = true) ∧
            (∀ X : Type (g+2),
              msk _ (subevent (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ») X (coreE.Choose X)) = true) ∧
            (∀ P : iProp «Σ»,
              msk _ (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume P)) = true) ∧
            (∀ P : iProp «Σ»,
              msk _ (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee P)) = true)) :
    APCC.init_cond («Σ» := «Σ») ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (α := α) (β := β) contextuality.open
        (APCCMod (τ := τ) sp_c md) (APCAMod (τ := τ) sp_a sp_pure md) := by
  letI : concGS «Σ» := crisG_conc (Γ := Γ) (α := α) (β := β) (τ := τ)
  iintro _
  iapply (ISim_reflR contextuality.open
    (APCC.t (Γ := Γ) (α := α) (β := β) sp_c)
    (APCA.t (Γ := Γ) (α := α) (β := β) sp_pure sp_a) md Ist)
  · iintro %STATE
    iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      change List.Subperm APCI.scp APCI.scp
      exact List.Subperm.refl _
    · iintro SRC TGT
      iunfold Ist
      ipure_intro
      trivial
  · iintro %STATE
    iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · exact APCC_fnsems_all_some (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp_c
      · intro fn Hfn
        rw [APCC_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) sp_c] at Hfn
        rw [APCA_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) sp_a sp_pure]
        exact Hfn
    · iintro %fn %Hfn
      rw [APCC_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) sp_c] at Hfn
      subst fn
      iapply (simF_apc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (sp_c := sp_c) (sp_a := sp_a) (sp_pure := sp_pure)
        (md := md) APCInSpA PureInSpA PureIsPure)

@[rocq_alias APCAC.ctxr]
theorem ctxr
    (APCInSpA : APCA.sp («Σ» := «Σ») ⊆ sp_a)
    (PureInSpA : sp_pure ⊆ sp_a)
    (PureIsPure :
      ∀ fn fsp,
        PartialMap.get? sp_pure.1 (fname.funid fn) = some fsp →
          ∃ msk : emask.{g+1} «Σ»,
            find_body md fn =
              some (some (pure_specbody (Γ := Γ) (α := α) (β := β)
                sp_a msk (some fsp))) ∧
            (∀ arg : Any.t.{g+1},
              msk _ (subevent (E := callE.{g+1})
                (F := crisE.{g+1} «Σ») Any.t.{g+1}
                (callE.Call (fn_name APC.apc.{g}) arg)) = true) ∧
            (∀ X : Type (g+2),
              msk _ (subevent (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ») X (coreE.Take X)) = true) ∧
            (∀ X : Type (g+2),
              msk _ (subevent (E := coreE.{g+1})
                (F := crisE.{g+1} «Σ») X (coreE.Choose X)) = true) ∧
            (∀ P : iProp «Σ»,
              msk _ (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Assume P)) = true) ∧
            (∀ P : iProp «Σ»,
              msk _ (subevent (E := agE.{g+1} «Σ»)
                (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                (agE.Guarantee P)) = true)) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (APCAMod (τ := τ) sp_a sp_pure md) (APCCMod (τ := τ) sp_c md) := by
  letI : concGS «Σ» := crisG_conc (Γ := Γ) (α := α) (β := β) (τ := τ)
  iapply (main_adequacy (τ := τ) (APCAMod (τ := τ) sp_a sp_pure md)
    (APCCMod (τ := τ) sp_c md))
  iapply (sim (sp_c := sp_c) (sp_a := sp_a) (sp_pure := sp_pure)
    (md := md) APCInSpA PureInSpA PureIsPure)
  iunfold APCC.init_cond
  iemp_intro

end APCAC

end
end CRIS
