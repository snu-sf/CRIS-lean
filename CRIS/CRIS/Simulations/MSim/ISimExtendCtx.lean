/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Common.StatePredicate
public import CRIS.Modules.Mod
public import CRIS.Simulations.MSim.MSim
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.ISim
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Extending the ambient context of Iris simulations

Lean port of `theories/simulations/msim/ISimExtendCtx.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section ISIM_EXTEND_CTX_AUX

universe g rs rt

variable {«Σ» : GRA.{g+1}}
variable [stateGS «Σ»]

private theorem sandbox_fnsemmap_lookup_dom_extend_ctx
    {m : Mod.t.{g} «Σ»} {fn : fname} {v : Option (fbody.{g} «Σ»)}
    (LOOK : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems m)) fn = some v) :
    fn ∈ FinMapDom.dom (Mod.fnsems m) := by
  change (PartialMap.get? (Mod.fnsems m) fn).isSome = true
  rw [sandbox_fnsemmap_lookup] at LOOK
  cases H : PartialMap.get? (Mod.fnsems m) fn with
  | none => simp [H] at LOOK
  | some v => rfl

private theorem sandbox_fnsemmap_map_Forall_add_l
    (K C : Mod.t.{g} «Σ») (WF : Mod.wf (K ★ C))
    (NOD : FinMap.map_Forall
      (fun _ (v : Option (fbody.{g} «Σ»)) => v.isSome = true)
      (sandbox_fnsemmap (Mod.fnsems (K ★ C)))) :
    FinMap.map_Forall
      (fun _ (v : Option (fbody.{g} «Σ»)) => v.isSome = true)
      (sandbox_fnsemmap (Mod.fnsems K)) := by
  intro fn v LOOK
  apply NOD fn v
  rw [sandbox_fnsemmap_lookup,
    lookup_fnsems_l_2 K C fn WF
      (sandbox_fnsemmap_lookup_dom_extend_ctx LOOK)]
  simpa only [sandbox_fnsemmap_lookup] using LOOK

private theorem sandbox_fnsemmap_lookup_add_l_extend_ctx
    (K C : Mod.t.{g} «Σ») (WF : Mod.wf (K ★ C))
    {fn : fname} {f : fbody.{g} «Σ»}
    (LOOK : PartialMap.get? (sandbox_fnsemmap (Mod.fnsems K)) fn =
      some (some f)) :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems (K ★ C))) fn =
      some (some f) := by
  rw [sandbox_fnsemmap_lookup,
    lookup_fnsems_l_2 K C fn WF
      (sandbox_fnsemmap_lookup_dom_extend_ctx LOOK)]
  simpa only [sandbox_fnsemmap_lookup] using LOOK

@[rocq_alias msim_extend_ctx]
private theorem msim_extend_ctx
    (contextual : contextuality) (Ks Kt Cs Ct : Mod.t.{g} «Σ»)
    (Ist : iProp «Σ») {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt) (ps pt : Bool)
    (itr_src : itree (crisE.{g} «Σ») Rs)
    (itr_tgt : itree (crisE.{g} «Σ») Rt) (fmr : GRAUR «Σ») :
    Mod.wf (Ks ★ Cs) →
    Mod.wf (Kt ★ Ct) →
    msim (ctx := contextuality.open)
      (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt))
      (Ist := Ist) RR ps pt itr_src itr_tgt fmr →
    msim (ctx := contextual)
      (fl_src := sandbox_fnsemmap (Mod.fnsems (Ks ★ Cs)))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems (Kt ★ Ct)))
      (Ist := Ist) RR ps pt itr_src itr_tgt fmr := by
  classical
  intro WFS WFT SIM
  let gf_old : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    fun r Rs Rt RR => _msim (ctx := contextuality.open)
      (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt)) (Ist := Ist) r RR
  let gf_new : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    fun r Rs Rt RR => _msim (ctx := contextual)
      (fl_src := sandbox_fnsemmap (Mod.fnsems (Ks ★ Cs)))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems (Kt ★ Ct))) (Ist := Ist) r RR
  let l : msim_rel.{g,rs,rt} «Σ» :=
    fun Rs Rt RR ps pt itr_src itr_tgt fmr =>
      paco8 gf_old Bot8 Rs Rt RR ps pt itr_src itr_tgt fmr
  refine paco8_acc gf_new l Bot8 ?_ Rs Rt RR ps pt itr_src itr_tgt fmr SIM
  intro rr _ CIH Rs Rt RR ps pt itr_src itr_tgt fmr SIM
  have STEP :
      gf_old (upaco8 gf_old Bot8) Rs Rt RR ps pt itr_src itr_tgt fmr :=
    paco8_unfold gf_old
      (_msim_mon (ctx := contextuality.open)
        (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
        (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt)) (Ist := Ist))
      Bot8 Rs Rt RR ps pt itr_src itr_tgt fmr SIM
  let NEXT : msim_type.{g,rs,rt} «Σ» Rs Rt :=
    fun ps pt itr_src itr_tgt fmr =>
      gf_new (upaco8 gf_new rr) Rs Rt RR ps pt itr_src itr_tgt fmr
  apply paco8_fold
  refine _msim_tarski (ctx := contextuality.open)
    (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
    (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt))
    (Ist := Ist) (upaco8 gf_old Bot8) RR NEXT ?_
    ps pt itr_src itr_tgt fmr STEP
  intro ps0 pt0 itr_src0 itr_tgt0 fmr0 IN
  apply _msim_intro_hsupd (ctx := contextual)
    (fl_src := sandbox_fnsemmap (Mod.fnsems (Ks ★ Cs)))
    (fl_tgt := sandbox_fnsemmap (Mod.fnsems (Kt ★ Ct)))
    (Ist := Ist) (upaco8 gf_new rr) RR
  intro NODFS NODFT WF
  have NODFS' := sandbox_fnsemmap_map_Forall_add_l Ks Cs WFS NODFS
  have NODFT' := sandbox_fnsemmap_map_Forall_add_l Kt Ct WFT NODFT
  rcases IN NODFS' NODFT' WF with ⟨fmr1, STEP, UPD⟩
  refine ⟨fmr1, ?_, UPD⟩
  cases STEP with
  | msim_ret MSIM_RET ps0 pt0 fmr1 v_src v_tgt «RET» =>
      exact _msim'.msim_ret MSIM_RET ps0 pt0 fmr1 v_src v_tgt «RET»
  | msim_call MSIM_CALL ps0 pt0 fmr1 fn varg k_src k_tgt FR INV K =>
      exact _msim'.msim_call MSIM_CALL ps0 pt0 fmr1 fn varg
        k_src k_tgt FR INV K
  | msim_io MSIM_IO ps0 pt0 fmr1 I O fn varg k_src k_tgt K =>
      exact _msim'.msim_io MSIM_IO ps0 pt0 fmr1 I O fn varg
        k_src k_tgt K
  | msim_inline_src MSIM_INLINE_SRC ps0 pt0 fmr1 fn f varg k_src itr_tgt FUN K =>
      exact _msim'.msim_inline_src MSIM_INLINE_SRC ps0 pt0 fmr1 fn f varg
        k_src itr_tgt0
        (sandbox_fnsemmap_lookup_add_l_extend_ctx Ks Cs WFS FUN) K
  | msim_inline_tgt MSIM_INLINE_TGT ps0 pt0 fmr1 fn f varg itr_src k_tgt FUN K =>
      exact _msim'.msim_inline_tgt MSIM_INLINE_TGT ps0 pt0 fmr1 fn f varg
        itr_src0 k_tgt
        (sandbox_fnsemmap_lookup_add_l_extend_ctx Kt Ct WFT FUN) K
  | msim_tau_src MSIM_TAU_SRC ps0 pt0 fmr1 itr_src itr_tgt K =>
      exact _msim'.msim_tau_src MSIM_TAU_SRC ps0 pt0 fmr1
        itr_src itr_tgt0 K
  | msim_tau_tgt MSIM_TAU_TGT ps0 pt0 fmr1 itr_src itr_tgt K =>
      exact _msim'.msim_tau_tgt MSIM_TAU_TGT ps0 pt0 fmr1
        itr_src0 itr_tgt K
  | msim_choose_src MSIM_CHOOSE_SRC ps0 pt0 fmr1 X x k_src itr_tgt K =>
      exact _msim'.msim_choose_src MSIM_CHOOSE_SRC ps0 pt0 fmr1 X x
        k_src itr_tgt0 K
  | msim_choose_tgt MSIM_CHOOSE_TGT ps0 pt0 fmr1 X itr_src k_tgt K =>
      exact _msim'.msim_choose_tgt MSIM_CHOOSE_TGT ps0 pt0 fmr1 X
        itr_src0 k_tgt K
  | msim_take_src MSIM_TAKE_SRC ps0 pt0 fmr1 X k_src itr_tgt K =>
      exact _msim'.msim_take_src MSIM_TAKE_SRC ps0 pt0 fmr1 X
        k_src itr_tgt0 K
  | msim_take_tgt MSIM_TAKE_TGT ps0 pt0 fmr1 X x itr_src k_tgt K =>
      exact _msim'.msim_take_tgt MSIM_TAKE_TGT ps0 pt0 fmr1 X x
        itr_src0 k_tgt K
  | msim_sput_src MSIM_SPUT_SRC ps0 pt0 fmr1 FMR k_src itr_tgt k v v' CUR K =>
      exact _msim'.msim_sput_src MSIM_SPUT_SRC ps0 pt0 fmr1 FMR
        k_src itr_tgt0 k v v' CUR K
  | msim_sput_tgt MSIM_SPUT_TGT ps0 pt0 fmr1 FMR itr_src k_tgt k v v' CUR K =>
      exact _msim'.msim_sput_tgt MSIM_SPUT_TGT ps0 pt0 fmr1 FMR
        itr_src0 k_tgt k v v' CUR K
  | msim_sget_src MSIM_SGET_SRC ps0 pt0 fmr1 FMR k_src itr_tgt k v CUR K =>
      exact _msim'.msim_sget_src MSIM_SGET_SRC ps0 pt0 fmr1 FMR
        k_src itr_tgt0 k v CUR K
  | msim_sget_tgt MSIM_SGET_TGT ps0 pt0 fmr1 FMR itr_src k_tgt k v CUR K =>
      exact _msim'.msim_sget_tgt MSIM_SGET_TGT ps0 pt0 fmr1 FMR
        itr_src0 k_tgt k v CUR K
  | msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps0 pt0 fmr1 FMR k_src itr_tgt k v' CUR K =>
      exact _msim'.msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps0 pt0 fmr1 FMR
        k_src itr_tgt0 k v' CUR K
  | msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps0 pt0 fmr1 FMR itr_src k_tgt k v' CUR K =>
      exact _msim'.msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps0 pt0 fmr1 FMR
        itr_src0 k_tgt k v' CUR K
  | msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps0 pt0 fmr1 FMR k_src itr_tgt k CUR K =>
      exact _msim'.msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps0 pt0 fmr1 FMR
        k_src itr_tgt0 k CUR K
  | msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps0 pt0 fmr1 FMR itr_src k_tgt k CUR K =>
      exact _msim'.msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps0 pt0 fmr1 FMR
        itr_src0 k_tgt k CUR K
  | msim_assume_src MSIM_ASSUME_SRC ps0 pt0 fmr1 iP k_src itr_tgt FMR CUR K =>
      exact _msim'.msim_assume_src MSIM_ASSUME_SRC ps0 pt0 fmr1 iP
        k_src itr_tgt0 FMR CUR K
  | msim_assume_tgt MSIM_ASSUME_TGT ps0 pt0 fmr1 iP itr_src k_tgt FMR CUR K =>
      exact _msim'.msim_assume_tgt MSIM_ASSUME_TGT ps0 pt0 fmr1 iP
        itr_src0 k_tgt FMR CUR K
  | msim_assume_res_src MSIM_ASSUME_RES_SRC ps0 pt0 fmr1 r k_src itr_tgt FMR CUR K =>
      exact _msim'.msim_assume_res_src MSIM_ASSUME_RES_SRC ps0 pt0 fmr1 r
        k_src itr_tgt0 FMR CUR K
  | msim_assume_res_tgt MSIM_ASSUME_RES_TGT ps0 pt0 fmr1 r itr_src k_tgt FMR CUR K =>
      exact _msim'.msim_assume_res_tgt MSIM_ASSUME_RES_TGT ps0 pt0 fmr1 r
        itr_src0 k_tgt FMR CUR K
  | msim_guarantee_src MSIM_GUARANTEE_SRC ps0 pt0 fmr1 iP k_src itr_tgt FMR CUR K =>
      exact _msim'.msim_guarantee_src MSIM_GUARANTEE_SRC ps0 pt0 fmr1 iP
        k_src itr_tgt0 FMR CUR K
  | msim_guarantee_tgt MSIM_GUARANTEE_TGT ps0 pt0 fmr1 iP itr_src k_tgt FMR CUR K =>
      exact _msim'.msim_guarantee_tgt MSIM_GUARANTEE_TGT ps0 pt0 fmr1 iP
        itr_src0 k_tgt FMR CUR K
  | msim_spawn MSIM_SPAWN ps0 pt0 fmr1 fn arg k_src k_tgt K =>
      exact _msim'.msim_spawn MSIM_SPAWN ps0 pt0 fmr1 fn arg
        k_src k_tgt K
  | msim_yield MSIM_YIELD ps0 pt0 fmr1 tid k_src k_tgt FR INV K =>
      exact _msim'.msim_yield MSIM_YIELD ps0 pt0 fmr1 tid
        k_src k_tgt FR INV K
  | msim_gettid MSIM_GETTID ps0 pt0 fmr1 k_src k_tgt K =>
      exact _msim'.msim_gettid MSIM_GETTID ps0 pt0 fmr1 k_src k_tgt K
  | msim_call_none MSIM_CALL_NONE ps0 pt0 fmr1 fn varg k_src itr_tgt CLOSED FUN =>
      cases CLOSED
  | msim_spawn_none MSIM_SPAWN_NONE ps0 pt0 fmr1 fn varg k_src itr_tgt CLOSED FUN =>
      cases CLOSED
  | msim_progress MSIM_PROGRESS itr_src itr_tgt fmr1 SIM =>
      apply _msim'.msim_progress MSIM_PROGRESS itr_src0 itr_tgt0 fmr1
      cases SIM with
      | inl SIM => exact Or.inr (CIH Rs Rt RR false false itr_src0 itr_tgt0 fmr1 SIM)
      | inr BOT => exact False.elim BOT

@[rocq_alias isim_extend_ctx]
private theorem isim_extend_ctx
    (contextual : contextuality) (Ks Kt Cs Ct : Mod.t.{g} «Σ»)
    (Ist : iProp «Σ») {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt) (ps pt : Bool)
    (itr_src : itree (crisE.{g} «Σ») Rs)
    (itr_tgt : itree (crisE.{g} «Σ») Rt) :
    Mod.wf (Ks ★ Cs) →
    Mod.wf (Kt ★ Ct) →
    isim (ctx := contextuality.open)
      (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt))
      (Ist := Ist) (ibot («Σ» := «Σ»)) RR ps pt itr_src itr_tgt ⊢
    isim (ctx := contextual)
      (fl_src := sandbox_fnsemmap (Mod.fnsems (Ks ★ Cs)))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems (Kt ★ Ct)))
      (Ist := Ist) (ibot («Σ» := «Σ»)) RR ps pt itr_src itr_tgt := by
  intro WFS WFT
  apply entails_pointwise
  intro fmr WF SIM
  let gf_old : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    fun r Rs Rt RR => _msim (ctx := contextuality.open)
      (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt)) (Ist := Ist) r RR
  let gf_new : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    fun r Rs Rt RR => _msim (ctx := contextual)
      (fl_src := sandbox_fnsemmap (Mod.fnsems (Ks ★ Cs)))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems (Kt ★ Ct))) (Ist := Ist) r RR
  have SIMbot :
      gpaco8 gf_old (cpn8 gf_old) Bot8 Bot8
        Rs Rt RR ps pt itr_src itr_tgt fmr :=
    isim_init (ctx := contextuality.open)
      (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt))
      (Ist := Ist) (grel := ibot («Σ» := «Σ»)) (grel' := Bot8)
      (ps := ps) (pt := pt) (RR := RR) (sti_src := itr_src)
      (sti_tgt := itr_tgt)
      (iP := isim (ctx := contextuality.open)
        (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
        (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt))
        (Ist := Ist) (ibot («Σ» := «Σ»)) RR ps pt itr_src itr_tgt)
      (fmr := fmr) .rfl SIM (iunlift_ibot («Σ» := «Σ»))
  have SIMmsim :
      msim (ctx := contextuality.open)
        (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
        (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt))
        (Ist := Ist) RR ps pt itr_src itr_tgt fmr :=
    gpaco8_init gf_old (cpn8 gf_old)
      (_msim_mon (ctx := contextuality.open)
        (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
        (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt)) (Ist := Ist))
      (cpn8_wcompat gf_old
        (_msim_mon (ctx := contextuality.open)
          (fl_src := sandbox_fnsemmap (Mod.fnsems Ks))
          (fl_tgt := sandbox_fnsemmap (Mod.fnsems Kt)) (Ist := Ist)))
      Rs Rt RR ps pt itr_src itr_tgt fmr SIMbot
  have SIM' :
      msim (ctx := contextual)
        (fl_src := sandbox_fnsemmap (Mod.fnsems (Ks ★ Cs)))
        (fl_tgt := sandbox_fnsemmap (Mod.fnsems (Kt ★ Ct)))
        (Ist := Ist) RR ps pt itr_src itr_tgt fmr :=
    msim_extend_ctx contextual Ks Kt Cs Ct Ist RR ps pt
      itr_src itr_tgt fmr WFS WFT SIMmsim
  have SIMseed :
      paco8 gf_new (iunlift (ibot.{g,rs,rt} («Σ» := «Σ»)))
        Rs Rt RR ps pt itr_src itr_tgt fmr :=
    paco8_mon gf_new Rs Rt RR ps pt itr_src itr_tgt fmr
      Bot8 (iunlift (ibot.{g,rs,rt} («Σ» := «Σ»))) SIM'
      (fun _ _ _ _ _ _ _ _ h => False.elim h)
  exact isim_final (ctx := contextual)
      (fl_src := sandbox_fnsemmap (Mod.fnsems (Ks ★ Cs)))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems (Kt ★ Ct)))
      (Ist := Ist) (grel := ibot («Σ» := «Σ»)) (ps := ps) (pt := pt)
      (RR := RR) (sti_src := itr_src) (sti_tgt := itr_tgt) (fmr := fmr)
      (gpaco8_final gf_new (cpn8 gf_new)
        (_msim_mon (ctx := contextual)
          (fl_src := sandbox_fnsemmap (Mod.fnsems (Ks ★ Cs)))
          (fl_tgt := sandbox_fnsemmap (Mod.fnsems (Kt ★ Ct))) (Ist := Ist))
        Bot8 (iunlift (ibot.{g,rs,rt} («Σ» := «Σ»)))
        Rs Rt RR ps pt itr_src itr_tgt fmr (Or.inr SIMseed))

end ISIM_EXTEND_CTX_AUX

section ISIM_FSEM_EXTEND_CTX

universe g

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]

@[rocq_alias isim_fsem_extend_ctx]
private theorem isim_fsem_extend_ctx
    (contextual : contextuality) (Ks Kt Cs Ct : Mod.t.{g} «Σ»)
    (Ist : iProp «Σ») (fs ft : fbody.{g} «Σ») :
    Mod.wf (Ks ★ Cs) →
    Mod.wf (Kt ★ Ct) →
    isim_fsem (Γ := Γ) (α := α) (β := β)
      (sandbox_fnsemmap (Mod.fnsems Ks))
      (sandbox_fnsemmap (Mod.fnsems Kt)) Ist contextuality.open fs ft ⊢
    isim_fsem (Γ := Γ) (α := α) (β := β)
      (sandbox_fnsemmap (Mod.fnsems (Ks ★ Cs)))
      (sandbox_fnsemmap (Mod.fnsems (Kt ★ Ct))) Ist contextual fs ft := by
  intro WFS WFT
  iintro SIM
  iunfold isim_fsem in SIM
  icases SIM with #SIM
  iunfold isim_fsem
  iintro !# %arg IST WINV
  iapply (isim_extend_ctx contextual Ks Kt Cs Ct Ist
    (ist_with_eq Ist) false false (fs arg) (ft arg) WFS WFT)
  iapply SIM $$ %arg IST WINV

end ISIM_FSEM_EXTEND_CTX

section ISIM_EXTEND_CTX

universe g

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]

/-- Transport open function simulations to larger ambient modules. `DOM`
ensures that extension does not introduce a new selected source function whose
previous `sim_fun` obligation was vacuous. -/
@[rocq_alias ISim_sim_funs_extend_ctx]
theorem ISim_sim_funs_extend_ctx
    (contextual : contextuality) (Ks Kt Cs Ct : Mod.t.{g} «Σ»)
    (Ist : stateGS «Σ» → iProp «Σ») (Ms Mt : Mod.t.{g} «Σ»)
    (DOM : ∀ fn, fn ∈ FinMapDom.dom (Mod.fnsems Ms) →
      fn ∈ FinMapDom.dom (Mod.fnsems Ks)) :
    ISim.sim_funs (Γ := Γ) (α := α) (β := β)
      contextuality.open Ks Kt Ist Ms Mt ⊢
    ISim.sim_funs (Γ := Γ) (α := α) (β := β)
      contextual (Ks ★ Cs) (Kt ★ Ct) Ist Ms Mt := by
  iintro SIM
  iunfold ISim.sim_funs in SIM
  iunfold ISim.sim_funs
  iintro %WFMT
  ispecialize SIM $$ [#]
  · ipure_intro
    exact WFMT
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
    have WFKS : Mod.wf Ks := (Mod.add_wf_inv Ks Cs WFS).1
    have WFKT : Mod.wf Kt := (Mod.add_wf_inv Kt Ct WFT).1
    ispecialize SIM $$ %STATE
    ispecialize SIM $$ [#]
    · ipure_intro
      exact WFKS
    ispecialize SIM $$ [#]
    · ipure_intro
      exact WFKT
    ispecialize SIM $$ %fs
    ispecialize SIM $$ [#]
    · ipure_intro
      rw [sandbox_fnsemmap_lookup] at LOOK ⊢
      rw [lookup_fnsems_l_2 Ks Cs fn WFS (DOM fn IN)] at LOOK
      exact LOOK
    icases SIM with ⟨%ft, ⟨%LOOKT, FSIM⟩⟩
    iexists ft
    isplitl []
    · ipure_intro
      exact sandbox_fnsemmap_lookup_add_l_extend_ctx Kt Ct WFT LOOKT
    · iapply (isim_fsem_extend_ctx (Γ := Γ) (α := α) (β := β)
        contextual Ks Kt Cs Ct (Ist STATE) fs ft WFS WFT)
      iexact FSIM

end ISIM_EXTEND_CTX

end CRIS
