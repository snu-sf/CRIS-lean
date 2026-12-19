/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.SingleCoin.SingleCoinI
public import CRIS.Examples.Sequential.SingleCoin.SingleCoinP
public import CRIS.Library.Prophecy.ProphecyI
public import CRIS.Filter.CallFilter
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Single-coin concrete-to-prophecy proof

Lean port of `sequential/single_coin/SingleCoinIPproof.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace SingleCoinIP

universe g r s

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

variable (mn : String)

local instance (priority := default + 20) cMaskPass_singleCoinP_v_coins_sget :
    CMaskPass (msk_real (msk_scp SingleCoinP.scopes msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SingleCoinP.v_coins)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq,
      SingleCoinP.scopes, SingleCoinP.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 30) cMaskPass_singleCoinP_mask_v_coins_sget :
    CMaskPass (SingleCoinP.mask («Σ» := «Σ»))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SingleCoinP.v_coins)) where
  eq := by
    classical
    simp [SingleCoinP.mask, msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq,
      SingleCoinP.scopes, SingleCoinP.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 30) cMaskPass_singleCoinP_mask_v_coins_sput
    (v : Any.t.{g+1}) :
    CMaskPass (SingleCoinP.mask («Σ» := «Σ»))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SingleCoinP.v_coins v)) where
  eq := by
    classical
    simp [SingleCoinP.mask, msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq,
      SingleCoinP.scopes, SingleCoinP.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 30) cMaskPass_singleCoinP_mask_call
    {X : Type (g+2)} (ev : callE.{g+1} X) :
    CMaskPass (SingleCoinP.mask («Σ» := «Σ»))
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ») X ev) where
  eq := by
    cases ev <;>
      simp [SingleCoinP.mask, msk_real, msk_scp, msk_true, SB.msk_default,
        subevent_call_cris_eq]

local instance (priority := default + 20) cMaskPass_singleCoinP_v_coins_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_real (msk_scp SingleCoinP.scopes msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SingleCoinP.v_coins v)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq,
      SingleCoinP.scopes, SingleCoinP.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_singleCoinI_v_coins_sget :
    CMaskPass (CFilter.msk_filter_out (Prophecy.exports mn)
        (msk_real (msk_scp SingleCoinI.scopes msk_true)))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SingleCoinI.v_coins)) where
  eq := by
    classical
    simp [CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
      subevent_pg_cris_eq, SingleCoinI.scopes, SingleCoinI.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 30) cMaskPass_singleCoinI_filter_mask_v_coins_sget :
    CMaskPass (CFilter.msk_filter_out (Prophecy.exports mn)
        (SingleCoinI.mask («Σ» := «Σ»)))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SingleCoinI.v_coins)) where
  eq := by
    classical
    simp [CFilter.msk_filter_out, SingleCoinI.mask, msk_real, msk_scp,
      SB.msk_default, subevent_pg_cris_eq, SingleCoinI.scopes, SingleCoinI.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 30) cMaskPass_singleCoinI_filter_mask_v_coins_sput
    (v : Any.t.{g+1}) :
    CMaskPass (CFilter.msk_filter_out (Prophecy.exports mn)
        (SingleCoinI.mask («Σ» := «Σ»)))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SingleCoinI.v_coins v)) where
  eq := by
    classical
    simp [CFilter.msk_filter_out, SingleCoinI.mask, msk_real, msk_scp,
      SB.msk_default, subevent_pg_cris_eq, SingleCoinI.scopes, SingleCoinI.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_singleCoinI_v_coins_sput
    (v : Any.t.{g+1}) :
    CMaskPass (CFilter.msk_filter_out (Prophecy.exports mn)
        (msk_real (msk_scp SingleCoinI.scopes msk_true)))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SingleCoinI.v_coins v)) where
  eq := by
    classical
    simp [CFilter.msk_filter_out, msk_real, msk_scp, SB.msk_default,
      subevent_pg_cris_eq, SingleCoinI.scopes, SingleCoinI.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 10) cProgNormS_bind_msim_sget_src
    {R : Type r} {S : Type s}
    (k : key) (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormS (ITree.bind (msim_sget_src k ktr) h)
      (msim_sget_src k (fun v => ITree.bind (ktr v) h)) where
  eq := by
    unfold msim_sget_src
    rw [itreeS.bind_bind]

local instance (priority := default + 10) cProgNormT_bind_msim_sget_tgt
    {R : Type r} {S : Type s}
    (k : key) (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormT (ITree.bind (msim_sget_tgt k ktr) h)
      (msim_sget_tgt k (fun v => ITree.bind (ktr v) h)) where
  eq := by
    unfold msim_sget_tgt
    rw [itreeS.bind_bind]

local instance (priority := default + 10) cProgNormS_bind_msim_sput_src
    {R : Type r} {S : Type s}
    (k : key) (v : Any.t.{g+1})
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormS (ITree.bind (msim_sput_src k v ktr) h)
      (msim_sput_src k v (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_sput_src
    rw [itreeS.bind_bind]

local instance (priority := default + 10) cProgNormT_bind_msim_sput_tgt
    {R : Type r} {S : Type s}
    (k : key) (v : Any.t.{g+1})
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormT (ITree.bind (msim_sput_tgt k v ktr) h)
      (msim_sput_tgt k v (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_sput_tgt
    rw [itreeS.bind_bind]

@[rocq_alias SingleCoinIP.MA]
abbrev MA : Mod.t.{g+1} «Σ» :=
  SingleCoinP.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
    ProphecyI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn

@[rocq_alias SingleCoinIP.MI]
abbrev MI : Mod.t.{g+1} «Σ» :=
  CFilter.filter (Prophecy.exports mn)
      (SingleCoinI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ★
    ProphecyI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn

@[rocq_alias SingleCoinIP.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ l : List (Option SingleCoinBool.{g+1}),
    (SingleCoinP.v_coins ↦src (((l)↑) : Any.t.{g+1})) ∗
      (SingleCoinI.v_coins ↦tgt (((l)↑) : Any.t.{g+1})))

@[instance_reducible, rocq_alias SingleCoinIP.IstFull]
def IstFull (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(Ist («Σ» := «Σ») STATE ∗
    IstEq (STATE := STATE) (ProphecyI.t (Γ := Γ) (α := α) (β := β) mn))

private theorem smod_sandbox_lookup_of_fnsems
    (sp : specmap.{g+1} «Σ») (sm : SMod.t.{g+1} «Σ») {fno : fname}
    {x : fnsem_type.{g+1} «Σ»}
    (h : PartialMap.get? (SMod.fnsems sm) fno = some (some x)) :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp sm))) fno =
        some (SB.sandbox_body (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) sp x)) := by
  rw [sandbox_fnsemmap_lookup]
  simp only [SMod.to_mod, Mod.fnsems, SMod.fnsems, cStart_lookup_extTreeMap_map]
  unfold SMod.fnsems at h
  rw [h]
  rfl

private theorem prophecyI_resolve_raw_lookup (mn : String) :
    PartialMap.get? (SMod.fnsems (ProphecyI.Mod («Σ» := «Σ») mn))
        (fname.funid (fn_name (Prophecy.resolve.{g} mn))) =
      some (some (ProphecyI.mask («Σ» := «Σ»),
        (none, ProphecyI.«new» («Σ» := «Σ»)))) := by
  unfold ProphecyI.Mod ProphecyI.fnsems
  have hneNew :
      fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
        fname.funid (fn_name (Prophecy.resolve.{g} mn)) := by
    intro h
    injection h with hfn
    simp [fn_name, fnsig, Prophecy.«new», Prophecy.resolve] at hfn
  rw [Iris.Std.lookup_insert_ne hneNew]
  rw [Iris.Std.lookup_insert]

private abbrev newBodyS : fbody.{g+1} «Σ» :=
  SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinP.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.«new».{g}) (SingleCoinP.«new» mn))))

private abbrev newBodyT : fbody.{g+1} «Σ» :=
  SB.sandbox_body
    (CFilter.filter_fnsem (Prophecy.exports mn)
      (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (SingleCoinI.mask («Σ» := «Σ»),
          (none, cfunU (E := crisE.{g+1} «Σ»)
            (fn_type SingleCoinHdr.«new».{g}) SingleCoinI.«new»))))

private abbrev readBodyS : fbody.{g+1} «Σ» :=
  SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinP.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.read.{g}) (SingleCoinP.read mn))))

private abbrev readBodyT : fbody.{g+1} «Σ» :=
  SB.sandbox_body
    (CFilter.filter_fnsem (Prophecy.exports mn)
      (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (SingleCoinI.mask («Σ» := «Σ»),
          (none, cfunU (E := crisE.{g+1} «Σ»)
            (fn_type SingleCoinHdr.read.{g}) SingleCoinI.read))))

private theorem prophecyI_lookup_new_coin_none :
    PartialMap.get? (SMod.fnsems (ProphecyI.Mod («Σ» := «Σ») mn))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) = none := by
  unfold ProphecyI.Mod ProphecyI.fnsems
  have hn :
      fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
        fname.funid (fn_name SingleCoinHdr.«new».{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.«new», SingleCoinHdr.«new»,
      String.toList_append] at hchars
  have hr :
      fname.funid (fn_name (Prophecy.resolve.{g} mn)) ≠
        fname.funid (fn_name SingleCoinHdr.«new».{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.resolve, SingleCoinHdr.«new»,
      String.toList_append] at hchars
  have hc :
      fname.funid (fn_name (Prophecy.close.{g} mn)) ≠
        fname.funid (fn_name SingleCoinHdr.«new».{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.close, SingleCoinHdr.«new»,
      String.toList_append] at hchars
  rw [Iris.Std.lookup_insert_ne hn, Iris.Std.lookup_insert_ne hr,
    Iris.Std.lookup_singleton_ne hc]

private theorem prophecyI_lookup_read_coin_none :
    PartialMap.get? (SMod.fnsems (ProphecyI.Mod («Σ» := «Σ») mn))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) = none := by
  unfold ProphecyI.Mod ProphecyI.fnsems
  have hn :
      fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
        fname.funid (fn_name SingleCoinHdr.read.{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.«new», SingleCoinHdr.read,
      String.toList_append] at hchars
  have hr :
      fname.funid (fn_name (Prophecy.resolve.{g} mn)) ≠
        fname.funid (fn_name SingleCoinHdr.read.{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.resolve, SingleCoinHdr.read,
      String.toList_append] at hchars
  have hc :
      fname.funid (fn_name (Prophecy.close.{g} mn)) ≠
        fname.funid (fn_name SingleCoinHdr.read.{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.close, SingleCoinHdr.read,
      String.toList_append] at hchars
  rw [Iris.Std.lookup_insert_ne hn, Iris.Std.lookup_insert_ne hr,
    Iris.Std.lookup_singleton_ne hc]

private theorem MA_lookup_new :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) =
        some (newBodyS (Γ := Γ) (α := α) (β := β) (τ := τ) mn) := by
  unfold MA
  rw [sandbox_fnsemmap_lookup, Mod.fnsems_add, lookup_union_with_uwnd]
  let rawP : mod_fnsem.{g+1} «Σ» :=
    SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinP.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.«new».{g}) (SingleCoinP.«new» mn)))
  have hP : PartialMap.get? (Mod.fnsems
      (SingleCoinP.t (Γ := Γ) (α := α) (β := β) (τ := τ) mn))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) =
        some (some rawP) := by
    rfl
  have hφ : PartialMap.get? (Mod.fnsems
      (ProphecyI.t (Γ := Γ) (α := α) (β := β) mn))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) = none := by
    unfold ProphecyI.t SMod.to_mod Mod.fnsems
    rw [cStart_lookup_extTreeMap_map,
      prophecyI_lookup_new_coin_none («Σ» := «Σ») mn]
    rfl
  rw [hP, hφ]
  rfl

private theorem MI_lookup_new :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) =
        some (newBodyT (Γ := Γ) (α := α) (β := β) (τ := τ) mn) := by
  unfold MI
  rw [sandbox_fnsemmap_lookup, Mod.fnsems_add, lookup_union_with_uwnd]
  let rawI : mod_fnsem.{g+1} «Σ» :=
    SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinI.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.«new».{g}) SingleCoinI.«new»))
  have hI : PartialMap.get? (Mod.fnsems
      (SingleCoinI.t (Γ := Γ) (α := α) (β := β) (τ := τ)))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) =
        some (some rawI) := by
    rfl
  have hφ : PartialMap.get? (Mod.fnsems
      (ProphecyI.t (Γ := Γ) (α := α) (β := β) mn))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) = none := by
    unfold ProphecyI.t SMod.to_mod Mod.fnsems
    rw [cStart_lookup_extTreeMap_map,
      prophecyI_lookup_new_coin_none («Σ» := «Σ») mn]
    rfl
  rw [CFilter.filter_fnsems, cStart_lookup_extTreeMap_map, hI, hφ]
  rfl

private theorem MA_lookup_read :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) =
        some (readBodyS (Γ := Γ) (α := α) (β := β) (τ := τ) mn) := by
  unfold MA
  rw [sandbox_fnsemmap_lookup, Mod.fnsems_add, lookup_union_with_uwnd]
  let rawP : mod_fnsem.{g+1} «Σ» :=
    SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinP.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.read.{g}) (SingleCoinP.read mn)))
  have hP : PartialMap.get? (Mod.fnsems
      (SingleCoinP.t (Γ := Γ) (α := α) (β := β) (τ := τ) mn))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) =
        some (some rawP) := by
    rfl
  have hφ : PartialMap.get? (Mod.fnsems
      (ProphecyI.t (Γ := Γ) (α := α) (β := β) mn))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) = none := by
    unfold ProphecyI.t SMod.to_mod Mod.fnsems
    rw [cStart_lookup_extTreeMap_map,
      prophecyI_lookup_read_coin_none («Σ» := «Σ») mn]
    rfl
  rw [hP, hφ]
  rfl

private theorem MI_lookup_read :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) =
        some (readBodyT (Γ := Γ) (α := α) (β := β) (τ := τ) mn) := by
  unfold MI
  rw [sandbox_fnsemmap_lookup, Mod.fnsems_add, lookup_union_with_uwnd]
  let rawI : mod_fnsem.{g+1} «Σ» :=
    SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinI.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.read.{g}) SingleCoinI.read))
  have hI : PartialMap.get? (Mod.fnsems
      (SingleCoinI.t (Γ := Γ) (α := α) (β := β) (τ := τ)))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) =
        some (some rawI) := by
    rfl
  have hφ : PartialMap.get? (Mod.fnsems
      (ProphecyI.t (Γ := Γ) (α := α) (β := β) mn))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) = none := by
    unfold ProphecyI.t SMod.to_mod Mod.fnsems
    rw [cStart_lookup_extTreeMap_map,
      prophecyI_lookup_read_coin_none («Σ» := «Σ») mn]
    rfl
  rw [CFilter.filter_fnsems, cStart_lookup_extTreeMap_map, hI, hφ]
  rfl

@[rocq_alias SingleCoinIP.simF_new]
theorem simF_new [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn STATE)
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_weaken EXTS (MA_lookup_new (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) mn)] at Hfs
  cases Hfs
  iexists (newBodyT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) mn)
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact MI_lookup_new (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn
  · unfold newBodyS newBodyT
    _cStart_fun_body
    rename_i arg
    irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn STATE) => IST
    unfold SingleCoinI.«new» SingleCoinP.«new»
    cStepsS
    simp [CFilter.filter_fnsem]
    cStepsT
    cases harg : Any.downcast (T := SingleCoinUnit.{g+1}) arg with
    | none =>
        letI : COptionNorm
            (Any.downcast (T := SingleCoinUnit.{g+1}) arg)
            (none : Option SingleCoinUnit.{g+1}) := ⟨harg⟩
        cStepsS
        iintro %bad
        exact False.elim bad.down.down
    | some varg =>
        letI : COptionNorm
            (Any.downcast (T := SingleCoinUnit.{g+1}) arg) (some varg) := ⟨harg⟩
        cSimpl
        iunfold IstFull in IST
        icases IST with ⟨IST, EQ⟩
        iunfold Ist in IST
        icases IST as (l) COINS
        icases COINS with ⟨COINSS, COINST⟩
        cStepsS
        iexists (((l↑) : Any.t.{g+1}))
        isplitl [COINSS]
        · iexact COINSS
        · iintro COINSS
          cStepsS
          iexists (((l↑) : Any.t.{g+1}))
          isplitl [COINSS]
          · iexact COINSS
          · iintro COINSS
            cNormS
            cStepsT
            iexists (((l↑) : Any.t.{g+1}))
            isplitl [COINST]
            · iexact COINST
            · iintro COINST
              cStepsT
              iexists (((l↑) : Any.t.{g+1}))
              isplitl [COINST]
              · iexact COINST
              · iintro COINST
                cNormT
                cStepS
                have hempty : (∅ : specmap.{g+1} «Σ»).1 = ∅ := rfl
                rw [hempty, Iris.Std.lookup_empty]
                let fno := fname.funid (fn_name (Prophecy.«new».{g} mn))
                let prophNewBody : fbody.{g+1} «Σ» :=
                  SB.sandbox_body
                    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (ProphecyI.mask («Σ» := «Σ»),
                        (none, ProphecyI.«new» («Σ» := «Σ»))))
                have HpropNewRaw :
                    PartialMap.get?
                        (SMod.fnsems (ProphecyI.Mod («Σ» := «Σ») mn)) fno =
                      some (some (ProphecyI.mask («Σ» := «Σ»),
                        (none, ProphecyI.«new» («Σ» := «Σ»)))) := by
                  unfold fno ProphecyI.Mod ProphecyI.fnsems
                  rw [Iris.Std.lookup_insert]
                have HpropNew :
                    PartialMap.get? (sandbox_fnsemmap
                        (Mod.fnsems (ProphecyI.t (Γ := Γ) (α := α) (β := β)
                          («Σ» := «Σ») mn))) fno =
                      some prophNewBody :=
                  smod_sandbox_lookup_of_fnsems (Γ := Γ) (α := α) (β := β)
                    (sp := (∅ : specmap.{g+1} «Σ»))
                    (sm := ProphecyI.Mod («Σ» := «Σ») mn) HpropNewRaw
                have HpropNewLinked :
                    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
                        (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn))) fno =
                      some prophNewBody := by
                  unfold MA
                  rw [cStart_sandbox_lookup_fnsems_r_2
                    (SingleCoinP.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                      (τ := τ) mn)
                    (ProphecyI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) mn)
                    fno WFS (cStart_sandbox_lookup_dom_of_some HpropNew)]
                  exact HpropNew
                cNormS
                iapply (wsim_inline_src
                  (fn := fn_name (Prophecy.«new».{g} mn))
                  (arg := ((SingleCoinP.proph_coins l.length)↑ : Any.t.{g+1}))
                  (f_s := prophNewBody))
                · exact ISim.fnsem_ext_weaken EXTS HpropNewLinked
                dsimp [prophNewBody, SMod.fnsem_to_mod, SModTr.trans_fnsem,
                  SModTr.HoareFun, SModTr.trans, ProphecyI.«new», SB.sandbox_body]
                simp [SRed._ret, SBRed.tau, SBRed.ret, itreeS.bind_tau,
                  itreeS.bind_ret_l, Any.upcast_downcast, unwrapU]
                cStepsS
                cStep
                iunfold ist_with_eq
                isplitl []
                · ipure_intro
                  rfl
                · iunfold IstFull
                  isplitl [COINSS COINST]
                  · iunfold Ist
                    iexists (l ++ [none])
                    iframe
                  · iexact EQ

@[rocq_alias SingleCoinIP.simF_read]
theorem simF_read [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn STATE)
      (fname.funid (fn_name SingleCoinHdr.read.{g})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_weaken EXTS (MA_lookup_read (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) mn)] at Hfs
  cases Hfs
  iexists (readBodyT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) mn)
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact MI_lookup_read (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn
  · unfold readBodyS readBodyT
    _cStart_fun_body
    rename_i arg
    irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn STATE) => IST
    unfold SingleCoinI.read SingleCoinP.read
    cStepsS
    simp [CFilter.filter_fnsem]
    cStepsT
    cases harg : Any.downcast (T := SingleCoinNat.{g+1}) arg with
    | none =>
        letI : COptionNorm
            (Any.downcast (T := SingleCoinNat.{g+1}) arg)
            (none : Option SingleCoinNat.{g+1}) := ⟨harg⟩
        cStepsS
        iintro %bad
        exact False.elim bad.down.down
    | some n =>
        letI : COptionNorm
            (Any.downcast (T := SingleCoinNat.{g+1}) arg) (some n) := ⟨harg⟩
        cSimpl
        iunfold IstFull in IST
        icases IST with ⟨IST, EQ⟩
        iunfold Ist in IST
        icases IST as (l) COINS
        icases COINS with ⟨COINSS, COINST⟩
        cStepsS
        iexists (((l↑) : Any.t.{g+1}))
        isplitl [COINSS]
        · iexact COINSS
        · iintro COINSS
          cNormS
          cStepsT
          iexists (((l↑) : Any.t.{g+1}))
          isplitl [COINST]
          · iexact COINST
          · iintro COINST
            cNormT
            cases hcoin : l[n.down]? with
            | none =>
                simp [hcoin]
                cNormS
                cStepsS
                iintro %bad
                exact False.elim bad.down.down
            | some ob =>
                cases ob with
                | some b =>
                    simp [hcoin]
                    cNormS
                    cNormT
                    cStep
                    iunfold ist_with_eq
                    isplitl []
                    · ipure_intro
                      rfl
                    · iunfold IstFull
                      isplitl [COINSS COINST]
                      · iunfold Ist
                        iexists l
                        iframe
                      · iexact EQ
                | none =>
                    simp [hcoin]
                    cNormS
                    cNormT
                    cStepsT
                    iintro %_q
                    cForceS _q
                    cStepsS
                    iexists (((l↑) : Any.t.{g+1}))
                    isplitl [COINSS]
                    · iexact COINSS
                    · iintro COINSS
                      cNormS
                      cStepsT
                      iexists (((l↑) : Any.t.{g+1}))
                      isplitl [COINST]
                      · iexact COINST
                      · iintro COINST
                        cNormT
                        cStepS
                        have hempty : (∅ : specmap.{g+1} «Σ»).1 = ∅ := rfl
                        rw [hempty, Iris.Std.lookup_empty]
                        let fno := fname.funid (fn_name (Prophecy.resolve.{g} mn))
                        let prophResolveBody : fbody.{g+1} «Σ» :=
                          SB.sandbox_body
                            (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g+1} «Σ»)
                              (ProphecyI.mask («Σ» := «Σ»),
                                (none, ProphecyI.«new» («Σ» := «Σ»))))
                        have HpropResolveRaw :
                            PartialMap.get? (SMod.fnsems
                                (ProphecyI.Mod («Σ» := «Σ») mn)) fno =
                              some (some (ProphecyI.mask («Σ» := «Σ»),
                                (none, ProphecyI.«new» («Σ» := «Σ»)))) := by
                          unfold fno
                          exact prophecyI_resolve_raw_lookup («Σ» := «Σ»)
                            (α := α) (β := β) mn
                        have HpropResolve :
                            PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
                                (ProphecyI.t (Γ := Γ) (α := α) (β := β)
                                  («Σ» := «Σ») mn))) fno =
                              some prophResolveBody :=
                          smod_sandbox_lookup_of_fnsems (Γ := Γ)
                            (α := α) (β := β)
                            (sp := (∅ : specmap.{g+1} «Σ»))
                            (sm := ProphecyI.Mod («Σ» := «Σ») mn)
                            HpropResolveRaw
                        have HpropResolveLinked :
                            PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
                                (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                                  (τ := τ) mn))) fno =
                              some prophResolveBody := by
                          unfold MA
                          rw [cStart_sandbox_lookup_fnsems_r_2
                            (SingleCoinP.t (Γ := Γ) («Σ» := «Σ») (α := α)
                              (β := β) (τ := τ) mn)
                            (ProphecyI.t (Γ := Γ) («Σ» := «Σ») (α := α)
                              (β := β) mn)
                            fno WFS
                              (cStart_sandbox_lookup_dom_of_some HpropResolve)]
                          exact HpropResolve
                        cNormS
                        iapply (wsim_inline_src
                          (fn := fn_name (Prophecy.resolve.{g} mn))
                          (arg := (((SingleCoinP.proph_coins n.down,
                            (SAny.upcast (T := SingleCoinBool.{g})
                              (ULift.up _q.down) : SAny.t.{g}))↑) : Any.t.{g+1}))
                          (f_s := prophResolveBody))
                        · exact ISim.fnsem_ext_weaken EXTS HpropResolveLinked
                        dsimp [prophResolveBody, SMod.fnsem_to_mod,
                          SModTr.trans_fnsem, SModTr.HoareFun, SModTr.trans,
                          ProphecyI.«new», SB.sandbox_body]
                        simp [SRed._ret, SBRed.tau, SBRed.ret, itreeS.bind_tau,
                          itreeS.bind_ret_l, Any.upcast_downcast, unwrapU]
                        cStepsS
                        cStep
                        iunfold ist_with_eq
                        isplitl []
                        · ipure_intro
                          rfl
                        · iunfold IstFull
                          isplitl [COINSS COINST]
                          · iunfold Ist
                            iexists (List.take n.down l ++
                              some (ULift.up _q.down : SingleCoinBool.{g+1}) ::
                                List.drop (n.down + 1) l)
                            iframe
                          · iexact EQ

@[rocq_alias SingleCoinIP.sim]
theorem sim :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) := by
  iapply (ISim_reflR contextuality.open
    (SingleCoinP.t (Γ := Γ) (α := α) (β := β) (τ := τ) mn)
    (CFilter.filter (Prophecy.exports mn)
      (SingleCoinI.t (Γ := Γ) (α := α) (β := β) (τ := τ)))
    (ProphecyI.t (Γ := Γ) (α := α) (β := β) mn)
    (Ist («Σ» := «Σ»)))
  · iintro %STATE
    iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      change List.Subperm SingleCoinP.scopes SingleCoinI.scopes
      exact List.Subperm.refl _
    · iintro SRC TGT
      ihave ⟨%ovs, ⟨%Hsrc, ⟨COINSS, _⟩⟩⟩ :=
        state_init_src_acc _ _ SingleCoinP.v_coins (by
          simp [SingleCoinP.t, SMod.to_mod, Mod.scopes, SMod.scopes,
            SingleCoinP.Mod, SingleCoinP.scopes, SingleCoinP.v_coins, sf]) $$ SRC
      ihave ⟨%ovt, ⟨%Htgt, ⟨COINST, _⟩⟩⟩ :=
        state_init_tgt_acc _ _ SingleCoinI.v_coins (by
          simp [CFilter.filter, SingleCoinI.t, SMod.to_mod, Mod.scopes,
            SMod.scopes, SingleCoinI.Mod, SingleCoinI.scopes,
            SingleCoinI.v_coins, sf]) $$ TGT
      simp [SingleCoinP.t, SMod.to_mod, Mod.initial_st, SMod.initial_st,
        SingleCoinP.Mod, SingleCoinP.initial_st, SingleCoinP.v_coins,
        Iris.Std.lookup_singleton] at Hsrc
      simp [CFilter.filter, SingleCoinI.t, SMod.to_mod, Mod.initial_st,
        SMod.initial_st, SingleCoinI.Mod, SingleCoinI.initial_st,
        SingleCoinI.v_coins, Iris.Std.lookup_singleton] at Htgt
      subst ovs
      subst ovt
      iunfold state_cell_src in COINSS
      iunfold state_cell_tgt in COINST
      iunfold Ist
      iexists ([] : List (Option SingleCoinBool.{g+1}))
      iframe
  · iintro %STATE
    iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · intro k v Hlookup
        simp [SingleCoinP.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          SingleCoinP.Mod, SingleCoinP.fnsems,
          cStart_lookup_extTreeMap_map] at Hlookup
        rcases Hlookup with ⟨a, hget, hv⟩
        subst v
        cases a with
        | none =>
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») k =
              some none at hget
            rw [Iris.Std.lookup_empty] at hget
            cases hget
        | some _ =>
            simp
      · intro fn Hfn
        rw [Iris.Std.elem_of_dom] at Hfn ⊢
        simp [SingleCoinP.t, SingleCoinI.t, CFilter.filter, SMod.to_mod,
          Mod.fnsems, SMod.fnsems, SingleCoinP.Mod, SingleCoinI.Mod,
          SingleCoinP.fnsems, SingleCoinI.fnsems,
          cStart_lookup_extTreeMap_map] at Hfn ⊢
        by_cases hnew : fname.funid (fn_name SingleCoinHdr.«new».{g}) = fn
        · rw [← hnew]
          rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
          rfl
        · rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert_ne hnew] at Hfn ⊢
          by_cases hread : fname.funid (fn_name SingleCoinHdr.read.{g}) = fn
          · rw [← hread]
            rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
            rfl
          · rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_ne hread] at Hfn
            change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn).isSome =
              true at Hfn
            rw [Iris.Std.lookup_empty] at Hfn
            cases Hfn
    · iintro %fn %Hfn
      rw [Iris.Std.elem_of_dom] at Hfn
      simp [SingleCoinP.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
        SingleCoinP.Mod, SingleCoinP.fnsems,
        cStart_lookup_extTreeMap_map] at Hfn
      by_cases hnew : fname.funid (fn_name SingleCoinHdr.«new».{g}) = fn
      · rw [← hnew]
        exact simF_new (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
      · rw [Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert_ne hnew] at Hfn
        by_cases hread : fname.funid (fn_name SingleCoinHdr.read.{g}) = fn
        · rw [← hread]
          exact simF_read (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
        · rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert_ne hread] at Hfn
          change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn).isSome =
            true at Hfn
          rw [Iris.Std.lookup_empty] at Hfn
          cases Hfn

end SingleCoinIP

end

end CRIS
