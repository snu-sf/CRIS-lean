/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Incr.ClientA
public import CRIS.Examples.Concurrent.Incr.ClientI
public import CRIS.Examples.Concurrent.Incr.IncrA
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemTactics
public import CRIS.Library.Scheduler.SchTactics
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Increment client concrete-to-abstract proof

Lean port of `concurrent/incr/ClientIA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode Iris.Discrete.FracAuth
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

noncomputable section

namespace ClientIA

attribute [local instance_reducible] ClientA.incr_inv ClientHdr.arg_sany ClientHdr.ptr_arg_sany
  ClientHdr.val_shrink zOfInt Iris.Discrete.FracAuth.fragFull fspec_trivial

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [schGS Γ «Σ» α]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [incrG Γ.toGRA]

@[rocq_alias ClientIA.MemA]
abbrev MemA (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp

@[rocq_alias ClientIA.IncrA]
abbrev IncrA : Mod.t.{g+1} «Σ» :=
  CRIS.IncrA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)

@[rocq_alias ClientIA.ClientA]
abbrev ClientA (N : Namespace) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  CRIS.ClientA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) N sp

@[rocq_alias ClientIA.ClientI]
abbrev ClientI : Mod.t.{g+1} «Σ» :=
  CRIS.ClientI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)

@[rocq_alias ClientIA.IstFull]
def IstFull (N : Namespace) (sp : specmap.{g+1} «Σ»)
    (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(True ∗ IstEq
    (IncrA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    STATE)

@[rocq_alias ClientIA.MA]
abbrev MA (N : Namespace) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  ClientA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) N sp ★
    (IncrA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)

@[rocq_alias ClientIA.MI]
abbrev MI (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  ClientI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
    (IncrA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)

def thread_pre (N : Namespace) (γ : GName) (v : ZR.{g+1})
    (bofs : mblock × ptrofs) : SAny.t.{g} → SAny.t.{g} → iProp «Σ» :=
  fun varg arg =>
    iprop(⌜varg = arg ∧ varg = ClientHdr.ptr_arg_sany bofs⌝ ∗
      ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2) v ∗
      ClientA.incr_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) 0 N γ bofs)

def thread_post (γ : GName) (v : ZR.{g+1}) : SchPost.{g} α :=
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  fun vret ret =>
    Sigma.mk 0
      (SPropBi.syn_sep (τ := τ)
        (SPropBi.syn_pure (τ := τ)
          (vret = ret ∧ vret = ClientHdr.ret_sany Vundef))
        (ClientA.counter_syn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) (n := 0) γ ((1 : Qp) / 2)
          (zOfInt (v.down + 2) : ZR.{g+1})))

private instance counter_syn_red (n : level) (γ : GName) (q : Qp)
    (v : ZR.{g+1}) :
    SLRed n
      (ClientA.counter_syn (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) (n := n) γ q v)
      (ClientA.counter (Γ := Γ) («Σ» := «Σ») γ q v) := by
  unfold ClientA.counter_syn ClientA.counter
  exact ClientA.incr_own_red (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) (n := n) γ
      (ULift.up (Iris.Discrete.FracAuth.frag q v : IncrInnerRA.{g+1}))

private theorem thread_post_elim (γ : GName) (v : ZR.{g+1})
    (vsret sret : SAny.t.{g}) :
    interp_cond («Σ» := «Σ») (α := α) (β := β)
        (thread_post (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) γ v vsret sret) ⊢
      iprop(⌜vsret = sret ∧ vsret = ClientHdr.ret_sany Vundef⌝ ∗
        ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2)
          (zOfInt (v.down + 2) : ZR.{g+1})) := by
  letI : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  letI : SPropBi.semG τ α (iProp «Σ») β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
  change GTermSem.t (β := β) 0
      (SPropBi.syn_sep (τ := τ)
        (SPropBi.syn_pure (τ := τ)
          (vsret = sret ∧ vsret = ClientHdr.ret_sany Vundef))
        (ClientA.counter_syn (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) (n := 0) γ ((1 : Qp) / 2)
          (zOfInt (v.down + 2) : ZR.{g+1}))) ⊢
      iprop(⌜vsret = sret ∧ vsret = ClientHdr.ret_sany Vundef⌝ ∗
        ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2)
          (zOfInt (v.down + 2) : ZR.{g+1}))
  iapply (sl_red (β := β)
    (SPropBi.syn_sep (τ := τ)
      (SPropBi.syn_pure (τ := τ)
        (vsret = sret ∧ vsret = ClientHdr.ret_sany Vundef))
      (ClientA.counter_syn (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) (n := 0) γ ((1 : Qp) / 2)
        (zOfInt (v.down + 2) : ZR.{g+1})))
    (iprop(⌜vsret = sret ∧ vsret = ClientHdr.ret_sany Vundef⌝ ∗
      ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2)
        (zOfInt (v.down + 2) : ZR.{g+1})) : iProp «Σ»)).mp

private abbrev memA_mask : emask.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.mask («Σ» := «Σ»)

private abbrev memA_alloc : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.alloc («Σ» := «Σ»)

private abbrev memA_load : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.load («Σ» := «Σ»)

private abbrev memA_store : fspec.{g+1} «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  exact CRIS.MemA.store («Σ» := «Σ»)

private theorem clientI_fnsems_lookup_none (fn : fname)
    (Hthread : fname.funid (fn_name ClientHdr.thread.{g+1}) ≠ fn)
    (Hmain : fname.entry ≠ fn) :
    PartialMap.get?
        (Mod.fnsems (ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        fn = none := by
  dsimp [ClientI, CRIS.ClientI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.ClientI.smod, CRIS.ClientI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hthread]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hmain]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem clientI_fnsems_lookup_thread :
    PartialMap.get?
        (Mod.fnsems (ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name ClientHdr.thread.{g+1})) =
      some (some
        (msk_real (msk_scp CRIS.ClientI.scopes msk_true),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, cfunU (E := crisE.{g+1} «Σ»)
              (fntyp SAny.t.{g} SAny.t.{g})
              (CRIS.ClientI.thread_sfun («Σ» := «Σ»))))) := by
  dsimp [ClientI, CRIS.ClientI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.ClientI.smod, CRIS.ClientI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem clientI_fnsems_lookup_main :
    PartialMap.get?
        (Mod.fnsems (ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        fname.entry =
      some (some
        (msk_real (msk_scp CRIS.ClientI.scopes msk_true),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ» )
            (none, CRIS.ClientI.main («Σ» := «Σ»)))) := by
  dsimp [ClientI, CRIS.ClientI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.ClientI.smod, CRIS.ClientI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem clientA_fnsems_lookup_thread (N : Namespace)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (ClientA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp))
        (fname.funid (fn_name ClientHdr.thread.{g+1})) =
      some (some
        (msk_scp CRIS.ClientA.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel (CRIS.ClientA.incr_spec (Γ := Γ)
              («Σ» := «Σ») (α := α) (β := β) (τ := τ) N)),
              cfunN (E := crisE.{g+1} «Σ»)
                (fntyp SAny.t.{g} SAny.t.{g})
                (CRIS.ClientA.incr_sfun («Σ» := «Σ»))))) := by
  dsimp [ClientA, CRIS.ClientA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.ClientA.smod, CRIS.ClientA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem clientA_fnsems_lookup_main (N : Namespace)
    (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (ClientA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp))
        fname.entry =
      some (some
        (msk_scp CRIS.ClientA.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel (SchA.fspec_sch (Γ := Γ)
              («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              (↑N : CoPset) fspec_trivial)),
              CRIS.ClientA.main («Σ» := «Σ»)))) := by
  dsimp [ClientA, CRIS.ClientA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.ClientA.smod, CRIS.ClientA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem clientA_fnsems_dom (N : Namespace)
    (sp : specmap.{g+1} «Σ») :
    FinMapDom.dom
        (Mod.fnsems (ClientA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp)) =
      fun fn =>
        fn = fname.funid (fn_name ClientHdr.thread.{g+1}) ∨
        fn = fname.entry := by
  funext fn
  apply propext
  change
    (PartialMap.get?
        (Mod.fnsems (ClientA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp)) fn).isSome = true ↔
      fn = fname.funid (fn_name ClientHdr.thread.{g+1}) ∨ fn = fname.entry
  dsimp [ClientA, CRIS.ClientA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.ClientA.smod, CRIS.ClientA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  by_cases hthread : fn = fname.funid (fn_name ClientHdr.thread.{g+1})
  · subst fn
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
    simp
  · have hthread_ne :
        fname.funid (fn_name ClientHdr.thread.{g+1}) ≠ fn := by
      intro h
      exact hthread h.symm
    rw [Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert_ne hthread_ne]
    by_cases hmain : fn = fname.entry
    · subst fn
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
      simp [hthread]
    · have hmain_ne : fname.entry ≠ fn := by
        intro h
        exact hmain h.symm
      rw [Iris.Std.LawfulPartialMap.ofList_cons,
        Iris.Std.lookup_insert_ne hmain_ne]
      simp [PartialMap.ofList, PartialMap.get?, hthread, hmain]

private theorem clientI_fnsems_dom :
    FinMapDom.dom
        (Mod.fnsems (ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ))) =
      fun fn =>
        fn = fname.funid (fn_name ClientHdr.thread.{g+1}) ∨
        fn = fname.entry := by
  funext fn
  apply propext
  change
    (PartialMap.get?
        (Mod.fnsems (ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ))) fn).isSome = true ↔
      fn = fname.funid (fn_name ClientHdr.thread.{g+1}) ∨ fn = fname.entry
  dsimp [ClientI, CRIS.ClientI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.ClientI.smod, CRIS.ClientI.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  by_cases hthread : fn = fname.funid (fn_name ClientHdr.thread.{g+1})
  · subst fn
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
    simp
  · have hthread_ne :
        fname.funid (fn_name ClientHdr.thread.{g+1}) ≠ fn := by
      intro h
      exact hthread h.symm
    rw [Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert_ne hthread_ne]
    by_cases hmain : fn = fname.entry
    · subst fn
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
      simp [hthread]
    · have hmain_ne : fname.entry ≠ fn := by
        intro h
        exact hmain h.symm
      rw [Iris.Std.LawfulPartialMap.ofList_cons,
        Iris.Std.lookup_insert_ne hmain_ne]
      simp [PartialMap.ofList, PartialMap.get?, hthread, hmain]

private theorem clientA_fnsems_all_some (N : Namespace)
    (sp : specmap.{g+1} «Σ») :
    FinMap.map_Forall
      (fun _ (v : Option (mod_fnsem.{g+1} «Σ»)) => v.isSome = true)
      (Mod.fnsems (ClientA (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) N sp)) := by
  intro fn v Hlookup
  dsimp [ClientA, CRIS.ClientA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.ClientA.smod, CRIS.ClientA.fnsems] at Hlookup
  rw [cStart_lookup_extTreeMap_map] at Hlookup
  by_cases hthread : fn = fname.funid (fn_name ClientHdr.thread.{g+1})
  · subst fn
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert] at Hlookup
    cases Hlookup
    rfl
  · have hthread_ne :
        fname.funid (fn_name ClientHdr.thread.{g+1}) ≠ fn := by
      intro h
      exact hthread h.symm
    rw [Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert_ne hthread_ne] at Hlookup
    by_cases hmain : fn = fname.entry
    · subst fn
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert] at Hlookup
      cases Hlookup
      rfl
    · have hmain_ne : fname.entry ≠ fn := by
        intro h
        exact hmain h.symm
      rw [Iris.Std.LawfulPartialMap.ofList_cons,
        Iris.Std.lookup_insert_ne hmain_ne] at Hlookup
      simp [PartialMap.ofList, PartialMap.get?] at Hlookup

private theorem incrA_fnsems_lookup_incr :
    PartialMap.get?
        (Mod.fnsems (IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        (fname.funid (fn_name IncrHdr.incr.{g+1})) =
      some (some (msk_scp CRIS.IncrA.scopes msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, (CRIS.IncrA.incr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β))))) := by
  dsimp [IncrA, CRIS.IncrA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.IncrA.smod, CRIS.IncrA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem incrA_fnsems_lookup_none (fn : fname)
    (Hincr : fname.funid (fn_name IncrHdr.incr.{g+1}) ≠ fn) :
    PartialMap.get?
        (Mod.fnsems (IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)))
        fn = none := by
  dsimp [IncrA, CRIS.IncrA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.IncrA.smod, CRIS.IncrA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hincr]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem memA_fnsems_lookup_none (sp : specmap.{g+1} «Σ») (fn : fname)
    (Halloc : fname.funid (fn_name MemHdr.alloc.{g+1}) ≠ fn)
    (Hfree : fname.funid (fn_name MemHdr.free.{g+1}) ≠ fn)
    (Hload : fname.funid (fn_name MemHdr.load.{g+1}) ≠ fn)
    (Hstore : fname.funid (fn_name MemHdr.store.{g+1}) ≠ fn)
    (Hcmp : fname.funid (fn_name MemHdr.cmp.{g+1}) ≠ fn)
    (Hcas : fname.funid (fn_name MemHdr.cas.{g+1}) ≠ fn) :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp))
        fn = none := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Halloc]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hfree]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hload]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hstore]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hcmp]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne Hcas]
  simp [PartialMap.ofList, PartialMap.get?]

private theorem memA_fnsems_lookup_alloc (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (memA_alloc (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem memA_fnsems_lookup_load (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp))
        (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (memA_load (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem memA_fnsems_lookup_store (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems (MemA (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) sp))
        (fname.funid (fn_name MemHdr.store.{g+1})) =
      some (some (memA_mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (fspec_to_rel
            (memA_store (Γ := Γ) («Σ» := «Σ»))),
            fbody_trivial))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  dsimp [MemA, CRIS.MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    CRIS.MemA.smod, CRIS.MemA.fnsems]
  rw [cStart_lookup_extTreeMap_map]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
  simp [SMod.fnsem_to_mod]

private theorem mi_fl_tgt_lookup_incr (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp)))
        (fname.funid (fn_name IncrHdr.incr.{g+1})) =
      some (some (SB.sandbox_body
        (msk_scp CRIS.IncrA.scopes msk_true,
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (none, (CRIS.IncrA.incr (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β)))))) := by
  have Hright := lookup_fnsems_r2
    (m1 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name IncrHdr.incr.{g+1}))
    (v := some (msk_scp CRIS.IncrA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none, (CRIS.IncrA.incr (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β)))))
    (incrA_fnsems_lookup_incr (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (memA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp (fname.funid (fn_name IncrHdr.incr.{g+1}))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have Hfind := lookup_fnsems_l2
    (m1 := ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name IncrHdr.incr.{g+1}))
    (v := some (msk_scp CRIS.IncrA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none, (CRIS.IncrA.incr (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β)))))
    (clientI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (fname.funid (fn_name IncrHdr.incr.{g+1}))
      (by decide) (by decide))
    Hright
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem mi_fl_tgt_lookup_mem_alloc (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp)))
        (fname.funid (fn_name MemHdr.alloc.{g+1})) =
      some (some (SB.sandbox_body
        (memA_mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel
              (memA_alloc (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  have Hright2 := lookup_fnsems_l2
    (m1 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name MemHdr.alloc.{g+1}))
    (v := some (memA_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (memA_alloc (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (incrA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (fname.funid (fn_name MemHdr.alloc.{g+1})) (by decide))
    (memA_fnsems_lookup_alloc (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
  have Hfind := lookup_fnsems_l2
    (m1 := ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name MemHdr.alloc.{g+1}))
    (v := some (memA_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (memA_alloc (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (clientI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (fname.funid (fn_name MemHdr.alloc.{g+1}))
      (by decide) (by decide))
    Hright2
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem mi_fl_tgt_lookup_mem_load (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp)))
        (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (some (SB.sandbox_body
        (memA_mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel
              (memA_load (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  have Hright2 := lookup_fnsems_l2
    (m1 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name MemHdr.load.{g+1}))
    (v := some (memA_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (memA_load (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (incrA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (fname.funid (fn_name MemHdr.load.{g+1})) (by decide))
    (memA_fnsems_lookup_load (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
  have Hfind := lookup_fnsems_l2
    (m1 := ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name MemHdr.load.{g+1}))
    (v := some (memA_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (memA_load (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (clientI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (fname.funid (fn_name MemHdr.load.{g+1}))
      (by decide) (by decide))
    Hright2
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem mi_fl_tgt_lookup_mem_store (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems
          (MI (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp)))
        (fname.funid (fn_name MemHdr.store.{g+1})) =
      some (some (SB.sandbox_body
        (memA_mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (fspec_to_rel
              (memA_store (Γ := Γ) («Σ» := «Σ»))),
              fbody_trivial)))) := by
  have Hright2 := lookup_fnsems_l2
    (m1 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name MemHdr.store.{g+1}))
    (v := some (memA_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (memA_store (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (incrA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (fname.funid (fn_name MemHdr.store.{g+1})) (by decide))
    (memA_fnsems_lookup_store (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
  have Hfind := lookup_fnsems_l2
    (m1 := ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name MemHdr.store.{g+1}))
    (v := some (memA_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel
          (memA_store (Γ := Γ) («Σ» := «Σ»))),
          fbody_trivial)))
    (clientI_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (fname.funid (fn_name MemHdr.store.{g+1}))
      (by decide) (by decide))
    Hright2
  rw [sandbox_fnsemmap_lookup, Hfind]
  rfl

private theorem memA_mask_img :
    img_msk (memA_mask («Σ» := «Σ»)) := by
  unfold img_msk
  constructor
  · intro T
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_core_cris_eq]
  constructor
  · intro T
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_core_cris_eq]
  constructor
  · intro P
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_ag_cris_eq]
  constructor
  · intro r
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_ag_cris_eq]
  · intro P
    simp [CRIS.MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_ag_cris_eq]

private theorem mem_alloc_one_size :
    0 ≤ 8 * (1 : Int) ∧ 8 * (1 : Int) < modulus_64 := by
  unfold modulus_64 two_power_nat wordsize_64
  omega

private theorem mem_points_to_singleton_of_singleton [memGS «Σ»]
    (loc : mblock × ptrofs) (q : DFrac Qp) (v : val.{g+1}) :
    mem_points_to («Σ» := «Σ») loc q [v] ⊢
      mem_points_to_singleton («Σ» := «Σ») loc q v := by
  unfold mem_points_to
  simpa using
    (Iris.BI.BigSepL.bigSepL_singleton (PROP := iProp «Σ»)
      (Φ := fun i v =>
        mem_points_to_singleton («Σ» := «Σ»)
          (loc.1, loc.2 + Int.ofNat i) q v)
      (x := v)).1

private theorem msk_scp_true_img (scopes : List String) :
    img_msk (msk_scp scopes (msk_true («Σ» := «Σ»))) := by
  unfold img_msk
  constructor
  · intro T
    simp [msk_scp, msk_true, subevent_core_cris_eq]
  constructor
  · intro T
    simp [msk_scp, msk_true, subevent_core_cris_eq]
  constructor
  · intro P
    simp [msk_scp, msk_true, subevent_ag_cris_eq]
  constructor
  · intro r
    simp [msk_scp, msk_true, subevent_ag_cris_eq]
  · intro P
    simp [msk_scp, msk_true, subevent_ag_cris_eq]

private theorem wsim_inv_open [STATE : stateGS «Σ»]
    {Rs : Type u} {Rt : Type r}
    (m : Nat) (E : CoPset) (N : Namespace) {n : Nat} (p : GTerm.t α n)
    (Hlt : n < m) (HsubN : (↑N : CoPset) ⊆ E)
    (fl_src fl_tgt : GMap fname (Option (fbody.{g+1} «Σ»)))
    (Ist : iProp «Σ») (grel : isim_rel.{g+1,u,r} «Σ»)
    (RR : retr_type.{g+1,u,r} «Σ» Rs Rt) (ps pt : Bool)
    (i_src : itree (crisE.{g+1} «Σ») Rs)
    (i_tgt : itree (crisE.{g+1} «Σ») Rt) :
    iprop(inv «Σ» α N p ∗
      (GTermSem.t (β := β) n p -∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
          (E, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
          i_src i_tgt)) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
        (E, E) grel Rs Rt RR ps pt i_src i_tgt := by
  iintro H
  icases H with ⟨Hinv, HK⟩
  iapply (wsim_fupd (Γ := Γ) (α := α) (β := β)
    (m := m) (Ew := E) (E1 := E \ (↑N : CoPset)) (E2 := E))
  ihave Hacc := inv_acc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (m := m) N p E E Hlt HsubN (by intro x hx; exact hx) $$ Hinv
  iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    m E E (E \ (↑N : CoPset))
    (P := iprop((GTermSem.t (β := β) n p ∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True)) ∗
      (GTermSem.t (β := β) n p -∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
          (E, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
          i_src i_tgt)))
    (Q := wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
      (E, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
      i_src i_tgt))
  · iintro Hopened
    icases Hopened with ⟨Hbody, HKcont⟩
    icases Hbody with ⟨Hleft, Hright⟩
    ispecialize HKcont $$ [$Hleft]
    iapply HKcont $$ [$Hright]
  · iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      m E E (E \ (↑N : CoPset))
      (P := iprop(GTermSem.t (β := β) n p ∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True)))
      (R := iprop(GTermSem.t (β := β) n p -∗
        (GTermSem.t (β := β) n p -∗
          =|m,E|={E \ (↑N : CoPset),E}=> True) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_src fl_tgt Ist
          (E, E \ (↑N : CoPset)) grel Rs Rt RR ps pt
          i_src i_tgt)))
    isplitl [Hacc]
    · iexact Hacc
    · iexact HK

private instance cMaskPass_msk_real_scp_true_call (scp : List String)
    {X : Type (g+2)} (ev : callE.{g+1} X) :
    CMaskPass (msk_real (msk_scp scp msk_true))
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ») X ev) where
  eq := by
    cases ev <;>
      simp [msk_real, msk_scp, msk_true, SB.msk_default, subevent_call_cris_eq]

private theorem sandbox_trigger_pass_eq
    {E : iEvent.{g+1}} [E -< crisE.{g+1} «Σ»]
    (msk : emask.{g+1} «Σ») {X : Type (g+2)} (ev : E X)
    [h : CMaskPass msk (subevent (E := E) (F := crisE.{g+1} «Σ») X ev)] :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g+1} «Σ») X ev) =
      trigger (E := E) (F := crisE.{g+1} «Σ») X ev := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  have Hpass :
      (msk X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev)) = true :=
    h.eq
  cases Hmask :
      (msk X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev))
  · simp [Hmask] at Hpass
  · simp [SBRed.ret]

private instance cProgNormS_sandbox_call_bind {R : Type u}
    (msk : emask.{g+1} «Σ») (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    CProgNormS
      (ITree.bind
        (SB.sandbox msk (trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1} (callE.Call fn arg))) ktr)
      (msim_call_src fn arg ktr) where
  eq := by
    rw [sandbox_trigger_pass_eq]
    rfl

private instance cProgNormT_sandbox_call_bind {R : Type u}
    (msk : emask.{g+1} «Σ») (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    CProgNormT
      (ITree.bind
        (SB.sandbox msk (trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1} (callE.Call fn arg))) ktr)
      (msim_call_tgt fn arg ktr) where
  eq := by
    rw [sandbox_trigger_pass_eq]
    rfl

private instance cProgNormS_hoare_call_option_none
    (fspo : Option (fspec_rel.{g+1} «Σ»)) (omsk : Option (emask.{g+1} «Σ»))
    (fn : String) (arg : Any.t.{g+1}) [h : COptionNorm fspo none] :
    CProgNormS
      (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg)
      (SModTr.triggerCall («Σ» := «Σ») fn arg) where
  eq := by
    rw [h.eq]
    rfl

private instance cProgNormT_hoare_call_option_none
    (fspo : Option (fspec_rel.{g+1} «Σ»)) (omsk : Option (emask.{g+1} «Σ»))
    (fn : String) (arg : Any.t.{g+1}) [h : COptionNorm fspo none] :
    CProgNormT
      (SModTr.HoareCall («Σ» := «Σ») fspo omsk fn arg)
      (SModTr.triggerCall («Σ» := «Σ») fn arg) where
  eq := by
    rw [h.eq]
    rfl

private instance cProgNormS_sandbox_triggerCall_bind {R : Type u}
    (msk : emask.{g+1} «Σ») (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    CProgNormS
      (ITree.bind (SB.sandbox msk (SModTr.triggerCall («Σ» := «Σ») fn arg)) ktr)
      (msim_call_src fn arg ktr) where
  eq := by
    unfold SModTr.triggerCall
    rw [sandbox_trigger_pass_eq]
    rfl

private instance cProgNormT_sandbox_triggerCall_bind {R : Type u}
    (msk : emask.{g+1} «Σ») (fn : String) (arg : Any.t.{g+1})
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg))] :
    CProgNormT
      (ITree.bind (SB.sandbox msk (SModTr.triggerCall («Σ» := «Σ») fn arg)) ktr)
      (msim_call_tgt fn arg ktr) where
  eq := by
    unfold SModTr.triggerCall
    rw [sandbox_trigger_pass_eq]
    rfl

@[rocq_alias ClientIA.f_spawnable]
theorem f_spawnable (N : Namespace) (sp_user : specmap.{g+1} «Σ»)
    (Hclient : CRIS.ClientA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N ⊆ sp_user)
    (γ : GName) (v : ZR.{g+1}) (bofs : mblock × ptrofs) :
    ⊢@{iProp «Σ»} SchA.fn_spawnable (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user (fn_name ClientHdr.thread.{g+1})
      (thread_pre (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N γ v bofs)
      (thread_post (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) γ v) := by
  iunfold SchA.fn_spawnable
  iexists (fspec_to_rel (CRIS.ClientA.incr_spec (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) N))
  isplitl []
  · ipure_intro
    have Hbase :
        PartialMap.get?
            (CRIS.ClientA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) N).1
            (fname.funid (fn_name ClientHdr.thread.{g+1})) =
          some (fspec_to_rel (CRIS.ClientA.incr_spec (Γ := Γ)
            («Σ» := «Σ») (α := α) (β := β) (τ := τ) N)) := by
      unfold CRIS.ClientA.sp
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    exact Hclient.1 _ _ Hbase
  · unfold SchA.fspec_spawnable CRIS.ClientA.incr_spec
    iapply SchA.fspec_sch_spawnable
    · intro _ _
      exact CoPset.mem_full
    unfold fspec_imply
    iintro %P1
    iintro %Q1
    iintro %hPQ1
    rcases hPQ1 with ⟨_, rfl, rfl⟩
    iintro %varg
    iintro %arg
    iintro Hpre
    icases Hpre with ⟨%svarg, %sarg, Harg, Hpre⟩
    icases Harg with %Harg
    rcases Harg with ⟨Hvarg, Harg⟩
    iunfold thread_pre in Hpre
    icases Hpre with ⟨%HpreArg, Hres⟩
    rcases HpreArg with ⟨Hsame, Hptr⟩
    iapply own_bupd_intro
    iexists (fun varg arg => iprop(⌜varg =
      (((ClientHdr.ptr_arg_sany bofs)↑) : Any.t.{g+1}) ∧ arg = varg⌝ ∗
      ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2) v ∗
      ClientA.incr_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) 0 N γ bofs))
    iexists (fun vret ret => iprop(⌜vret =
      (((ClientHdr.ret_sany Vundef)↑) : Any.t.{g+1}) ∧ ret = vret⌝ ∗
      ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2)
        (zOfInt (v.down + 2) : ZR.{g+1})))
    isplitl []
    · ipure_intro
      exact ⟨(bofs, v, γ), rfl, rfl⟩
    · isplitl [Hres]
      · isplitl []
        · ipure_intro
          constructor
          · rw [Hvarg, Hptr]
          · rw [Hvarg, Harg, Hsame]
        · iexact Hres
      · iintro %vret
        iintro %ret
        iintro Hpost
        icases Hpost with ⟨%Hret, Hcnt⟩
        rcases Hret with ⟨Hvret, Hret⟩
        iapply own_bupd_intro
        iexists (ClientHdr.ret_sany Vundef)
        iexists (ClientHdr.ret_sany Vundef)
        isplitl []
        · ipure_intro
          constructor
          · exact Hvret
          · rw [Hret, Hvret]
        · letI : SPropBi.synG τ α :=
            (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
          letI : SPropBi.semG τ α (iProp «Σ») β :=
            (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
          iunfold thread_post, interp_cond
          iapply (sl_red _ (iprop(⌜ClientHdr.ret_sany Vundef =
              ClientHdr.ret_sany Vundef ∧
              ClientHdr.ret_sany Vundef = ClientHdr.ret_sany Vundef⌝ ∗
            ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2)
              (zOfInt (v.down + 2) : ZR.{g+1})) : iProp «Σ»)).mpr
          isplitl []
          · ipure_intro
            constructor <;> rfl
          · iexact Hcnt

private theorem counter_incr_atomic_update
    (N : Namespace) (γ : GName) (v : ZR.{g+1})
    (bofs : mblock × ptrofs)
    (K : CRIS.IncrA.IncrValMeta → Any.t.{g+1} → iProp «Σ»)
    (HK : ∀ x_t ret_t,
      iprop(ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2)
          (v • (zOfInt 1 : ZR.{g+1})) ∗
        ClientA.incr_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) 0 N γ bofs) ⊢ K x_t ret_t) :
    iprop(ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2) v ∗
      ClientA.incr_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) 0 N γ bofs) ⊢
      atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (X_pub_s := EventUnit.{g+1}) (X_pub_t := CRIS.IncrA.IncrValMeta)
        1 ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset))
          ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) ∅
        (fun _ : EventUnit.{g+1} => iprop(emp))
        (fun vU : CRIS.IncrA.IncrValMeta =>
          let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ»)
              (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
            (Vint vU.down.down))
        (fun vU (_ret : Any.t.{g+1}) =>
          let _ : memGS «Σ» :=
            subHG_memGS (Γ := Γ) («Σ» := «Σ»)
              (inferInstance : memGS Γ.toGRA)
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
            (Vint (vU.down.down + 1)))
        (fun _ _ => iprop(emp))
        (fun _ x_t _ ret_t => K x_t ret_t) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  letI : incrG «Σ» :=
    subHG_incrG (Γ := Γ) («Σ» := «Σ») (inferInstance : incrG Γ.toGRA)
  let PInv : iProp «Σ» := inv «Σ» α (Γ := Γ) (n := 0) (N .@ "client")
    (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (n := 0) γ bofs)
  let P2 : iProp «Σ» :=
    iprop(ClientA.counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2) v ∗ PInv)
  have hAAcc :
      iprop(PInv ∧ P2) ⊢
      atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (X_pub_s := EventUnit.{g+1}) (X_pub_t := CRIS.IncrA.IncrValMeta)
        1 ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset))
          ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) ∅
        (fun _ : EventUnit.{g+1} => iprop(emp))
        (fun vU : CRIS.IncrA.IncrValMeta =>
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
            (Vint vU.down.down))
        P2
        (fun vU (_ret : Any.t.{g+1}) =>
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
            (Vint (vU.down.down + 1)))
        (fun _ _ => iprop(emp))
        (fun _ x_t _ ret_t => K x_t ret_t) := by
    iintro H
    icases H with ⟨#Hinv, HP2⟩
    have HNclient :
        (↑(N .@ "client") : CoPset) ⊆
          ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) := by
      have hparent := nclose_subseteq N "client"
      have hdisj := ndot_ne_disjoint N (show "client" ≠ "incr" by decide)
      intro p hp
      exact CoPset.in_diff.mpr ⟨hparent p hp, fun h => hdisj p ⟨hp, h⟩⟩
    iapply (Iris.ProofMode.tac_inv_elim
      (PROP := iProp «Σ») (X := Unit) (p := false)
      (Pinv := PInv) (Pin := iprop(emp)) (close := false) (mPclose := none)
      (Pout := fun _ : Unit => GTermSem.t (β := β) 0
        (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) (n := 0) γ bofs))
      (e := iprop(P2 ∗ PInv)) (e' := P2) (e'' := P2)
      (goal := atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (X_pub_s := EventUnit.{g+1}) (X_pub_t := CRIS.IncrA.IncrValMeta)
        1 ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset))
          ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) ∅
        (fun _ : EventUnit.{g+1} => iprop(emp))
        (fun vU : CRIS.IncrA.IncrValMeta =>
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
            (Vint vU.down.down))
        P2
        (fun vU (_ret : Any.t.{g+1}) =>
          mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
            (Vint (vU.down.down + 1)))
        (fun _ _ => iprop(emp))
        (fun _ x_t _ ret_t => K x_t ret_t))
      (Q' := fun _ : Unit =>
        atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (X_pub_s := EventUnit.{g+1}) (X_pub_t := CRIS.IncrA.IncrValMeta)
          1 ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset))
            (((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) \
              (↑(N .@ "client") : CoPset)) ∅
          (fun _ : EventUnit.{g+1} => iprop(emp))
          (fun vU : CRIS.IncrA.IncrValMeta =>
            mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
              (Vint vU.down.down))
          (iprop(GTermSem.t (β := β) 0
              (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (n := 0) γ bofs) ∗
            (emp -∗ P2)) : iProp «Σ»)
          (fun vU (_ret : Any.t.{g+1}) =>
            mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
              (Vint (vU.down.down + 1)))
          (fun _ _ => iprop(emp))
          (fun _ x_t _ ret_t => iprop(GTermSem.t (β := β) 0
              (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (n := 0) γ bofs) ∗
            (emp -∗ K x_t ret_t))))
      (φ := ((0 < 1 ∧
        (↑(N .@ "client") : CoPset) ⊆
          ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) ∧
        ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) ⊆
          ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset))) ∧ True))
      inferInstance (by
        exact ⟨⟨Nat.zero_lt_one, HNclient,
          Iris.Std.LawfulSet.subset_refl⟩, trivial⟩)
      (pfEq := .rfl) (pfPin := BI.sep_mono_right BI.Affine.affine)
      (pf := by
        intro u
        cases u
        iintro H
        icases H with ⟨HP2, HI⟩
        icases HP2 with ⟨Crec, HinvRec⟩
        ihave Hcc := (sl_red (β := β)
          (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (n := 0) γ bofs)
          (ClientA.ccounter (Γ := Γ) («Σ» := «Σ») γ bofs)).mp $$ HI
        iunfold ClientA.ccounter in Hcc
        icases Hcc with ⟨%x, Hpt, CA⟩
        iapply (aacc_intro (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (n := 1)
          (Ew := (↑N : CoPset) \ (↑(N .@ "incr") : CoPset))
          (Eo := ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) \
            (↑(N .@ "client") : CoPset))
          (Ei := ∅)
          (αP_s := fun _ : EventUnit.{g+1} => iprop(emp))
          (αP_t := fun vU : CRIS.IncrA.IncrValMeta =>
            mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
              (Vint vU.down.down))
          (P := (iprop(GTermSem.t (β := β) 0
              (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (n := 0) γ bofs) ∗
            (emp -∗ P2)) : iProp «Σ»))
          (αQ_t := fun vU (_ret : Any.t.{g+1}) =>
            mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
              (Vint (vU.down.down + 1)))
          (αQ_s := fun _ _ => iprop(emp))
          (Q := fun _ x_t _ ret_t => iprop(GTermSem.t (β := β) 0
              (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (n := 0) γ bofs) ∗
            (emp -∗ K x_t ret_t)))
          (HSub := by set_solver))
        iintro %_ _Hemp
        iapply own_bupd_intro
        iexists (ULift.up x : CRIS.IncrA.IncrValMeta)
        isplitl [Hpt]
        · iexact Hpt
        · isplit
          · iintro Hpt'
            iapply (uPred_fupd_intro (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) 1
              ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset))
              (((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) \
                (↑(N .@ "client") : CoPset))
              (iprop(emp ∗ GTermSem.t (β := β) 0
                  (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := 0) γ bofs) ∗
                (emp -∗ P2)) : iProp «Σ»))
            isplitl []
            · iemp_intro
            · isplitl [Hpt' CA]
              · iapply (sl_red (β := β)
                  (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := 0) γ bofs)
                  (ClientA.ccounter (Γ := Γ) («Σ» := «Σ») γ bofs)).mpr
                iunfold ClientA.ccounter
                iexists x
                isplitl [Hpt']
                · iexact Hpt'
                · iexact CA
              · iintro _Hemp
                dsimp [P2]
                isplitl [Crec]
                · iexact Crec
                · iexact HinvRec
          · iintro %ret_t Hpost
            ihave Hupd := ClientA.counter_incr (Γ := Γ) («Σ» := «Σ»)
              (zOfInt 1 : ZR.{g+1}) γ v ((1 : Qp) / 2) x $$ [Crec CA]
            · isplitl [Crec]
              · iexact Crec
              · iunfold ClientA.counter_auth
                iexact CA
            imod Hupd with Hnew
            icases Hnew with ⟨Cnew, CAnew⟩
            iunfold ClientA.counter_auth in CAnew
            iapply own_bupd_intro
            iexists (((PUnit.unit : EventUnit.{g})↑) : Any.t.{g+1})
            isplitl []
            · iemp_intro
            · iapply (uPred_fupd_intro (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) 1
                ((↑N : CoPset) \ (↑(N .@ "incr") : CoPset))
                (((↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) \
                  (↑(N .@ "client") : CoPset))
                (iprop(GTermSem.t (β := β) 0
                    (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) (τ := τ) (n := 0) γ bofs) ∗
                  (emp -∗ K (ULift.up x : CRIS.IncrA.IncrValMeta) ret_t)) :
                    iProp «Σ»))
              isplitl [Hpost CAnew]
              · iapply (sl_red (β := β)
                  (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := 0) γ bofs)
                  (ClientA.ccounter (Γ := Γ) («Σ» := «Σ») γ bofs)).mpr
                iunfold ClientA.ccounter
                iexists (x • (zOfInt 1 : ZR.{g+1}))
                isplitl [Hpost]
                · have h : (x • (zOfInt 1 : ZR.{g+1})).down = x.down + 1 := rfl
                  isimp only [h]
                  iexact Hpost
                · iexact CAnew
              · iintro _Hemp
                iapply (HK (ULift.up x : CRIS.IncrA.IncrValMeta) ret_t)
                isplitl [Cnew]
                · iexact Cnew
                · iunfold ClientA.incr_inv
                  iexact HinvRec))
    isplitl [HP2]
    · dsimp [P2]
      iexact HP2
    · dsimp [PInv]
      iexact Hinv
  iintro H
  icases H with ⟨C, INV⟩
  iunfold ClientA.incr_inv in INV
  iapply (aupd_intro (Γ := Γ) (α := α) (β := β)
    (X_pub_s := EventUnit.{g+1}) (X_pub_t := CRIS.IncrA.IncrValMeta)
    (n := 1) (P := PInv) (P2 := P2)
    (αP_s := fun _ : EventUnit.{g+1} => iprop(emp))
    (αP_t := fun vU : CRIS.IncrA.IncrValMeta =>
      mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
        (Vint vU.down.down))
    (αQ_t := fun vU (_ret : Any.t.{g+1}) =>
      mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
        (Vint (vU.down.down + 1)))
    (αQ_s := fun _ _ => iprop(emp))
    (Ew := (↑N : CoPset) \ (↑(N .@ "incr") : CoPset))
    (Eo := (↑N : CoPset) \ (↑(N .@ "incr") : CoPset)) (Ei := ∅)
    (Q := fun _ x_t _ ret_t => K x_t ret_t)
    hAAcc)
  isplit
  · dsimp [PInv]
    iexact INV
  · dsimp [P2]
    isplitl [C]
    · iexact C
    · dsimp [PInv]
      iexact INV

@[rocq_alias ClientIA.incr_simF]
theorem incr_simF (N : Namespace)
    (sp_user sp : specmap.{g+1} «Σ»)
    (Hsch : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user (↑N : CoPset) ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp)
      (Kt := MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) sp)
      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp)
      (fname.funid (fn_name ClientHdr.thread.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %STATE %WFS %WFT %fs %Hfs
  have Hright := lookup_fnsems_None
    (m1 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name ClientHdr.thread.{g+1}))
    (incrA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ)
      (fname.funid (fn_name ClientHdr.thread.{g+1})) (by decide))
    (memA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp
      (fname.funid (fn_name ClientHdr.thread.{g+1}))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have HfindS := lookup_fnsems_r2
    (m1 := ClientA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp)
    (m2 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    (k := fname.funid (fn_name ClientHdr.thread.{g+1}))
    (v := some (msk_scp CRIS.ClientA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel (CRIS.ClientA.incr_spec (Γ := Γ)
          («Σ» := «Σ») (α := α) (β := β) (τ := τ) N)),
          cfunN (E := crisE.{g+1} «Σ»)
            (fntyp SAny.t.{g} SAny.t.{g})
            (CRIS.ClientA.incr_sfun («Σ» := «Σ»)))))
    (clientA_fnsems_lookup_thread (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp)
    Hright
  rw [sandbox_fnsemmap_lookup, HfindS] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (msk_real (msk_scp CRIS.ClientI.scopes msk_true),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fntyp SAny.t.{g} SAny.t.{g})
          (CRIS.ClientI.thread_sfun («Σ» := «Σ»)))))
  isplitl []
  · ipure_intro
    have HfindT := lookup_fnsems_r2
      (m1 := ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ))
      (m2 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) ★
          MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
      (k := fname.funid (fn_name ClientHdr.thread.{g+1}))
      (v := some (msk_real (msk_scp CRIS.ClientI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, cfunU (E := crisE.{g+1} «Σ»)
            (fntyp SAny.t.{g} SAny.t.{g})
            (CRIS.ClientI.thread_sfun («Σ» := «Σ»)))))
      (clientI_fnsems_lookup_thread (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))
      Hright
    rw [sandbox_fnsemmap_lookup, HfindT]
    rfl
  · _cStart_fun_body
    rename_i arg
    irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp STATE) => IST
    cStepsS
    iintro %x
    rcases x with ⟨⟨stid, mtid⟩, bofs, v, γ⟩
    cStepsS
    iintro %varg
    cStepsS
    iintro ASM
    iunfold CRIS.ClientA.incr_spec, SchA.fspec_sch, fspec_winv,
      fspec_mk in ASM
    icases ASM with ⟨WINV, ASM⟩
    icases ASM with ⟨Htid, ASM⟩
    icases ASM with ⟨%Hvarg, ASM⟩
    icases ASM with ⟨C, INV⟩
    iunfold ClientA.incr_inv in INV
    ihave #INVp := INV
    rcases Hvarg with ⟨Hvarg, Harg⟩
    subst varg
    subst arg
    cStepsS
    cStepsT
    unfold CRIS.ClientA.incr_sfun CRIS.ClientA.incr
      CRIS.ClientI.thread_sfun CRIS.ClientI.thread
    letI hArg : COptionNorm
        (SAny.downcast (T := List val.{g})
          (ClientHdr.ptr_arg_sany bofs))
        (some [Vptr bofs]) := ⟨by
      simp [ClientHdr.ptr_arg_sany, SAny.upcast_downcast]⟩
    _atomicRewriteS (rw [hArg.eq])
    cNormS
    cNormS
    _atomicRewriteT (rw [hArg.eq])
    cNormT
    cNormT
    have HYieldSpBase :
        PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp_user (↑N : CoPset)).1
          (fname.funid (fn_name SchHdr.yield.{g})) =
          some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      unfold SchA.sp
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    have HYieldSp :
        PartialMap.get? sp.1 (fname.funid (fn_name SchHdr.yield.{g})) =
          fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      exact Hsch.1 _ _ HYieldSpBase
    have HNoYieldSpecT :
        PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
          (fname.funid (fn_name SchHdr.yield.{g})) = none := by
      exact Iris.Std.lookup_empty
    iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
      (Ew := ∅) (E := ∅) (Ew' := (↑N : CoPset)) (E' := (↑N : CoPset)))
    isplitl [WINV]
    · iexact WINV
    · rw [Iris.Std.LawfulSet.union_empty_left]
      iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (Es := (↑N : CoPset)) (g := ibot) (mtid := mtid)
        (stid := stid))
      · exact HYieldSp
      · exact HNoYieldSpecT
      · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
      · isplitl [IST]
        · iexact IST
        · isplitl [Htid]
          · iexact Htid
          · iintro IST
            iintro Htid
            have HNoIncrSpecT :
                PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                  (fname.funid (fn_name IncrHdr.incr.{g+1})) = none := by
              exact Iris.Std.lookup_empty
            letI : COptionNorm
                (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                  (fname.funid (fn_name IncrHdr.incr.{g+1}))) none :=
              ⟨HNoIncrSpecT⟩
            letI cMaskPassIncr :
                CMaskPass
                  (msk_real (msk_scp CRIS.ClientI.scopes
                    (msk_true («Σ» := «Σ»))))
                  (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                    Any.t.{g+1}
                    (callE.Call (fn_name IncrHdr.incr.{g+1})
                      ((([ClientHdr.val_lift (Vptr bofs)] :
                        List val.{g+1})↑) : Any.t.{g+1}))) :=
              { eq := by
                  simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq] }
            letI : memGS «Σ» :=
              subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
            letI : incrG «Σ» :=
              subHG_incrG (Γ := Γ) («Σ» := «Σ») (inferInstance : incrG Γ.toGRA)
            cNormT
            iapply wsim_tau_tgt
            _atomicRewriteT
              (unfold SModTr.HoareCall; rw [HNoIncrSpecT])
            cNormT
            cNormT
            have HfindIncr := mi_fl_tgt_lookup_incr (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) sp
            iapply wsim_inline_tgt
            · exact HfindIncr
            unfold SB.sandbox_body
            dsimp only [Prod.fst, Prod.snd]
            unfold SModTr.trans_fnsem SModTr.HoareFun
            try unfold fsp_some
            dsimp only
            try unfold SModTr.takeFSpec
            try unfold SModTr.takeAny
            try unfold SModTr.chooseAny
            try unfold SModTr.triggerAssume
            try unfold SModTr.triggerGuarantee
            unfold CRIS.IncrA.incr
            cNormT
            iapply wsim_tau_tgt
            have HcallIncrYield :
                (msk_scp CRIS.IncrA.scopes (msk_true («Σ» := «Σ»)))
                  Any.t.{g+1}
                  (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                    Any.t.{g+1}
                    (callE.Call (fn_name SchHdr.yield.{g}) Sch.yieldArg)) =
                  true := by
              simp [msk_scp, msk_true, subevent_call_cris_eq]
            have HNIncr : (↑(N .@ "incr") : CoPset) ⊆ (↑N : CoPset) := by
              exact nclose_subseteq N "incr"
            iapply (atomic_i_funsem (Γ := Γ) (α := α) (β := β) (τ := τ)
              (N := N .@ "incr")
              (x_t := (ULift.up bofs : CRIS.IncrA.IncrArgMeta))
              (mtid := mtid) (stid := stid)
              (Hsps := HYieldSp) (Hspt := HNoYieldSpecT)
              (Himg := msk_scp_true_img CRIS.IncrA.scopes)
              (Hcall := HcallIncrYield) (HN := HNIncr))
            isplitl [IST]
            · iexact IST
            · isplitl [Htid]
              · iexact Htid
              · isplitl []
                · ipure_intro
                  simp [ClientHdr.val_lift]
                · iexists 1
                  iapply (counter_incr_atomic_update (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) (τ := τ)
                    (N := N) (γ := γ) (v := v) (bofs := bofs))
                  · iintro %x_t %ret_t C
                    icases C with ⟨C, INV1⟩
                    iintro IST Htid Hret
                    ipure Hret
                    subst ret_t
                    cStepsT
                    iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) (τ := τ) (Es := (↑N : CoPset))
                      (g := ibot) (mtid := mtid) (stid := stid))
                    · exact HYieldSp
                    · exact HNoYieldSpecT
                    · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                    · isplitl [IST]
                      · iexact IST
                      · isplitl [Htid]
                        · iexact Htid
                        · iintro IST
                          iintro Htid
                          cNormT
                          iapply wsim_tau_tgt
                          _atomicRewriteT
                            (unfold SModTr.HoareCall; rw [HNoIncrSpecT])
                          cNormT
                          cNormT
                          iapply wsim_inline_tgt
                          · exact HfindIncr
                          unfold SB.sandbox_body
                          dsimp only [Prod.fst, Prod.snd]
                          unfold SModTr.trans_fnsem SModTr.HoareFun
                          try unfold fsp_some
                          dsimp only
                          try unfold SModTr.takeFSpec
                          try unfold SModTr.takeAny
                          try unfold SModTr.chooseAny
                          try unfold SModTr.triggerAssume
                          try unfold SModTr.triggerGuarantee
                          unfold CRIS.IncrA.incr
                          cNormT
                          iapply wsim_tau_tgt
                          iapply (atomic_i_funsem (Γ := Γ) (α := α)
                            (β := β) (τ := τ)
                            (N := N .@ "incr")
                            (x_t := (ULift.up bofs : CRIS.IncrA.IncrArgMeta))
                            (mtid := mtid) (stid := stid)
                            (Hsps := HYieldSp) (Hspt := HNoYieldSpecT)
                            (Himg := msk_scp_true_img CRIS.IncrA.scopes)
                            (Hcall := HcallIncrYield) (HN := HNIncr))
                          isplitl [IST]
                          · iexact IST
                          · isplitl [Htid]
                            · iexact Htid
                            · isplitl []
                              · ipure_intro
                                simp [ClientHdr.val_lift]
                              · iexists 1
                                iapply (counter_incr_atomic_update
                                  (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                                  (τ := τ) (N := N) (γ := γ)
                                  (v := v • (zOfInt 1 : ZR.{g+1}))
                                  (bofs := bofs))
                                · iintro %x_t2 %ret_t2 C
                                  iintro IST Htid Hret
                                  ipure Hret
                                  subst ret_t2
                                  cStepsT
                                  iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                                    (α := α) (β := β) (τ := τ)
                                    (Es := (↑N : CoPset)) (g := ibot)
                                    (mtid := mtid) (stid := stid))
                                  · exact HYieldSp
                                  · exact HNoYieldSpecT
                                  · simp [msk_real, msk_scp, msk_true,
                                      subevent_call_cris_eq]
                                  · isplitl [IST]
                                    · iexact IST
                                    · isplitl [Htid]
                                      · iexact Htid
                                      · iintro IST
                                        iintro Htid
                                        cNormT
                                        iapply wsim_yield_src
                                        let retS : Any.t.{g+1} :=
                                          (((ClientHdr.ret_sany
                                            (ClientHdr.val_shrink Vundef))↑) :
                                            Any.t.{g+1})
                                        let retA : Any.t.{g+1} :=
                                          (((ClientHdr.ret_sany Vundef)↑) :
                                            Any.t.{g+1})
                                        cForceS retS
                                        dsimp [ClientA.incr_spec, SchA.fspec_sch,
                                          fspec_winv, fspec_mk]
                                        iapply (wsim_guarantee_src_WP
                                          (Γ := Γ) (α := α) (β := β)
                                          (P := iprop(winv (Γ := Γ) («Σ» := «Σ»)
                                            (α := α) (β := β)
                                            ((↑N : CoPset), (↑N : CoPset)) ∗
                                            SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                              (α := α) (β := β) (τ := τ) mtid stid ∗
                                            ⌜retS = retA ∧ retS = retS⌝ ∗
                                            ClientA.counter (Γ := Γ) («Σ» := «Σ»)
                                              γ ((1 : Qp) / 2)
                                              (zOfInt (v.down + 2) : ZR.{g+1})))
                                          (Ew := (↑N : CoPset))
                                          (E := (↑N : CoPset)))
                                        · exact Iris.Std.LawfulSet.subset_refl
                                        · exact Iris.Std.LawfulSet.subset_refl
                                        · isplitl [Htid C]
                                          · dsimp [WP_remainder, WP.remainder]
                                            isplitl [Htid]
                                            · iexact Htid
                                            · isplitl []
                                              · ipure_intro
                                                constructor <;> rfl
                                              · icases C with ⟨C, _INV2⟩
                                                have hCounter :
                                                    (((v • (zOfInt 1 :
                                                      ZR.{g+1})) •
                                                      (zOfInt 1 : ZR.{g+1})) =
                                                      (zOfInt (v.down + 2) :
                                                      ZR.{g+1})) := by
                                                  apply ULift.ext
                                                  change v.down + 1 + 1 = v.down + 2
                                                  omega
                                                ieval (rewrite [hCounter]) in C
                                                iexact C
                                          · cStepsS
                                            iapply wsim_ret
                                            iunfold ist_with_eq
                                            isplitl []
                                            · ipure_intro
                                              rfl
                                            · iexact IST
                                · isplitl [C]
                                  · iexact C
                                  · iexact INV1
                  · isplitl [C]
                    · iexact C
                    · iunfold ClientA.incr_inv
                      iexact INVp

@[rocq_alias ClientIA.main_simF]
theorem main_simF (N : Namespace)
    (sp_user sp : specmap.{g+1} «Σ»)
    (Hclient : CRIS.ClientA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N ⊆ sp_user)
    (Hsch : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user (↑N : CoPset) ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp)
      (Kt := MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) sp)
      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp)
      fname.entry := by
  iunfold ISim.sim_fun
  iintro %STATE %WFS %WFT %fs %Hfs
  have Hright := lookup_fnsems_None
    (m1 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (m2 := MemA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp)
    (k := fname.entry)
    (incrA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) fname.entry (by decide))
    (memA_fnsems_lookup_none (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp fname.entry
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have HfindS := lookup_fnsems_r2
    (m1 := ClientA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp)
    (m2 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ★
        MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    (k := fname.entry)
    (v := some (msk_scp CRIS.ClientA.scopes msk_true,
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
        (fsp_some (fspec_to_rel (SchA.fspec_sch (Γ := Γ)
          («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (↑N : CoPset) fspec_trivial)),
          CRIS.ClientA.main («Σ» := «Σ»))))
    (clientA_fnsems_lookup_main (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) N sp)
    Hright
  rw [sandbox_fnsemmap_lookup, HfindS] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (msk_real (msk_scp CRIS.ClientI.scopes msk_true),
      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ»)
        (none, CRIS.ClientI.main («Σ» := «Σ»))))
  isplitl []
  · ipure_intro
    have HfindT := lookup_fnsems_r2
      (m1 := ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ))
      (m2 := IncrA (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) ★
          MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
      (k := fname.entry)
      (v := some (msk_real (msk_scp CRIS.ClientI.scopes msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, CRIS.ClientI.main («Σ» := «Σ»))))
      (clientI_fnsems_lookup_main (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ))
      Hright
    rw [sandbox_fnsemmap_lookup, HfindT]
    rfl
  · _cStart_fun_body
    rename_i arg
    irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp STATE) => IST
    cStepsS
    iintro %x
    rcases x with ⟨⟨stid, mtid⟩, xmeta⟩
    cases xmeta
    cStepsS
    iintro %varg
    cStepsS
    iintro ASM
    iunfold SchA.fspec_sch, fspec_winv, fspec_trivial, fspec_mk in ASM
    icases ASM with ⟨WINV, ASM⟩
    icases ASM with ⟨Htid, Harg⟩
    ipure Harg
    subst varg
    cStepsS
    cStepsT
    unfold CRIS.ClientA.main CRIS.ClientI.main
    cStepsS
    cStepsT
    have HYieldSpBase :
        PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) sp_user (↑N : CoPset)).1
          (fname.funid (fn_name SchHdr.yield.{g})) =
          some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      unfold SchA.sp
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      rw [Iris.Std.lookup_insert]
    have HYieldSp :
        PartialMap.get? sp.1 (fname.funid (fn_name SchHdr.yield.{g})) =
          fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (↑N : CoPset))) := by
      exact Hsch.1 _ _ HYieldSpBase
    have HNoYieldSpecT :
        PartialMap.get? (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
          (fname.funid (fn_name SchHdr.yield.{g})) = none := by
      exact Iris.Std.lookup_empty
    iapply (wsim_init_winv (Γ := Γ) (α := α) (β := β)
      (Ew := ∅) (E := ∅) (Ew' := (↑N : CoPset)) (E' := (↑N : CoPset)))
    isplitl [WINV]
    · iexact WINV
    · rw [Iris.Std.LawfulSet.union_empty_left]
      iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) (Es := (↑N : CoPset)) (g := ibot) (mtid := mtid)
        (stid := stid))
      · exact HYieldSp
      · exact HNoYieldSpecT
      · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
      · isplitl [IST]
        · iexact IST
        · isplitl [Htid]
          · iexact Htid
          · iintro IST
            iintro Htid
            cNormS
            iapply wsim_yield_src
            cStepsT
            have HNoMemAllocSpecT :
                PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                  (fname.funid (fn_name MemHdr.alloc.{g+1})) = none := by
              change PartialMap.get?
                (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                (fname.funid (fn_name MemHdr.alloc.{g+1})) = none
              exact Iris.Std.lookup_empty
            letI : COptionNorm
                (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
                  (fname.funid (fn_name MemHdr.alloc.{g+1}))) none :=
              ⟨HNoMemAllocSpecT⟩
            letI : memGS «Σ» :=
              subHG_memGS (Γ := Γ) («Σ» := «Σ»)
                (inferInstance : memGS Γ.toGRA)
            letI cMaskPassAlloc :
                CMaskPass
                  (msk_real (msk_scp CRIS.ClientI.scopes
                    (msk_true («Σ» := «Σ»))))
                  (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
                    Any.t.{g+1}
                    (callE.Call (fn_name MemHdr.alloc.{g+1})
                      ((([Vint (Int.ofNat 1)] : List val.{g+1})↑) :
                        Any.t.{g+1}))) :=
              { eq := by
                  simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq] }
            _atomicRewriteT
              (unfold SModTr.HoareCall; rw [HNoMemAllocSpecT])
            cNormT
            try unfold SModTr.triggerCall
            try unfold itreeS.trigger
            try unfold ITree.trigger
            try unfold itreeS.vis
            rw [SBRed.vis]
            simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq, SBRed.ret]
            iapply (MemTactics.wsim_mem_alloc (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) (sp := sp) (sz := 1)
              (msk := memA_mask («Σ» := «Σ»)))
            · exact mi_fl_tgt_lookup_mem_alloc (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) sp
            · exact memA_mask_img («Σ» := «Σ»)
            · exact mem_alloc_one_size
            · iintro %blk
              iintro Hpts
              simp [Any.upcast_downcast]
              cStepsT
              cNormS
              iapply wsim_choose_src
              iexists (ULift.up (Vptr (blk, 0) : val.{g+1}))
              cNormS
              cNormT
              iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) (Es := (↑N : CoPset))
                (g := ibot) (mtid := mtid) (stid := stid))
              · exact HYieldSp
              · exact HNoYieldSpecT
              · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
              · isplitl [IST]
                · iexact IST
                · isplitl [Htid]
                  · iexact Htid
                  · iintro IST
                    iintro Htid
                    cNormT
                    letI hPtr :
                        COptionNorm (pargs [Tptr] [Vptr (blk, 0)])
                          (some (ULift.up (blk, 0))) := ⟨rfl⟩
                    _atomicRewriteT (rw [hPtr.eq])
                    cStepsT
                    have HNoMemStoreSpecT :
                        PartialMap.get?
                            ((∅ : specmap.{g+1} «Σ»).1)
                            (fname.funid (fn_name MemHdr.store.{g+1})) =
                          none := by
                      change PartialMap.get?
                        (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                        (fname.funid (fn_name MemHdr.store.{g+1})) = none
                      exact Iris.Std.lookup_empty
                    letI : COptionNorm
                        (PartialMap.get?
                          ((∅ : specmap.{g+1} «Σ»).1)
                          (fname.funid (fn_name MemHdr.store.{g+1}))) none :=
                      ⟨HNoMemStoreSpecT⟩
                    letI cMaskPassStore :
                        CMaskPass
                          (msk_real (msk_scp CRIS.ClientI.scopes
                            (msk_true («Σ» := «Σ»))))
                          (subevent (E := callE.{g+1})
                            (F := crisE.{g+1} «Σ») Any.t.{g+1}
                            (callE.Call (fn_name MemHdr.store.{g+1})
                              ((([Vptr (blk, 0), Vint 0] : List val.{g+1})↑) :
                                Any.t.{g+1}))) :=
                      { eq := by
                          simp [msk_real, msk_scp, msk_true,
                            subevent_call_cris_eq] }
                    cNormT
                    iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) (τ := τ) (Es := (↑N : CoPset))
                      (g := ibot) (mtid := mtid) (stid := stid))
                    · exact HYieldSp
                    · exact HNoYieldSpecT
                    · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                    · isplitl [IST]
                      · iexact IST
                      · isplitl [Htid]
                        · iexact Htid
                        · iintro IST
                          iintro Htid
                          cNormT
                          iapply wsim_tau_tgt
                          _atomicRewriteT
                            (unfold SModTr.HoareCall; rw [HNoMemStoreSpecT])
                          cNormT
                          try unfold SModTr.triggerCall
                          try unfold itreeS.trigger
                          try unfold ITree.trigger
                          try unfold itreeS.vis
                          rw [SBRed.vis]
                          simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq, SBRed.ret]
                          have HfindStore :=
                            mi_fl_tgt_lookup_mem_store (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ) sp
                          ihave Hpt :
                              mem_points_to_singleton («Σ» := «Σ») (blk, 0)
                                (DFrac.own (1 : Qp)) Vundef $$ [Hpts]
                          · iapply (mem_points_to_singleton_of_singleton («Σ» := «Σ»)
                              (loc := (blk, 0))
                              (q := DFrac.own (1 : Qp)) (v := Vundef))
                            iexact Hpts
                          iapply (MemTactics.wsim_mem_store (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ)
                            (fl_s := sandbox_fnsemmap (Mod.fnsems
                              (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                                (τ := τ) N sp)))
                            (fl_t := sandbox_fnsemmap (Mod.fnsems
                              (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                                (τ := τ) sp)))
                            (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
                              (β := β) (τ := τ) N sp STATE)
                            (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ) N sp STATE))
                            (ps := true) (pt := true) (sp := sp)
                            (b := blk) (ofs := 0) (v := Vint 0) (v' := Vundef)
                            (k_s := _) (k_t := _)
                            (E1 := (↑N : CoPset)) (E2 := (↑N : CoPset))
                            (grel := ibot) (msk := memA_mask («Σ» := «Σ»))
                            HfindStore (memA_mask_img («Σ» := «Σ»))) $$ Hpt [-]
                          iintro Hpts0
                          cNormT
                          iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) (Es := (↑N : CoPset))
                            (g := ibot) (mtid := mtid) (stid := stid))
                          · exact HYieldSp
                          · exact HNoYieldSpecT
                          · simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq]
                          · isplitl [IST]
                            · iexact IST
                            · isplitl [Htid]
                              · iexact Htid
                              · iintro IST
                                iintro Htid
                                cNormS
                                iapply wsim_yield_src
                                letI : incrG «Σ» :=
                                  subHG_incrG (Γ := Γ) («Σ» := «Σ»)
                                    (inferInstance : incrG Γ.toGRA)
                                have HcounterValid :
                                    ✓ ((ULift.up
                                        (●F (zOfInt (0 : Int) : ZR.{g+1}) :
                                          IncrInnerRA.{g+1}) : IncrRA.{g+1}) •
                                      (ULift.up
                                        (◯F (zOfInt (0 : Int) : ZR.{g+1}) :
                                          IncrInnerRA.{g+1}) : IncrRA.{g+1})) := by
                                  change ✓ (((●F (zOfInt (0 : Int) : ZR.{g+1}) :
                                    IncrInnerRA.{g+1}) •
                                    (◯F (zOfInt (0 : Int) : ZR.{g+1}) :
                                      IncrInnerRA.{g+1})) : IncrInnerRA.{g+1})
                                  exact Iris.Discrete.FracAuth.valid (F := Qp) (A := ZR.{g+1})
                                    (a := (zOfInt (0 : Int) : ZR.{g+1})) trivial
                                imod (own_alloc («Σ» := «Σ») (A := IncrRA.{g+1})
                                  (a := ((ULift.up
                                      (●F (zOfInt (0 : Int) : ZR.{g+1}) :
                                        IncrInnerRA.{g+1}) : IncrRA.{g+1}) •
                                    (ULift.up
                                      (◯F (zOfInt (0 : Int) : ZR.{g+1}) :
                                        IncrInnerRA.{g+1}) : IncrRA.{g+1})))
                                  HcounterValid) as (γc) Hcounter
                                ieval (rewrite [own_op]) in Hcounter
                                icases Hcounter with ⟨A, F⟩
                                ihave HccBody :
                                    GTermSem.t (β := β) 0
                                      (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ»)
                                        (α := α) (β := β) (τ := τ) (n := 0)
                                        γc (blk, 0)) $$ [Hpts0 A]
                                · iapply (sl_red (β := β)
                                    (ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ»)
                                      (α := α) (β := β) (τ := τ) (n := 0)
                                      γc (blk, 0))
                                    (ClientA.ccounter (Γ := Γ) («Σ» := «Σ»)
                                      γc (blk, 0))).mpr
                                  iunfold ClientA.ccounter
                                  iexists (zOfInt 0 : ZR.{g+1})
                                  isplitl [Hpts0]
                                  · iexact Hpts0
                                  · iexact A
                                imod (inv_alloc (Γ := Γ) («Σ» := «Σ») (α := α)
                                  (β := β)
                                  (p := ClientA.syn_ccounter (Γ := Γ) («Σ» := «Σ»)
                                    (α := α) (β := β) (τ := τ) (n := 0)
                                    γc (blk, 0))
                                  (m := 1) (E := (↑N : CoPset))
                                  (Ew := (↑N : CoPset)) (N := N .@ "client")
                                  (Nat.zero_lt_one) (nclose_subseteq N "client")) $$
                                  HccBody with Hinv
                                ihave #HinvP := Hinv
                                ihave Ffull : ClientA.counter (Γ := Γ) («Σ» := «Σ»)
                                    γc (1 : Qp) (zOfInt 0 : ZR.{g+1}) $$ [F]
                                · iunfold ClientA.counter
                                  iexact F
                                ieval (rewrite [← Qp.half_half]) in Ffull
                                have hZeroOp :
                                    ((zOfInt 0 : ZR.{g+1}) •
                                      (zOfInt 0 : ZR.{g+1})) =
                                    (zOfInt 0 : ZR.{g+1}) := by
                                  rfl
                                ieval (rewrite [← hZeroOp]) in Ffull
                                ihave Fpair :=
                                  (ClientA.counter_op (Γ := Γ) («Σ» := «Σ»)
                                    (γ := γc) (v1 := (zOfInt 0 : ZR.{g+1}))
                                    (q1 := ((1 : Qp) / 2))
                                    (v2 := (zOfInt 0 : ZR.{g+1}))
                                    (q2 := ((1 : Qp) / 2))).mpr $$ Ffull
                                icases Fpair with ⟨F1, F2⟩
                                have HSpawnSpBase :
                                    PartialMap.get? (SchA.sp (Γ := Γ) («Σ» := «Σ»)
                                        (α := α) (β := β) (τ := τ) sp_user
                                        (↑N : CoPset)).1
                                      (fname.funid (fn_name SchHdr.spawn.{g})) =
                                      some (fspec_to_rel (SchA.spawn_spec (Γ := Γ)
                                        («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                                        sp_user)) := by
                                  unfold SchA.sp
                                  rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                  rw [Iris.Std.lookup_insert_ne (by decide)]
                                  rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                  rw [Iris.Std.lookup_insert]
                                have HSpawnSp :
                                    PartialMap.get? sp.1
                                      (fname.funid (fn_name SchHdr.spawn.{g})) =
                                      fsp_some (fspec_to_rel (SchA.spawn_spec
                                        (Γ := Γ) («Σ» := «Σ») (α := α)
                                        (β := β) (τ := τ) sp_user)) := by
                                  exact Hsch.1 _ _ HSpawnSpBase
                                letI : COptionNorm
                                    (PartialMap.get? sp.1
                                      (fname.funid (fn_name SchHdr.spawn.{g})))
                                    (some (fspec_to_rel (SchA.spawn_spec
                                      (Γ := Γ) («Σ» := «Σ») (α := α)
                                      (β := β) (τ := τ) sp_user))) :=
                                  ⟨HSpawnSp⟩
                                have HThreadSpBase :
                                    PartialMap.get? (CRIS.ClientA.sp (Γ := Γ)
                                        («Σ» := «Σ») (α := α) (β := β)
                                        (τ := τ) N).1
                                      (fname.funid (fn_name ClientHdr.thread.{g+1})) =
                                      some (fspec_to_rel (CRIS.ClientA.incr_spec
                                        (Γ := Γ) («Σ» := «Σ») (α := α)
                                        (β := β) (τ := τ) N)) := by
                                  unfold CRIS.ClientA.sp
                                  rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                  rw [Iris.Std.lookup_insert]
                                have HThreadSp :
                                    PartialMap.get? sp_user.1
                                        (fname.funid (fn_name ClientHdr.thread.{g+1})) =
                                      fsp_some (fspec_to_rel (CRIS.ClientA.incr_spec
                                        (Γ := Γ) («Σ» := «Σ») (α := α)
                                        (β := β) (τ := τ) N)) := by
                                  exact Hclient.1 _ _ HThreadSpBase
                                have HNoSpawnSpecT :
                                    PartialMap.get?
                                        ((∅ : specmap.{g+1} «Σ»).1)
                                        (fname.funid (fn_name SchHdr.spawn.{g})) =
                                      none := by
                                  change PartialMap.get?
                                    (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
                                    (fname.funid (fn_name SchHdr.spawn.{g})) = none
                                  exact Iris.Std.lookup_empty
                                letI : COptionNorm
                                    (PartialMap.get?
                                      ((∅ : specmap.{g+1} «Σ»).1)
                                      (fname.funid (fn_name SchHdr.spawn.{g})))
                                    none := ⟨HNoSpawnSpecT⟩
                                unfold Sch.spawn
                                cStepsS
                                simp [SModTr.HoareCall, HSpawnSp,
                                  SModTr.omask_check, fsp_some]
                                let spawnMeta :
                                    (SAny.t.{g} → SAny.t.{g} → iProp «Σ») ×
                                      SchPost.{g} α :=
                                  (thread_pre (Γ := Γ) («Σ» := «Σ») (α := α)
                                    (β := β) (τ := τ) N γc (zOfInt 0 : ZR.{g+1})
                                    (blk, 0),
                                    thread_post (Γ := Γ) («Σ» := «Σ») (α := α)
                                      (β := β) (τ := τ) γc
                                      (zOfInt 0 : ZR.{g+1}))
                                cForceS spawnMeta
                                cForceS (((fn_name ClientHdr.thread.{g+1},
                                  ClientHdr.arg_sany (Vptr (blk, 0) : val.{g+1}))↑) :
                                  Any.t.{g+1})
                                cStepsS
                                cForceS
                                isplitl [F1]
                                · dsimp [SchA.spawn_spec, fspec_mk]
                                  iexists (ClientHdr.ptr_arg_sany (blk, 0))
                                  iexists (ClientHdr.ptr_arg_sany (blk, 0))
                                  iexists (fn_name ClientHdr.thread.{g+1})
                                  isplitl []
                                  · ipure_intro
                                    constructor <;> rfl
                                  · isplitl []
                                    · dsimp [spawnMeta]
                                      iapply (f_spawnable (Γ := Γ) («Σ» := «Σ»)
                                        (α := α) (β := β) (τ := τ) N sp_user
                                        Hclient γc (zOfInt 0 : ZR.{g+1}) (blk, 0))
                                    · dsimp [spawnMeta, thread_pre]
                                      isplitl []
                                      · ipure_intro
                                        constructor <;> rfl
                                      · isplitl [F1]
                                        · iexact F1
                                        · iexact HinvP
                                · cNormS
                                  cStepsT
                                  letI : CMaskPass
                                      (msk_real (msk_scp CRIS.ClientI.scopes
                                        (msk_true («Σ» := «Σ»))))
                                      (subevent (E := callE.{g+1})
                                        (F := crisE.{g+1} «Σ») Any.t.{g+1}
                                        (callE.Call (fn_name SchHdr.spawn.{g})
                                          (((fn_name ClientHdr.thread.{g+1},
                                            ClientHdr.ptr_arg_sany (blk, 0))↑) :
                                            Any.t.{g+1}))) :=
                                    { eq := by
                                        simp [msk_real, msk_scp, msk_true,
                                          subevent_call_cris_eq] }
                                  cNormS
                                  cNormS
                                  _atomicRewriteT
                                    (unfold SModTr.HoareCall;
                                      rw [HNoSpawnSpecT])
                                  cNormT
                                  cNormT
                                  iapply wsim_call
                                  isplitl [IST]
                                  · iexact IST
                                  · iintro %retSpawn1
                                    iintro IST
                                    letI : CMaskPass
                                        (msk_scp CRIS.ClientA.scopes
                                          (msk_true («Σ» := «Σ»)))
                                        (subevent (E := coreE.{g+1})
                                          (F := crisE.{g+1} «Σ») Any.t.{g+1}
                                          (coreE.Take Any.t.{g+1})) :=
                                      { eq := by
                                          simp [msk_scp, msk_true, SB.msk_default,
                                            subevent_core_cris_eq] }
                                    cNormS
                                    cNormS
                                    iapply wsim_take_src
                                    iintro %vretSpawn1
                                    cNormS
                                    let PpostSpawn1 : iProp «Σ» :=
                                      (SchA.spawn_spec (Γ := Γ) («Σ» := «Σ»)
                                        (α := α) (β := β) (τ := τ) sp_user).postcond
                                        spawnMeta vretSpawn1 retSpawn1
                                    let evAssumeSpawn1 :
                                        crisE.{g+1} «Σ» EventUnit.{g+1} :=
                                      subevent (E := agE.{g+1} «Σ»)
                                        (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                                        (agE.Assume PpostSpawn1)
                                    letI : CMaskPass
                                        (msk_scp CRIS.ClientA.scopes
                                          (msk_true («Σ» := «Σ»)))
                                        evAssumeSpawn1 :=
                                      { eq := by
                                          simp [evAssumeSpawn1, PpostSpawn1, msk_scp,
                                            msk_true, SB.msk_default,
                                            subevent_ag_cris_eq] }
                                    cNormS
                                    iapply wsim_assume_src
                                    iintro ASMSpawn1
                                    iunfold SchA.spawn_spec in ASMSpawn1
                                    icases ASMSpawn1 with ⟨%tid1, HPureSpawn1, TKN1⟩
                                    icases HPureSpawn1 with %HPureSpawn1
                                    rcases HPureSpawn1 with ⟨HvretSpawn1, HretSpawn1⟩
                                    have HretDownSpawn1 :
                                        Any.downcast (T := SchNat.{g}) retSpawn1 =
                                          some (ULift.up tid1) := by
                                      rw [HretSpawn1]
                                      exact Any.upcast_downcast
                                        (ULift.up tid1 : SchNat.{g})
                                    have HvretDownSpawn1 :
                                        Any.downcast (T := SchNat.{g}) vretSpawn1 =
                                          some (ULift.up tid1) := by
                                      rw [HvretSpawn1]
                                      exact Any.upcast_downcast
                                        (ULift.up tid1 : SchNat.{g})
                                    letI : COptionNorm
                                        (Any.downcast (T := SchNat.{g}) retSpawn1)
                                        (some (ULift.up tid1)) := ⟨HretDownSpawn1⟩
                                    letI : COptionNorm
                                        (Any.downcast (T := SchNat.{g}) vretSpawn1)
                                        (some (ULift.up tid1)) := ⟨HvretDownSpawn1⟩
                                    cStepsS
                                    cStepsT
                                    _atomicRewriteS (rw [HvretDownSpawn1])
                                    _atomicRewriteT (rw [HretDownSpawn1])
                                    cNormS
                                    cNormT
                                    iapply (wsim_yield_tgt_ir (Γ := Γ) («Σ» := «Σ»)
                                      (α := α) (β := β) (τ := τ)
                                      (Es := (↑N : CoPset)) (g := ibot)
                                      (mtid := mtid) (stid := stid))
                                    · exact HYieldSp
                                    · exact HNoYieldSpecT
                                    · simp [msk_real, msk_scp, msk_true,
                                        subevent_call_cris_eq]
                                    · isplitl [IST]
                                      · iexact IST
                                      · isplitl [Htid]
                                        · iexact Htid
                                        · iintro IST
                                          iintro Htid
                                          iapply wsim_yield_src
                                          cStepsS
                                          simp [SModTr.HoareCall, HSpawnSp,
                                            SModTr.omask_check, fsp_some]
                                          cForceS spawnMeta
                                          cForceS (((fn_name ClientHdr.thread.{g+1},
                                            ClientHdr.arg_sany
                                              (Vptr (blk, 0) : val.{g+1}))↑) :
                                            Any.t.{g+1})
                                          cStepsS
                                          cForceS
                                          isplitl [F2]
                                          · dsimp [SchA.spawn_spec, fspec_mk]
                                            iexists (ClientHdr.ptr_arg_sany (blk, 0))
                                            iexists (ClientHdr.ptr_arg_sany (blk, 0))
                                            iexists (fn_name ClientHdr.thread.{g+1})
                                            isplitl []
                                            · ipure_intro
                                              constructor <;> rfl
                                            · isplitl []
                                              · dsimp [spawnMeta]
                                                iapply (f_spawnable (Γ := Γ)
                                                  («Σ» := «Σ») (α := α) (β := β)
                                                  (τ := τ) N sp_user Hclient γc
                                                  (zOfInt 0 : ZR.{g+1}) (blk, 0))
                                              · dsimp [spawnMeta, thread_pre]
                                                isplitl []
                                                · ipure_intro
                                                  constructor <;> rfl
                                                · isplitl [F2]
                                                  · iexact F2
                                                  · iexact HinvP
                                          · cNormS
                                            cStepsT
                                            letI : CMaskPass
                                                (msk_real (msk_scp CRIS.ClientI.scopes
                                                  (msk_true («Σ» := «Σ»))))
                                                (subevent (E := callE.{g+1})
                                                  (F := crisE.{g+1} «Σ») Any.t.{g+1}
                                                  (callE.Call (fn_name SchHdr.spawn.{g})
                                                    (((fn_name ClientHdr.thread.{g+1},
                                                      ClientHdr.ptr_arg_sany (blk, 0))↑) :
                                                      Any.t.{g+1}))) :=
                                              { eq := by
                                                  simp [msk_real, msk_scp, msk_true,
                                                    subevent_call_cris_eq] }
                                            cNormS
                                            cNormS
                                            _atomicRewriteT
                                              (unfold SModTr.HoareCall;
                                                rw [HNoSpawnSpecT])
                                            cNormT
                                            cNormT
                                            iapply wsim_call
                                            isplitl [IST]
                                            · iexact IST
                                            · iintro %retSpawn2
                                              iintro IST
                                              letI : CMaskPass
                                                  (msk_scp CRIS.ClientA.scopes
                                                    (msk_true («Σ» := «Σ»)))
                                                  (subevent (E := coreE.{g+1})
                                                    (F := crisE.{g+1} «Σ») Any.t.{g+1}
                                                    (coreE.Take Any.t.{g+1})) :=
                                                { eq := by
                                                    simp [msk_scp, msk_true, SB.msk_default,
                                                      subevent_core_cris_eq] }
                                              cNormS
                                              cNormS
                                              iapply wsim_take_src
                                              iintro %vretSpawn2
                                              cNormS
                                              let PpostSpawn2 : iProp «Σ» :=
                                                (SchA.spawn_spec (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  sp_user).postcond spawnMeta
                                                  vretSpawn2 retSpawn2
                                              let evAssumeSpawn2 :
                                                  crisE.{g+1} «Σ» EventUnit.{g+1} :=
                                                subevent (E := agE.{g+1} «Σ»)
                                                  (F := crisE.{g+1} «Σ») EventUnit.{g+1}
                                                  (agE.Assume PpostSpawn2)
                                              letI : CMaskPass
                                                  (msk_scp CRIS.ClientA.scopes
                                                    (msk_true («Σ» := «Σ»)))
                                                  evAssumeSpawn2 :=
                                                { eq := by
                                                    simp [evAssumeSpawn2, PpostSpawn2,
                                                      msk_scp, msk_true, SB.msk_default,
                                                      subevent_ag_cris_eq] }
                                              cNormS
                                              iapply wsim_assume_src
                                              iintro ASMSpawn2
                                              iunfold SchA.spawn_spec in ASMSpawn2
                                              icases ASMSpawn2 with
                                                ⟨%tid2, HPureSpawn2, TKN2⟩
                                              icases HPureSpawn2 with %HPureSpawn2
                                              rcases HPureSpawn2 with
                                                ⟨HvretSpawn2, HretSpawn2⟩
                                              have HretDownSpawn2 :
                                                  Any.downcast (T := SchNat.{g})
                                                      retSpawn2 =
                                                    some (ULift.up tid2) := by
                                                rw [HretSpawn2]
                                                exact Any.upcast_downcast
                                                  (ULift.up tid2 : SchNat.{g})
                                              have HvretDownSpawn2 :
                                                  Any.downcast (T := SchNat.{g})
                                                      vretSpawn2 =
                                                    some (ULift.up tid2) := by
                                                rw [HvretSpawn2]
                                                exact Any.upcast_downcast
                                                  (ULift.up tid2 : SchNat.{g})
                                              letI : COptionNorm
                                                  (Any.downcast (T := SchNat.{g}) retSpawn2)
                                                  (some (ULift.up tid2)) :=
                                                ⟨HretDownSpawn2⟩
                                              letI : COptionNorm
                                                  (Any.downcast (T := SchNat.{g}) vretSpawn2)
                                                  (some (ULift.up tid2)) :=
                                                ⟨HvretDownSpawn2⟩
                                              cStepsS
                                              cStepsT
                                              _atomicRewriteS (rw [HvretDownSpawn2])
                                              _atomicRewriteT (rw [HretDownSpawn2])
                                              cNormS
                                              cNormT
                                              iapply (wsim_yield_tgt_ir (Γ := Γ)
                                                («Σ» := «Σ») (α := α) (β := β)
                                                (τ := τ) (Es := (↑N : CoPset))
                                                (g := ibot) (mtid := mtid)
                                                (stid := stid))
                                              · exact HYieldSp
                                              · exact HNoYieldSpecT
                                              · simp [msk_real, msk_scp, msk_true,
                                                  subevent_call_cris_eq]
                                              · isplitl [IST]
                                                · iexact IST
                                                · isplitl [Htid]
                                                  · iexact Htid
                                                  · iintro IST
                                                    iintro Htid
                                                    iapply wsim_yield_src
                                                    have HJoinSpBase :
                                                        PartialMap.get?
                                                            (SchA.sp (Γ := Γ)
                                                              («Σ» := «Σ») (α := α)
                                                              (β := β) (τ := τ)
                                                              sp_user (↑N : CoPset)).1
                                                            (fname.funid
                                                              (fn_name SchHdr.join.{g})) =
                                                          some (fspec_to_rel
                                                            (SchA.join_spec (Γ := Γ)
                                                              («Σ» := «Σ») (α := α)
                                                              (β := β) (τ := τ)
                                                              (↑N : CoPset))) := by
                                                      unfold SchA.sp
                                                      rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                                      rw [Iris.Std.lookup_insert_ne (by decide)]
                                                      rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                                      rw [Iris.Std.lookup_insert_ne (by decide)]
                                                      rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                                      rw [Iris.Std.lookup_insert_ne (by decide)]
                                                      rw [Iris.Std.LawfulPartialMap.ofList_cons]
                                                      rw [Iris.Std.lookup_insert]
                                                    have HJoinSp :
                                                        PartialMap.get? sp.1
                                                            (fname.funid
                                                              (fn_name SchHdr.join.{g})) =
                                                          fsp_some (fspec_to_rel
                                                            (SchA.join_spec (Γ := Γ)
                                                              («Σ» := «Σ») (α := α)
                                                              (β := β) (τ := τ)
                                                              (↑N : CoPset))) := by
                                                      exact Hsch.1 _ _ HJoinSpBase
                                                    letI : COptionNorm
                                                        (PartialMap.get? sp.1
                                                          (fname.funid
                                                            (fn_name SchHdr.join.{g})))
                                                        (some (fspec_to_rel
                                                          (SchA.join_spec (Γ := Γ)
                                                            («Σ» := «Σ») (α := α)
                                                            (β := β) (τ := τ)
                                                            (↑N : CoPset)))) :=
                                                      ⟨HJoinSp⟩
                                                    have HNoJoinSpecT :
                                                        PartialMap.get?
                                                            ((∅ : specmap.{g+1} «Σ»).1)
                                                            (fname.funid
                                                              (fn_name SchHdr.join.{g})) =
                                                          none := by
                                                      change PartialMap.get?
                                                        (∅ : GMap fname
                                                          (fspec_rel.{g+1} «Σ»))
                                                        (fname.funid
                                                          (fn_name SchHdr.join.{g})) = none
                                                      exact Iris.Std.lookup_empty
                                                    letI : COptionNorm
                                                        (PartialMap.get?
                                                          ((∅ : specmap.{g+1} «Σ»).1)
                                                          (fname.funid
                                                            (fn_name SchHdr.join.{g})))
                                                        none := ⟨HNoJoinSpecT⟩
                                                    unfold Sch.join
                                                    cStepsS
                                                    simp [SModTr.HoareCall, HJoinSp,
                                                      SModTr.omask_check, fsp_some]
                                                    let joinFSpec : fspec.{g+1} «Σ» :=
                                                      SchA.join_spec (Γ := Γ)
                                                        («Σ» := «Σ») (α := α)
                                                        (β := β) (τ := τ) (↑N : CoPset)
                                                    let joinMeta1 : joinFSpec.meta :=
                                                      ((stid, mtid), spawnMeta.2)
                                                    cForceS joinMeta1
                                                    cForceS (((ULift.up tid1 :
                                                      SchNat.{g})↑) : Any.t.{g+1})
                                                    ieval (dsimp [joinFSpec, joinMeta1,
                                                      SchA.join_spec, SchA.fspec_sch,
                                                      fspec_winv, fspec_mk])
                                                    iapply (wsim_guarantee_src_WP
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      (α := α) (β := β)
                                                      (Ew := (↑N : CoPset))
                                                      (E := (↑N : CoPset)))
                                                    · intro p hp
                                                      exact hp
                                                    · intro p hp
                                                      exact hp
                                                    dsimp [WP_remainder, WP.remainder]
                                                    isplitl [TKN1 Htid]
                                                    · isplitl [Htid]
                                                      · iexact Htid
                                                      · iexists tid1
                                                        isplitl []
                                                        · ipure_intro
                                                          constructor <;> rfl
                                                        · iexact TKN1
                                                    · let joinArg1 : Any.t.{g+1} :=
                                                        (((ULift.up tid1 :
                                                          SchNat.{g})↑) : Any.t.{g+1})
                                                      have hJoinPreWPspace1 :
                                                          WP_space (Γ := Γ) («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (P := iprop(
                                                              winv (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β)
                                                                ((↑N : CoPset), (↑N : CoPset)) ∗
                                                              SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β) (τ := τ)
                                                                mtid stid ∗
                                                                ∃ tid : Nat,
                                                                  ⌜joinArg1 =
                                                                      (((ULift.up tid : SchNat.{g})↑) :
                                                                        Any.t.{g+1}) ∧
                                                                    joinArg1 =
                                                                      (((ULift.up tid : SchNat.{g})↑) :
                                                                        Any.t.{g+1})⌝ ∗
                                                                  SchA.JoinHandle (Γ := Γ)
                                                                    («Σ» := «Σ») (α := α)
                                                                    tid spawnMeta.2)) =
                                                            (↑N : CoPset) := by
                                                        change (Atomic.fspec_winv
                                                          (Γ := Γ) («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (P := iprop(
                                                            SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                              (α := α) (β := β) (τ := τ)
                                                              mtid stid ∗
                                                              ∃ tid : Nat,
                                                                ⌜joinArg1 =
                                                                    (((ULift.up tid : SchNat.{g})↑) :
                                                                      Any.t.{g+1}) ∧
                                                                  joinArg1 =
                                                                    (((ULift.up tid : SchNat.{g})↑) :
                                                                      Any.t.{g+1})⌝ ∗
                                                                SchA.JoinHandle (Γ := Γ)
                                                                  («Σ» := «Σ») (α := α)
                                                                  tid spawnMeta.2))
                                                          (↑N : CoPset)).space = (↑N : CoPset)
                                                        rfl
                                                      rw [hJoinPreWPspace1]
                                                      cStepsS
                                                      cStepsT
                                                      letI : CMaskPass
                                                          (msk_real (msk_scp CRIS.ClientI.scopes
                                                            (msk_true («Σ» := «Σ»))))
                                                          (subevent (E := callE.{g+1})
                                                            (F := crisE.{g+1} «Σ»)
                                                            Any.t.{g+1}
                                                            (callE.Call
                                                              (fn_name SchHdr.join.{g})
                                                              joinArg1)) :=
                                                        { eq := by
                                                            simp [joinArg1, msk_real,
                                                              msk_scp, msk_true,
                                                              subevent_call_cris_eq] }
                                                      cNormS
                                                      cNormS
                                                      _atomicRewriteT
                                                        (unfold SModTr.HoareCall;
                                                          rw [HNoJoinSpecT])
                                                      cNormT
                                                      cNormT
                                                      iapply wsim_call
                                                      isplitl [IST]
                                                      · iexact IST
                                                      · iintro %retJoin1
                                                        iintro IST
                                                        cNormS
                                                        cNormS
                                                        iapply wsim_take_src
                                                        iintro %vretJoin1
                                                        cNormS
                                                        iapply (wsim_assume_src_WP
                                                          (Γ := Γ) («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (P := iprop(
                                                            winv (Γ := Γ) («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              ((↑N : CoPset), (↑N : CoPset)) ∗
                                                            SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                              (α := α) (β := β) (τ := τ)
                                                              mtid stid ∗
                                                              ∃ vsret sret,
                                                                ⌜vretJoin1 = (some vsret↑) ∧
                                                                  retJoin1 = (some sret↑)⌝ ∗
                                                                interp_cond («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (spawnMeta.2 vsret sret)))
                                                          (i := Atomic.fspec_winv
                                                            (Γ := Γ) («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (P := iprop(
                                                              SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β) (τ := τ)
                                                                mtid stid ∗
                                                                ∃ vsret sret,
                                                                  ⌜vretJoin1 = (some vsret↑) ∧
                                                                    retJoin1 = (some sret↑)⌝ ∗
                                                                  interp_cond («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (spawnMeta.2 vsret sret)))
                                                            (↑N : CoPset)))
                                                        have hJoinPostWPremainder1 :
                                                            WP_remainder (Γ := Γ) («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (P := iprop(
                                                                winv (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β) (τ := τ)
                                                                  mtid stid ∗
                                                                  ∃ vsret sret,
                                                                    ⌜vretJoin1 = (some vsret↑) ∧
                                                                      retJoin1 = (some sret↑)⌝ ∗
                                                                    interp_cond («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (spawnMeta.2 vsret sret)))
                                                              (i := Atomic.fspec_winv
                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β)
                                                                (P := iprop(
                                                                  SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β) (τ := τ)
                                                                    mtid stid ∗
                                                                    ∃ vsret sret,
                                                                      ⌜vretJoin1 = (some vsret↑) ∧
                                                                        retJoin1 = (some sret↑)⌝ ∗
                                                                      interp_cond («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (spawnMeta.2 vsret sret)))
                                                                (↑N : CoPset)) =
                                                              iprop(
                                                                SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β) (τ := τ)
                                                                  mtid stid ∗
                                                                  ∃ vsret sret,
                                                                    ⌜vretJoin1 = (some vsret↑) ∧
                                                                      retJoin1 = (some sret↑)⌝ ∗
                                                                    interp_cond («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (spawnMeta.2 vsret sret)) := by
                                                          change (Atomic.fspec_winv
                                                            (Γ := Γ) («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (P := iprop(
                                                              SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β) (τ := τ)
                                                                mtid stid ∗
                                                                ∃ vsret sret,
                                                                  ⌜vretJoin1 = (some vsret↑) ∧
                                                                    retJoin1 = (some sret↑)⌝ ∗
                                                                  interp_cond («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (spawnMeta.2 vsret sret)))
                                                            (↑N : CoPset)).remainder = _
                                                          rfl
                                                        rw [hJoinPostWPremainder1]
                                                        iintro ASMJoin1
                                                        icases ASMJoin1 with ⟨Htid, ASMJoin1⟩
                                                        icases ASMJoin1 with
                                                          ⟨%vsret1, %sret1, HPureJoin1,
                                                            HpostJoin1⟩
                                                        icases HPureJoin1 with %HPureJoin1
                                                        rcases HPureJoin1 with
                                                          ⟨HvretJoin1, HretJoin1⟩
                                                        have HvretJoin1Down :
                                                            Any.downcast
                                                                (T := Option SAny.t.{g})
                                                                vretJoin1 =
                                                              some (some vsret1) := by
                                                          rw [HvretJoin1]
                                                          exact Any.upcast_downcast
                                                            (some vsret1 : Option SAny.t.{g})
                                                        have HretJoin1Down :
                                                            Any.downcast
                                                                (T := Option SAny.t.{g})
                                                                retJoin1 =
                                                              some (some sret1) := by
                                                          rw [HretJoin1]
                                                          exact Any.upcast_downcast
                                                            (some sret1 : Option SAny.t.{g})
                                                        letI : COptionNorm
                                                            (Any.downcast
                                                              (T := Option SAny.t.{g})
                                                              vretJoin1)
                                                            (some (some vsret1)) :=
                                                          ⟨HvretJoin1Down⟩
                                                        letI : COptionNorm
                                                            (Any.downcast
                                                              (T := Option SAny.t.{g})
                                                              retJoin1)
                                                            (some (some sret1)) :=
                                                          ⟨HretJoin1Down⟩
                                                        ihave Q1 := thread_post_elim
                                                          (Γ := Γ) («Σ» := «Σ»)
                                                          (α := α) (β := β) (τ := τ)
                                                          γc (zOfInt 0 : ZR.{g+1})
                                                          vsret1 sret1 $$ HpostJoin1
                                                        have hJoinPostWPspace1 :
                                                            WP_space (Γ := Γ) («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (P := iprop(
                                                                winv (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  ((↑N : CoPset), (↑N : CoPset)) ∗
                                                                SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β) (τ := τ)
                                                                  mtid stid ∗
                                                                  ∃ vsret sret,
                                                                    ⌜vretJoin1 = (some vsret↑) ∧
                                                                      retJoin1 = (some sret↑)⌝ ∗
                                                                    interp_cond («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (spawnMeta.2 vsret sret)))
                                                              (i := Atomic.fspec_winv
                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β)
                                                                (P := iprop(
                                                                  SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β) (τ := τ)
                                                                    mtid stid ∗
                                                                    ∃ vsret sret,
                                                                      ⌜vretJoin1 = (some vsret↑) ∧
                                                                        retJoin1 = (some sret↑)⌝ ∗
                                                                      interp_cond («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (spawnMeta.2 vsret sret)))
                                                                (↑N : CoPset)) =
                                                            (↑N : CoPset) := by
                                                          change (Atomic.fspec_winv
                                                            (Γ := Γ) («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (P := iprop(
                                                              SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β) (τ := τ)
                                                                mtid stid ∗
                                                                ∃ vsret sret,
                                                                  ⌜vretJoin1 = (some vsret↑) ∧
                                                                    retJoin1 = (some sret↑)⌝ ∗
                                                                  interp_cond («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (spawnMeta.2 vsret sret)))
                                                            (↑N : CoPset)).space = (↑N : CoPset)
                                                          rfl
                                                        have hUnion :
                                                            ((↑N : CoPset) \ (↑N : CoPset)) ∪
                                                                (↑N : CoPset) =
                                                              (↑N : CoPset) := by
                                                          set_solver
                                                        rw [hJoinPostWPspace1]
                                                        rw [hUnion]
                                                        cStepsS
                                                        cStepsT
                                                        _atomicRewriteS (rw [HvretJoin1Down])
                                                        cNormS
                                                        cNormS
                                                        _atomicRewriteT (rw [HretJoin1Down])
                                                        cNormT
                                                        cNormT
                                                        iapply (wsim_yield_tgt_ir
                                                          (Γ := Γ) («Σ» := «Σ»)
                                                          (α := α) (β := β) (τ := τ)
                                                          (Es := (↑N : CoPset))
                                                          (g := ibot) (mtid := mtid)
                                                          (stid := stid))
                                                        · exact HYieldSp
                                                        · exact HNoYieldSpecT
                                                        · simp [msk_real, msk_scp,
                                                            msk_true, subevent_call_cris_eq]
                                                        · isplitl [IST]
                                                          · iexact IST
                                                          · isplitl [Htid]
                                                            · iexact Htid
                                                            · iintro IST
                                                              iintro Htid
                                                              iapply wsim_yield_src
                                                              cStepsS
                                                              simp [SModTr.HoareCall, HJoinSp,
                                                                SModTr.omask_check, fsp_some]
                                                              let joinMeta2 : joinFSpec.meta :=
                                                                ((stid, mtid), spawnMeta.2)
                                                              cForceS joinMeta2
                                                              cForceS (((ULift.up tid2 :
                                                                SchNat.{g})↑) : Any.t.{g+1})
                                                              ieval (dsimp [joinFSpec,
                                                                joinMeta2, SchA.join_spec,
                                                                SchA.fspec_sch, fspec_winv,
                                                                fspec_mk])
                                                              iapply (wsim_guarantee_src_WP
                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β)
                                                                (Ew := (↑N : CoPset))
                                                                (E := (↑N : CoPset)))
                                                              · intro p hp
                                                                exact hp
                                                              · intro p hp
                                                                exact hp
                                                              dsimp [WP_remainder, WP.remainder]
                                                              isplitl [TKN2 Htid]
                                                              · isplitl [Htid]
                                                                · iexact Htid
                                                                · iexists tid2
                                                                  isplitl []
                                                                  · ipure_intro
                                                                    constructor <;> rfl
                                                                  · iexact TKN2
                                                              · let joinArg2 : Any.t.{g+1} :=
                                                                  (((ULift.up tid2 :
                                                                    SchNat.{g})↑) :
                                                                    Any.t.{g+1})
                                                                have hJoinPreWPspace2 :
                                                                    WP_space (Γ := Γ)
                                                                      («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (P := iprop(
                                                                        winv (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          ((↑N : CoPset),
                                                                            (↑N : CoPset)) ∗
                                                                        SchA.Tid (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (τ := τ) mtid stid ∗
                                                                          ∃ tid : Nat,
                                                                            ⌜joinArg2 =
                                                                                (((ULift.up tid :
                                                                                  SchNat.{g})↑) :
                                                                                  Any.t.{g+1}) ∧
                                                                              joinArg2 =
                                                                                (((ULift.up tid :
                                                                                  SchNat.{g})↑) :
                                                                                  Any.t.{g+1})⌝ ∗
                                                                            SchA.JoinHandle
                                                                              (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (α := α)
                                                                              tid spawnMeta.2)) =
                                                                      (↑N : CoPset) := by
                                                                  change (Atomic.fspec_winv
                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (P := iprop(
                                                                      SchA.Tid (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ) mtid stid ∗
                                                                        ∃ tid : Nat,
                                                                          ⌜joinArg2 =
                                                                              (((ULift.up tid :
                                                                                SchNat.{g})↑) :
                                                                                Any.t.{g+1}) ∧
                                                                            joinArg2 =
                                                                              (((ULift.up tid :
                                                                                SchNat.{g})↑) :
                                                                                Any.t.{g+1})⌝ ∗
                                                                          SchA.JoinHandle
                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α)
                                                                            tid spawnMeta.2))
                                                                    (↑N : CoPset)).space =
                                                                    (↑N : CoPset)
                                                                  rfl
                                                                rw [hJoinPreWPspace2]
                                                                cStepsS
                                                                cStepsT
                                                                letI : CMaskPass
                                                                    (msk_real
                                                                      (msk_scp CRIS.ClientI.scopes
                                                                        (msk_true («Σ» := «Σ»))))
                                                                    (subevent (E := callE.{g+1})
                                                                      (F := crisE.{g+1} «Σ»)
                                                                      Any.t.{g+1}
                                                                      (callE.Call
                                                                        (fn_name SchHdr.join.{g})
                                                                        joinArg2)) :=
                                                                  { eq := by
                                                                      simp [joinArg2, msk_real,
                                                                        msk_scp, msk_true,
                                                                        subevent_call_cris_eq] }
                                                                cNormS
                                                                cNormS
                                                                _atomicRewriteT
                                                                  (unfold SModTr.HoareCall;
                                                                    rw [HNoJoinSpecT])
                                                                cNormT
                                                                cNormT
                                                                iapply wsim_call
                                                                isplitl [IST]
                                                                · iexact IST
                                                                · iintro %retJoin2
                                                                  iintro IST
                                                                  cNormS
                                                                  cNormS
                                                                  iapply wsim_take_src
                                                                  iintro %vretJoin2
                                                                  cNormS
                                                                  cNormS
                                                                  iapply (wsim_assume_src_WP
                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (P := iprop(
                                                                      winv (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        ((↑N : CoPset),
                                                                          (↑N : CoPset)) ∗
                                                                      SchA.Tid (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ) mtid stid ∗
                                                                        ∃ vsret sret,
                                                                          ⌜vretJoin2 =
                                                                              (some vsret↑) ∧
                                                                            retJoin2 =
                                                                              (some sret↑)⌝ ∗
                                                                          interp_cond («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            (spawnMeta.2 vsret sret)))
                                                                    (i := Atomic.fspec_winv
                                                                      (Γ := Γ) («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (P := iprop(
                                                                        SchA.Tid (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (τ := τ) mtid stid ∗
                                                                          ∃ vsret sret,
                                                                            ⌜vretJoin2 =
                                                                                (some vsret↑) ∧
                                                                              retJoin2 =
                                                                                (some sret↑)⌝ ∗
                                                                            interp_cond («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (spawnMeta.2 vsret sret)))
                                                                      (↑N : CoPset)))
                                                                  have hJoinPostWPremainder2 :
                                                                      WP_remainder (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (P := iprop(
                                                                          winv (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            ((↑N : CoPset),
                                                                              (↑N : CoPset)) ∗
                                                                          SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β) (τ := τ)
                                                                            mtid stid ∗
                                                                            ∃ vsret sret,
                                                                              ⌜vretJoin2 = (some vsret↑) ∧
                                                                                retJoin2 = (some sret↑)⌝ ∗
                                                                              interp_cond («Σ» := «Σ»)
                                                                                (α := α) (β := β)
                                                                                (spawnMeta.2 vsret sret)))
                                                                        (i := Atomic.fspec_winv
                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (P := iprop(
                                                                            SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                              (α := α) (β := β) (τ := τ)
                                                                              mtid stid ∗
                                                                              ∃ vsret sret,
                                                                                ⌜vretJoin2 = (some vsret↑) ∧
                                                                                  retJoin2 = (some sret↑)⌝ ∗
                                                                                interp_cond («Σ» := «Σ»)
                                                                                  (α := α) (β := β)
                                                                                  (spawnMeta.2 vsret sret)))
                                                                          (↑N : CoPset)) =
                                                                        iprop(
                                                                          SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β) (τ := τ)
                                                                            mtid stid ∗
                                                                            ∃ vsret sret,
                                                                              ⌜vretJoin2 = (some vsret↑) ∧
                                                                                retJoin2 = (some sret↑)⌝ ∗
                                                                              interp_cond («Σ» := «Σ»)
                                                                                (α := α) (β := β)
                                                                                (spawnMeta.2 vsret sret)) := by
                                                                    change (Atomic.fspec_winv
                                                                      (Γ := Γ) («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (P := iprop(
                                                                        SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                          (α := α) (β := β) (τ := τ)
                                                                          mtid stid ∗
                                                                          ∃ vsret sret,
                                                                            ⌜vretJoin2 = (some vsret↑) ∧
                                                                              retJoin2 = (some sret↑)⌝ ∗
                                                                            interp_cond («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (spawnMeta.2 vsret sret)))
                                                                      (↑N : CoPset)).remainder = _
                                                                    rfl
                                                                  rw [hJoinPostWPremainder2]
                                                                  iintro ASMJoin2
                                                                  icases ASMJoin2 with
                                                                    ⟨Htid, ASMJoin2⟩
                                                                  icases ASMJoin2 with
                                                                    ⟨%vsret2, %sret2,
                                                                      HPureJoin2,
                                                                      HpostJoin2⟩
                                                                  icases HPureJoin2 with
                                                                    %HPureJoin2
                                                                  rcases HPureJoin2 with
                                                                    ⟨HvretJoin2, HretJoin2⟩
                                                                  have HvretJoin2Down :
                                                                      Any.downcast
                                                                          (T := Option SAny.t.{g})
                                                                          vretJoin2 =
                                                                        some (some vsret2) := by
                                                                    rw [HvretJoin2]
                                                                    exact Any.upcast_downcast
                                                                      (some vsret2 :
                                                                        Option SAny.t.{g})
                                                                  have HretJoin2Down :
                                                                      Any.downcast
                                                                          (T := Option SAny.t.{g})
                                                                          retJoin2 =
                                                                        some (some sret2) := by
                                                                    rw [HretJoin2]
                                                                    exact Any.upcast_downcast
                                                                      (some sret2 :
                                                                        Option SAny.t.{g})
                                                                  letI : COptionNorm
                                                                      (Any.downcast
                                                                        (T := Option SAny.t.{g})
                                                                        vretJoin2)
                                                                      (some (some vsret2)) :=
                                                                    ⟨HvretJoin2Down⟩
                                                                  letI : COptionNorm
                                                                      (Any.downcast
                                                                        (T := Option SAny.t.{g})
                                                                        retJoin2)
                                                                      (some (some sret2)) :=
                                                                    ⟨HretJoin2Down⟩
                                                                  ihave Q2 := thread_post_elim
                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (τ := τ) γc
                                                                    (zOfInt 0 : ZR.{g+1})
                                                                    vsret2 sret2 $$ HpostJoin2
                                                                  have hJoinPostWPspace2 :
                                                                      WP_space (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (P := iprop(
                                                                          winv (Γ := Γ)
                                                                            («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            ((↑N : CoPset),
                                                                              (↑N : CoPset)) ∗
                                                                          SchA.Tid (Γ := Γ)
                                                                            («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            (τ := τ) mtid stid ∗
                                                                            ∃ vsret sret,
                                                                              ⌜vretJoin2 =
                                                                                  (some vsret↑) ∧
                                                                                retJoin2 =
                                                                                  (some sret↑)⌝ ∗
                                                                              interp_cond («Σ» := «Σ»)
                                                                                (α := α) (β := β)
                                                                                (spawnMeta.2 vsret sret)))
                                                                        (i := Atomic.fspec_winv
                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (P := iprop(
                                                                            SchA.Tid (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (τ := τ) mtid stid ∗
                                                                              ∃ vsret sret,
                                                                                ⌜vretJoin2 =
                                                                                    (some vsret↑) ∧
                                                                                  retJoin2 =
                                                                                    (some sret↑)⌝ ∗
                                                                                interp_cond («Σ» := «Σ»)
                                                                                  (α := α) (β := β)
                                                                                  (spawnMeta.2 vsret sret)))
                                                                          (↑N : CoPset)) =
                                                                        (↑N : CoPset) := by
                                                                    change (Atomic.fspec_winv
                                                                      (Γ := Γ) («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (P := iprop(
                                                                        SchA.Tid (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (τ := τ) mtid stid ∗
                                                                          ∃ vsret sret,
                                                                            ⌜vretJoin2 =
                                                                                (some vsret↑) ∧
                                                                              retJoin2 =
                                                                                (some sret↑)⌝ ∗
                                                                            interp_cond («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (spawnMeta.2 vsret sret)))
                                                                      (↑N : CoPset)).space =
                                                                      (↑N : CoPset)
                                                                    rfl
                                                                  rw [hJoinPostWPspace2]
                                                                  rw [hUnion]
                                                                  cStepsS
                                                                  cStepsT
                                                                  _atomicRewriteS (rw [HvretJoin2Down])
                                                                  cNormS
                                                                  cNormS
                                                                  _atomicRewriteT (rw [HretJoin2Down])
                                                                  cNormT
                                                                  cNormT
                                                                  iapply (wsim_yield_tgt_ir
                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (τ := τ)
                                                                    (Es := (↑N : CoPset))
                                                                    (g := ibot)
                                                                    (mtid := mtid)
                                                                    (stid := stid))
                                                                  · exact HYieldSp
                                                                  · exact HNoYieldSpecT
                                                                  · simp [msk_real,
                                                                      msk_scp, msk_true,
                                                                      subevent_call_cris_eq]
                                                                  · isplitl [IST]
                                                                    · iexact IST
                                                                    · isplitl [Htid]
                                                                      · iexact Htid
                                                                      · iintro IST
                                                                        iintro Htid
                                                                        icases Q1 with
                                                                          ⟨%HQret1, Q1⟩
                                                                        icases Q2 with
                                                                          ⟨%HQret2, Q2⟩
                                                                        have hPostVal :
                                                                            (zOfInt
                                                                                ((zOfInt 0 :
                                                                                  ZR.{g+1}).down + 2) :
                                                                              ZR.{g+1}) =
                                                                            (zOfInt 2 :
                                                                              ZR.{g+1}) := by
                                                                          simp [zOfInt]
                                                                        ieval (rewrite [hPostVal]) in Q1
                                                                        ieval (rewrite [hPostVal]) in Q2
                                                                        iapply (wsim_inv_open
                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (m := 1)
                                                                          (E := (↑N : CoPset))
                                                                          (N := N .@ "client")
                                                                          (p := ClientA.syn_ccounter
                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            (τ := τ) (n := 0)
                                                                            γc (blk, 0))
                                                                          (Hlt := Nat.zero_lt_one)
                                                                          (HsubN :=
                                                                            nclose_subseteq N "client"))
                                                                        isplitl []
                                                                        · iexact HinvP
                                                                        · iintro HccSem
                                                                          iintro HcloseInv
                                                                          ihave Hcc := (sl_red (β := β)
                                                                            (ClientA.syn_ccounter
                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (τ := τ) (n := 0)
                                                                              γc (blk, 0))
                                                                            (ClientA.ccounter
                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                              γc (blk, 0))).mp $$ HccSem
                                                                          iunfold ClientA.ccounter in Hcc
                                                                          icases Hcc with ⟨%x, PT, CA⟩
                                                                          ihave Qfull :
                                                                              ClientA.counter (Γ := Γ)
                                                                                («Σ» := «Σ») γc
                                                                                (((1 : Qp) / 2) +
                                                                                  ((1 : Qp) / 2))
                                                                                ((zOfInt 2 : ZR.{g+1}) •
                                                                                  (zOfInt 2 : ZR.{g+1})) $$ [Q1 Q2]
                                                                          · iapply (ClientA.counter_op
                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                              (γ := γc)
                                                                              (v1 := (zOfInt 2 :
                                                                                ZR.{g+1}))
                                                                              (q1 := ((1 : Qp) / 2))
                                                                              (v2 := (zOfInt 2 :
                                                                                ZR.{g+1}))
                                                                              (q2 := ((1 : Qp) / 2))).mp
                                                                            isplitl [Q1]
                                                                            · iexact Q1
                                                                            · iexact Q2
                                                                          ieval (rewrite [Qp.half_half]) in Qfull
                                                                          have hFour :
                                                                              ((zOfInt 2 : ZR.{g+1}) •
                                                                                  (zOfInt 2 : ZR.{g+1})) =
                                                                                (zOfInt 4 : ZR.{g+1}) := by
                                                                            rfl
                                                                          ieval (rewrite [hFour]) in Qfull
                                                                          ihave Qown :
                                                                              own (A := IncrRA.{g+1}) γc
                                                                                (ULift.up
                                                                                  (Iris.Discrete.FracAuth.fragFull
                                                                                    (F := Qp) (A := ZR.{g+1})
                                                                                    (zOfInt 4 : ZR.{g+1}) :
                                                                                    IncrInnerRA.{g+1}) :
                                                                                  IncrRA.{g+1}) $$ [Qfull]
                                                                          · iunfold ClientA.counter in Qfull
                                                                            iexact Qfull
                                                                          ihave CAown :
                                                                              own (A := IncrRA.{g+1}) γc
                                                                                (ULift.up
                                                                                  (Iris.Discrete.FracAuth.auth
                                                                                    (F := Qp) (A := ZR.{g+1})
                                                                                    x : IncrInnerRA.{g+1}) :
                                                                                  IncrRA.{g+1}) $$ [CA]
                                                                          · iexact CA
                                                                          ihave %HcounterValid :=
                                                                            (own_valid_2 («Σ» := «Σ»)
                                                                              (A := IncrRA.{g+1}) γc
                                                                              (ULift.up
                                                                                (Iris.Discrete.FracAuth.auth
                                                                                  (F := Qp) (A := ZR.{g+1}) x :
                                                                                  IncrInnerRA.{g+1}))
                                                                              (ULift.up
                                                                                (Iris.Discrete.FracAuth.fragFull
                                                                                  (F := Qp) (A := ZR.{g+1})
                                                                                  (zOfInt 4 : ZR.{g+1}) :
                                                                                  IncrInnerRA.{g+1}))) $$
                                                                              [CAown Qown]
                                                                          · isplitl [CAown]
                                                                            · iexact CAown
                                                                            · iexact Qown
                                                                          change ✓
                                                                            ((Iris.Discrete.FracAuth.auth
                                                                                (F := Qp) (A := ZR.{g+1}) x :
                                                                              IncrInnerRA.{g+1}) •
                                                                              (Iris.Discrete.FracAuth.fragFull
                                                                                (F := Qp) (A := ZR.{g+1})
                                                                                (zOfInt 4 : ZR.{g+1}) :
                                                                              IncrInnerRA.{g+1})) at HcounterValid
                                                                          have HcounterEqZR :
                                                                              x = (zOfInt 4 : ZR.{g+1}) :=
                                                                            Iris.Discrete.FracAuth.agree
                                                                              (F := Qp) (A := ZR.{g+1})
                                                                              HcounterValid
                                                                          have HcounterEq :
                                                                              x.down = (4 : Int) := by
                                                                            rw [HcounterEqZR]
                                                                            simp [zOfInt]
                                                                          ieval (rewrite [HcounterEqZR]) in CAown
                                                                          ieval (rewrite [HcounterEq]) in PT
                                                                          letI : memGS «Σ» :=
                                                                            subHG_memGS (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (inferInstance :
                                                                                memGS Γ.toGRA)
                                                                          have HNoMemLoadSpecT :
                                                                              PartialMap.get?
                                                                                  ((∅ : specmap.{g+1} «Σ»).1)
                                                                                  (fname.funid
                                                                                    (fn_name
                                                                                      MemHdr.load.{g+1})) =
                                                                                none := by
                                                                            change PartialMap.get?
                                                                              (∅ : GMap fname
                                                                                (fspec_rel.{g+1} «Σ»))
                                                                              (fname.funid
                                                                                (fn_name MemHdr.load.{g+1})) = none
                                                                            exact Iris.Std.lookup_empty
                                                                          letI : COptionNorm
                                                                              (PartialMap.get?
                                                                                ((∅ : specmap.{g+1} «Σ»).1)
                                                                                (fname.funid
                                                                                  (fn_name
                                                                                    MemHdr.load.{g+1})))
                                                                              none := ⟨HNoMemLoadSpecT⟩
                                                                          letI cMaskPassLoad : CMaskPass
                                                                              (msk_real
                                                                                (msk_scp CRIS.ClientI.scopes
                                                                                  (msk_true («Σ» := «Σ»))))
                                                                              (subevent (E := callE.{g+1})
                                                                                (F := crisE.{g+1} «Σ»)
                                                                                Any.t.{g+1}
                                                                                (callE.Call
                                                                                  (fn_name MemHdr.load.{g+1})
                                                                                  ((([Vptr (blk, 0)] :
                                                                                    List val.{g+1})↑) :
                                                                                    Any.t.{g+1}))) :=
                                                                            { eq := by
                                                                                simp [msk_real, msk_scp,
                                                                                  msk_true,
                                                                                  subevent_call_cris_eq] }
                                                                          cNormT
                                                                          iapply wsim_tau_tgt
                                                                          _atomicRewriteT
                                                                            (unfold SModTr.HoareCall;
                                                                              rw [HNoMemLoadSpecT])
                                                                          cNormT
                                                                          try unfold SModTr.triggerCall
                                                                          try unfold itreeS.trigger
                                                                          try unfold ITree.trigger
                                                                          try unfold itreeS.vis
                                                                          rw [SBRed.vis]
                                                                          simp [msk_real, msk_scp, msk_true, subevent_call_cris_eq, SBRed.ret]
                                                                          have HfindLoad :=
                                                                            mi_fl_tgt_lookup_mem_load
                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (τ := τ) sp
                                                                          iapply (MemTactics.wsim_mem_load
                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            (τ := τ)
                                                                            (fl_s := sandbox_fnsemmap
                                                                              (Mod.fnsems (MA (Γ := Γ)
                                                                                («Σ» := «Σ») (α := α)
                                                                                (β := β) (τ := τ) N sp)))
                                                                            (fl_t := sandbox_fnsemmap
                                                                              (Mod.fnsems (MI (Γ := Γ)
                                                                                («Σ» := «Σ») (α := α)
                                                                                (β := β) (τ := τ) sp)))
                                                                            (Ist := IstFull (Γ := Γ)
                                                                              («Σ» := «Σ») (α := α)
                                                                              (β := β) (τ := τ) N sp STATE)
                                                                            (RR := ist_with_eq
                                                                              (IstFull (Γ := Γ)
                                                                                («Σ» := «Σ») (α := α)
                                                                                (β := β) (τ := τ) N sp STATE))
                                                                            (ps := true) (pt := true)
                                                                            (sp := sp) (b := blk)
                                                                            (ofs := 0) (q := (1 : Qp))
                                                                            (v := (Vint 4 : val.{g+1}))
                                                                            (msk := memA_mask
                                                                              («Σ» := «Σ»))
                                                                            (k_s := _) (k_t := _)
                                                                            (E1 := (↑N : CoPset))
                                                                            (E2 := (↑N : CoPset) \
                                                                              (↑(N .@ "client") : CoPset))
                                                                            (grel := ibot)
                                                                            HfindLoad
                                                                            (memA_mask_img
                                                                              («Σ» := «Σ»))) $$ PT [-]
                                                                          iintro PT
                                                                          ihave HccClose :
                                                                              GTermSem.t (β := β) 0
                                                                                (ClientA.syn_ccounter
                                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β)
                                                                                  (τ := τ) (n := 0)
                                                                                  γc (blk, 0)) $$ [PT CAown]
                                                                          · iapply (sl_red (β := β)
                                                                              (ClientA.syn_ccounter
                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                (α := α) (β := β)
                                                                                (τ := τ) (n := 0)
                                                                                γc (blk, 0))
                                                                              (ClientA.ccounter
                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                γc (blk, 0))).mpr
                                                                            iunfold ClientA.ccounter
                                                                            iexists (zOfInt 4 : ZR.{g+1})
                                                                            isplitl [PT]
                                                                            · simp [zOfInt]
                                                                              iexact PT
                                                                            · iexact CAown
                                                                          iapply (wsim_fupd (Γ := Γ)
                                                                            (α := α) (β := β)
                                                                            (m := 1) (Ew := (↑N : CoPset))
                                                                            (E1 := (↑N : CoPset))
                                                                            (E2 := (↑N : CoPset) \
                                                                              (↑(N .@ "client") : CoPset)))
                                                                          iapply (uPred_fupd_mono
                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                            (α := α) (β := β)
                                                                            1 (↑N : CoPset)
                                                                            ((↑N : CoPset) \
                                                                              (↑(N .@ "client") : CoPset))
                                                                            (↑N : CoPset)
                                                                            (P := iprop(True ∗
                                                                              IstFull (Γ := Γ) («Σ» := «Σ»)
                                                                                (α := α) (β := β)
                                                                                (τ := τ) N sp STATE ∗
                                                                              SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                (α := α) (β := β)
                                                                                (τ := τ) mtid stid)))
                                                                          · iintro Hclose
                                                                            icases Hclose with ⟨_, IST, Htid⟩
                                                                            letI hLoadDown : COptionNorm
                                                                                (Any.downcast
                                                                                  (T := val.{g+1})
                                                                                  (((Vint 4 :
                                                                                    val.{g+1})↑) :
                                                                                    Any.t.{g+1}))
                                                                                (some (Vint 4 :
                                                                                  val.{g+1})) :=
                                                                              ⟨by
                                                                                exact Any.upcast_downcast
                                                                                  (Vint 4 :
                                                                                    val.{g+1})⟩
                                                                            cNormT
                                                                            letI hLoadArg : COptionNorm
                                                                                (pargs [Tint]
                                                                                  [Vint (4 : Int)])
                                                                                (some (zOfInt (4 : Int) :
                                                                                  Z.{g+1})) := ⟨rfl⟩
                                                                            cNormT
                                                                            rw [hLoadArg.eq]
                                                                            cNormT
                                                                            iapply (wsim_yield_tgt_ir
                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              (τ := τ)
                                                                              (Es := (↑N : CoPset))
                                                                              (g := ibot)
                                                                              (mtid := mtid)
                                                                              (stid := stid))
                                                                            · exact HYieldSp
                                                                            · exact HNoYieldSpecT
                                                                            · simp [msk_real,
                                                                                msk_scp, msk_true,
                                                                                subevent_call_cris_eq]
                                                                            · isplitl [IST]
                                                                              · iexact IST
                                                                              · isplitl [Htid]
                                                                                · iexact Htid
                                                                                · iintro IST
                                                                                  iintro Htid
                                                                                  iapply wsim_yield_src
                                                                                  letI cMaskPassOutS : CMaskPass
                                                                                      (msk_scp CRIS.ClientA.scopes
                                                                                        (msk_true («Σ» := «Σ»)))
                                                                                      (subevent
                                                                                        (E := coreE.{g+1})
                                                                                        (F := crisE.{g+1} «Σ»)
                                                                                        (ULift.{g+2,g+1} val.{g+1})
                                                                                        (coreE.IO
                                                                                          (O := Z.{g+2})
                                                                                          (I := ULift.{g+2,g+1} val.{g+1})
                                                                                          "OUT"
                                                                                          (zOfInt 4 : Z.{g+2}))) :=
                                                                                    { eq := by
                                                                                        simp [msk_scp,
                                                                                          msk_true,
                                                                                          subevent_core_cris_eq] }
                                                                                  letI cMaskPassOutT : CMaskPass
                                                                                      (msk_real
                                                                                        (msk_scp CRIS.ClientI.scopes
                                                                                          (msk_true («Σ» := «Σ»))))
                                                                                      (subevent
                                                                                        (E := coreE.{g+1})
                                                                                        (F := crisE.{g+1} «Σ»)
                                                                                        (ULift.{g+2,g+1} val.{g+1})
                                                                                        (coreE.IO
                                                                                          (O := Z.{g+2})
                                                                                          (I := ULift.{g+2,g+1} val.{g+1})
                                                                                          "OUT"
                                                                                          (zOfInt 4 : Z.{g+2}))) :=
                                                                                    { eq := by
                                                                                        simp [msk_real,
                                                                                          msk_scp, msk_true,
                                                                                          subevent_core_cris_eq] }
                                                                                  cNormS
                                                                                  cNormT
                                                                                  have hOutVal :
                                                                                      (zOfInt
                                                                                        ((zOfInt (4 : Int) :
                                                                                          Z.{g+1}).down) :
                                                                                        Z.{g+2}) =
                                                                                        (zOfInt (4 : Int) :
                                                                                          Z.{g+2}) := by
                                                                                    simp [zOfInt]
                                                                                  _atomicRewriteT
                                                                                    (rw [hOutVal])
                                                                                  cNormT
                                                                                  iapply wsim_io
                                                                                  iintro %retOut
                                                                                  cStepsS
                                                                                  cStepsT
                                                                                  iapply (wsim_yield_tgt_ir
                                                                                    (Γ := Γ) («Σ» := «Σ»)
                                                                                    (α := α) (β := β)
                                                                                    (τ := τ)
                                                                                    (Es := (↑N : CoPset))
                                                                                    (g := ibot)
                                                                                    (mtid := mtid)
                                                                                    (stid := stid))
                                                                                  · exact HYieldSp
                                                                                  · exact HNoYieldSpecT
                                                                                  · simp [msk_real,
                                                                                      msk_scp, msk_true,
                                                                                      subevent_call_cris_eq]
                                                                                  · isplitl [IST]
                                                                                    · iexact IST
                                                                                    · isplitl [Htid]
                                                                                      · iexact Htid
                                                                                      · iintro IST
                                                                                        iintro Htid
                                                                                        iapply wsim_yield_src
                                                                                        cNormS
                                                                                        iapply wsim_choose_src
                                                                                        let mainRet : Any.t.{g+1} :=
                                                                                          ((ULift.up () :
                                                                                            ImpUnit.{g+1})↑)
                                                                                        iexists mainRet
                                                                                        cNormS
                                                                                        iapply
                                                                                          (wsim_guarantee_src_WP
                                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                                            (α := α) (β := β)
                                                                                            (fl_s := sandbox_fnsemmap
                                                                                              (Mod.fnsems (MA
                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                (α := α) (β := β)
                                                                                                (τ := τ) N sp)))
                                                                                            (fl_t := sandbox_fnsemmap
                                                                                              (Mod.fnsems (MI
                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                (α := α) (β := β)
                                                                                                (τ := τ) sp)))
                                                                                            (Ist := IstFull
                                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                                              (α := α) (β := β)
                                                                                              (τ := τ) N sp STATE)
                                                                                            (R_s := Any.t.{g+1})
                                                                                            (R_t := Any.t.{g+1})
                                                                                            (g := ibot)
                                                                                            (RR := ist_with_eq
                                                                                              (IstFull
                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                (α := α) (β := β)
                                                                                                (τ := τ) N sp STATE))
                                                                                            (ps := true)
                                                                                            (pt := true)
                                                                                            (k_s := _)
                                                                                            (i_t := _)
                                                                                            (Ew := (↑N : CoPset))
                                                                                            (E := (↑N : CoPset)))
                                                                                        · intro p hp
                                                                                          exact hp
                                                                                        · intro p hp
                                                                                          exact hp
                                                                                        · isplitl [Htid]
                                                                                          · dsimp [
                                                                                              WP_remainder,
                                                                                              WP.remainder,
                                                                                              fspec_winv_postcond,
                                                                                              fspec_winv,
                                                                                              fspec_mk,
                                                                                              fspec_trivial]
                                                                                            isplitl [Htid]
                                                                                            · iexact Htid
                                                                                            · ipure_intro
                                                                                              rfl
                                                                                          · cNormS
                                                                                            cNormT
                                                                                            iapply wsim_ret
                                                                                            iunfold ist_with_eq
                                                                                            isplitl []
                                                                                            · ipure_intro
                                                                                              rfl
                                                                                            · iexact IST
                                                                          · iapply (uPred_fupd_frame_r
                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                              (α := α) (β := β)
                                                                              1 (↑N : CoPset)
                                                                              ((↑N : CoPset) \
                                                                                (↑(N .@ "client") : CoPset))
                                                                              (↑N : CoPset)
                                                                              (P := iprop(True))
                                                                              (R := iprop(
                                                                                IstFull (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β)
                                                                                  (τ := τ) N sp STATE ∗
                                                                                SchA.Tid (Γ := Γ) («Σ» := «Σ»)
                                                                                  (α := α) (β := β)
                                                                                  (τ := τ) mtid stid)))
                                                                            isplitl [HcloseInv HccClose]
                                                                            · iapply HcloseInv
                                                                              iexact HccClose
                                                                            · isplitl [IST]
                                                                              · iexact IST
                                                                              · iexact Htid

attribute [local instance_reducible] IstFull

@[rocq_alias ClientIA.sim]
theorem sim (N : Namespace)
    (sp_user sp : specmap.{g+1} «Σ»)
    (Hclient : CRIS.ClientA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N ⊆ sp_user)
    (Hsch : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user (↑N : CoPset) ⊆ sp) :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) sp)
      (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp) := by
  iapply (ISim_reflR contextuality.open
    (ClientA (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N sp)
    (ClientI (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ))
    (IncrA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) ★
      MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) sp)
    (fun _ : stateGS «Σ» => iprop(True)))
  · iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      change List.Subperm CRIS.ClientA.scopes CRIS.ClientI.scopes
      exact List.Subperm.refl _
    · iintro %STATE SRC TGT
      ipure_intro
      trivial
  · iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · exact clientA_fnsems_all_some (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) N sp
      · intro fn Hfn
        rw [clientA_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N sp] at Hfn
        rw [clientI_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)]
        exact Hfn
    · iintro %fn %Hfn
      rw [clientA_fnsems_dom (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) N sp] at Hfn
      rcases Hfn with Hfn | Hfn
      · subst fn
        iapply (incr_simF (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) N sp_user sp Hsch)
      · subst fn
        iapply (main_simF (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) N sp_user sp Hclient Hsch)

@[rocq_alias ClientIA.ctxr]
theorem ctxr (N : Namespace) (sp_user sp : specmap.{g+1} «Σ»)
    (Hclient : CRIS.ClientA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N ⊆ sp_user)
    (Hsch : SchA.sp (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_user (↑N : CoPset) ⊆ sp) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) N sp) := by
  iapply (main_adequacy (τ := τ)
    (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
    (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp)
    (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N sp))
  iapply (sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    N sp_user sp Hclient Hsch)

end ClientIA

end

end CRIS
