/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Map.MapI
public import CRIS.Examples.Sequential.Map.MapM
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemTactics
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Map concrete-to-intermediate proof

Lean port of `sequential/map/MapIMproof.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

/-! ## Auxiliary lemmas -/

@[rocq_alias fun_to_list]
def fun_to_list (f : Z.{g+1} → Z.{g+1}) (sz : Nat) : List val.{g+1} :=
  List.map (fun i : Nat => Vint ((f (zOfInt (Int.ofNat i) : Z.{g+1})).down))
    (List.range sz)

@[rocq_alias fun_to_list_replicate]
theorem fun_to_list_replicate (n : Nat) :
    fun_to_list (fun _ : Z.{g+1} => (zOfInt 0 : Z.{g+1})) n =
      List.replicate n (Vint 0 : val.{g+1}) := by
  simp [fun_to_list, zOfInt]

@[rocq_alias fun_to_list_lookup]
theorem fun_to_list_lookup (f : Z.{g+1} → Z.{g+1}) (sz i : Nat) (LT : i < sz) :
    (fun_to_list f sz)[i]? =
      some (Vint ((f (zOfInt (Int.ofNat i) : Z.{g+1})).down) : val.{g+1}) := by
  simp [fun_to_list, LT]

@[rocq_alias fun_to_list_update]
theorem fun_to_list_update (f : Z.{g+1} → Z.{g+1}) (sz i : Nat) (v : Z.{g+1}) :
    (fun_to_list f sz).set i (Vint v.down) =
      fun_to_list (Iris.Std.fn_insert (zOfInt (Int.ofNat i) : Z.{g+1}) v f) sz := by
  apply List.ext_getElem?
  intro j
  by_cases hji : j = i
  · subst j
    by_cases hi : i < sz <;> simp [fun_to_list, Iris.Std.fn_insert, zOfInt, hi]
  · have hij : i ≠ j := by
      intro h
      exact hji h.symm
    by_cases hj : j < sz
    · have hInt : ¬((i : Int) = (j : Int)) := by
        intro h
        exact hij (Int.ofNat.inj h)
      simp [fun_to_list, Iris.Std.fn_insert, zOfInt, hj, hij, hInt]
    · simp [fun_to_list, hj]

@[rocq_alias repeat_update]
theorem repeat_update {A : Type u} (i n : Nat) (v v' w : A) :
    (List.replicate i v ++ v' :: List.replicate n w).set i v =
      List.replicate (i + 1) v ++ List.replicate n w := by
  simp [List.replicate_succ']

/-! ## Simulation proof -/

namespace MapIM

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [mapMGS «Σ»] [memGS «Σ»]

variable (sp_s sp_mem : specmap.{g+1} «Σ»)

local instance (priority := default + 20) cMaskPass_msk_scp_mapM_v_size_sget :
    CMaskPass (msk_scp MapM.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet MapM.v_size)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, MapM.scopes, MapM.v_size, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_mapM_v_size_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_scp MapM.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut MapM.v_size v)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, MapM.scopes, MapM.v_size, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_mapM_v_map_sget :
    CMaskPass (msk_scp MapM.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet MapM.v_map)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, MapM.scopes, MapM.v_map, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_mapM_v_map_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_scp MapM.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut MapM.v_map v)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, MapM.scopes, MapM.v_map, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_mapI_v_hptr_sget :
    CMaskPass (msk_scp MapI.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet MapI.v_hptr)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, MapI.scopes, MapI.v_hptr, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_mapI_v_hptr_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_scp MapI.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut MapI.v_hptr v)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, MapI.scopes, MapI.v_hptr, sf]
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

@[rocq_alias MapIM.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(
    ((MapM.v_size ↦src (((zOfInt 0 : Z.{g+1})↑) : Any.t.{g+1})) ∗
      (MapM.v_map ↦src
        ((((fun _ : Z.{g+1} => (zOfInt 0 : Z.{g+1}))↑) : Any.t.{g+1}))) ∗
      (MapI.v_hptr ↦tgt (((Vnullptr : val.{g+1})↑) : Any.t.{g+1}))) ∨
    MapM.pending («Σ» := «Σ») ∗
      ∃ bofs : mblock × ptrofs, ∃ f : Z.{g+1} → Z.{g+1}, ∃ sz : Z.{g+1},
        (MapM.v_size ↦src (((sz↑) : Any.t.{g+1}))) ∗
        (MapM.v_map ↦src (((f↑) : Any.t.{g+1}))) ∗
        (MapI.v_hptr ↦tgt
          ((((Vptr bofs : val.{g+1})↑) : Any.t.{g+1}))) ∗
        mem_points_to («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
          (fun_to_list f (Int.toNat sz.down)))

@[rocq_alias MapIM.SRC]
abbrev SRC : Mod.t.{g+1} «Σ» :=
  MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s ★
    MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem

@[rocq_alias MapIM.TGT]
abbrev TGT : Mod.t.{g+1} «Σ» :=
  MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ) ★
    MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem

@[rocq_alias MapIM.IstFull]
abbrev IstFull (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(Ist («Σ» := «Σ») STATE ∗
    IstEq (STATE := STATE) (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem))

private abbrev mapM_init_fnsem : fnsem_type.{g+1} «Σ» :=
  (msk_scp MapM.scopes msk_true,
    (fsp_some (MapM.init_spec («Σ» := «Σ»)),
      cfunU (E := crisE.{g+1} «Σ») MapHdr.init.{g+1} MapM.init))

private abbrev mapM_get_fnsem : fnsem_type.{g+1} «Σ» :=
  (msk_scp MapM.scopes msk_true,
    (fsp_some (MapM.get_spec («Σ» := «Σ»)),
      cfunU (E := crisE.{g+1} «Σ») MapHdr.get.{g+1} MapM.get))

private abbrev mapM_set_fnsem : fnsem_type.{g+1} «Σ» :=
  (msk_scp MapM.scopes msk_true,
    (fsp_some (MapM.set_spec («Σ» := «Σ»)),
      cfunU (E := crisE.{g+1} «Σ») MapHdr.set.{g+1} MapM.set))

private abbrev mapM_set_by_user_fnsem : fnsem_type.{g+1} «Σ» :=
  (msk_scp MapM.scopes msk_true,
    (fsp_some (MapM.set_by_user_spec («Σ» := «Σ»)),
      cfunU (E := crisE.{g+1} «Σ») MapHdr.set_by_user.{g+1} MapM.set_by_user))

private abbrev mapI_init_fnsem : fnsem_type.{g+1} «Σ» :=
  (msk_scp MapI.scopes msk_true,
    (none, cfunU (E := crisE.{g+1} «Σ») MapHdr.init.{g+1} MapI.init))

private abbrev mapI_get_fnsem : fnsem_type.{g+1} «Σ» :=
  (msk_scp MapI.scopes msk_true,
    (none, cfunU (E := crisE.{g+1} «Σ») MapHdr.get.{g+1} MapI.get))

private abbrev mapI_set_fnsem : fnsem_type.{g+1} «Σ» :=
  (msk_scp MapI.scopes msk_true,
    (none, cfunU (E := crisE.{g+1} «Σ») MapHdr.set.{g+1} MapI.set))

private abbrev mapI_set_by_user_fnsem : fnsem_type.{g+1} «Σ» :=
  (msk_scp MapI.scopes msk_true,
    (none, cfunU (E := crisE.{g+1} «Σ») MapHdr.set_by_user.{g+1} MapI.set_by_user))

private theorem mapM_fnsems_lookup_init :
    PartialMap.get? (MapM.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MapHdr.init.{g+1})) =
        some (some (mapM_init_fnsem («Σ» := «Σ»))) := by
  unfold MapM.fnsems mapM_init_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem mapM_fnsems_lookup_get :
    PartialMap.get? (MapM.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MapHdr.get.{g+1})) =
        some (some (mapM_get_fnsem («Σ» := «Σ»))) := by
  unfold MapM.fnsems mapM_get_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem mapM_fnsems_lookup_set :
    PartialMap.get? (MapM.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MapHdr.set.{g+1})) =
        some (some (mapM_set_fnsem («Σ» := «Σ»))) := by
  unfold MapM.fnsems mapM_set_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem mapM_fnsems_lookup_set_by_user :
    PartialMap.get? (MapM.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MapHdr.set_by_user.{g+1})) =
        some (some (mapM_set_by_user_fnsem («Σ» := «Σ»))) := by
  unfold MapM.fnsems mapM_set_by_user_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem mapI_fnsems_lookup_init :
    PartialMap.get? (MapI.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MapHdr.init.{g+1})) =
        some (some (mapI_init_fnsem («Σ» := «Σ»))) := by
  unfold MapI.fnsems mapI_init_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem mapI_fnsems_lookup_get :
    PartialMap.get? (MapI.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MapHdr.get.{g+1})) =
        some (some (mapI_get_fnsem («Σ» := «Σ»))) := by
  unfold MapI.fnsems mapI_get_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem mapI_fnsems_lookup_set :
    PartialMap.get? (MapI.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MapHdr.set.{g+1})) =
        some (some (mapI_set_fnsem («Σ» := «Σ»))) := by
  unfold MapI.fnsems mapI_set_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem mapI_fnsems_lookup_set_by_user :
    PartialMap.get? (MapI.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MapHdr.set_by_user.{g+1})) =
        some (some (mapI_set_by_user_fnsem («Σ» := «Σ»))) := by
  unfold MapI.fnsems mapI_set_by_user_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private abbrev memA_alloc_fnsem : fnsem_type.{g+1} «Σ» :=
  (MemA.mask («Σ» := «Σ»),
    (fsp_some (MemA.alloc («Σ» := «Σ»)), fbody_trivial))

private abbrev memA_load_fnsem : fnsem_type.{g+1} «Σ» :=
  (MemA.mask («Σ» := «Σ»),
    (fsp_some (MemA.load («Σ» := «Σ»)), fbody_trivial))

private abbrev memA_store_fnsem : fnsem_type.{g+1} «Σ» :=
  (MemA.mask («Σ» := «Σ»),
    (fsp_some (MemA.store («Σ» := «Σ»)), fbody_trivial))

private theorem memA_fnsems_lookup_alloc :
    PartialMap.get? (MemA.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MemHdr.alloc.{g+1})) =
        some (some (memA_alloc_fnsem («Σ» := «Σ»))) := by
  unfold MemA.fnsems memA_alloc_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem memA_fnsems_lookup_load :
    PartialMap.get? (MemA.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MemHdr.load.{g+1})) =
        some (some (memA_load_fnsem («Σ» := «Σ»))) := by
  unfold MemA.fnsems memA_load_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem memA_fnsems_lookup_store :
    PartialMap.get? (MemA.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MemHdr.store.{g+1})) =
        some (some (memA_store_fnsem («Σ» := «Σ»))) := by
  unfold MemA.fnsems memA_store_fnsem
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem memA_mask_img :
    img_msk (MemA.mask («Σ» := «Σ»)) := by
  unfold img_msk
  constructor
  · intro T
    simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true, subevent_core_cris_eq]
  constructor
  · intro T
    simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true, subevent_core_cris_eq]
  constructor
  · intro P
    simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true, subevent_ag_cris_eq]
  constructor
  · intro r
    simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true, subevent_ag_cris_eq]
  · intro P
    simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true, subevent_ag_cris_eq]

omit β τ [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [mapMGS «Σ»]
  [memGS «Σ»] in
private theorem sandbox_impossibleU_eq (msk : emask.{g+1} «Σ») {R : Type r} :
    SB.sandbox msk (impossibleU (E := crisE.{g+1} «Σ») (A := R)) =
      impossibleU (E := crisE.{g+1} «Σ») (A := R) := by
  unfold impossibleU
  rw [bind_trigger_vis]
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  congr
  funext v
  exact False.elim v.down.down

omit [mapMGS «Σ»] [memGS «Σ»] in
private theorem smod_impossibleU_eq (sp : specmap.{g+1} «Σ») {R : Type r} :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (impossibleU (E := crisE.{g+1} «Σ») (A := R)) =
      impossibleU (E := crisE.{g+1} «Σ») (A := R) := by
  unfold impossibleU
  rw [SRed.bind]
  rw [SRed.core]
  apply congrArg (fun k => ITree.bind
    (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») (EventProp.{g+1} False)
      (coreE.Take (EventProp.{g+1} False))) k)
  funext h
  exact False.elim h.down.down

private theorem smod_sandbox_lookup_of_fnsems
    (sp : specmap.{g+1} «Σ») (sm : SMod.t.{g+1} «Σ») {fno : fname}
    {x : fnsem_type.{g+1} «Σ»}
    (h : PartialMap.get? (SMod.fnsems sm) fno = some (some x)) :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp sm))) fno =
        some (some (SB.sandbox_body (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) sp x))) := by
  rcases x with ⟨msk, fsp, body⟩
  simp [sandbox_fnsemmap, SMod.to_mod, Mod.fnsems, SMod.fnsems,
    cStart_lookup_extTreeMap_map]
  exact ⟨msk, fsp, body, h, rfl⟩

private theorem smod_link_left_sandbox_lookup_of_fnsems
    (sp : specmap.{g+1} «Σ») (sm : SMod.t.{g+1} «Σ»)
    (C : Mod.t.{g+1} «Σ») {fno : fname} {x : fnsem_type.{g+1} «Σ»}
    (h : PartialMap.get? (SMod.fnsems sm) fno = some (some x))
    (Hwf : Mod.wf
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp sm ★ C)) :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp sm ★ C))) fno =
        some (some (SB.sandbox_body (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) sp x))) := by
  have Hbase := smod_sandbox_lookup_of_fnsems
    (Γ := Γ) (α := α) (β := β) (τ := τ) sp sm h
  calc
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
        (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp sm ★ C))) fno =
        PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
          (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp sm))) fno :=
      cStart_sandbox_lookup_fnsems_l_2 _ _ _ Hwf
        (cStart_sandbox_lookup_dom_of_some Hbase)
    _ = some (some (SB.sandbox_body (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) sp x))) := Hbase

@[rocq_alias MapIM.simF_init]
theorem simF_init [STATE : stateGS «Σ»]
    (MapInSp : MapM.sp («Σ» := «Σ») ⊆ sp_s) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (α := α) (β := β) (τ := τ)
        (sp_s := sp_s) (sp_mem := sp_mem))
      (Kt := TGT (α := α) (β := β) (τ := τ) (sp_mem := sp_mem))
      (Ist := IstFull (α := α) (β := β) (τ := τ) (sp_mem := sp_mem) STATE)
      (fname.funid (fn_name MapHdr.init.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  have Hsrc := smod_link_left_sandbox_lookup_of_fnsems
    (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s
    (MapM.smod («Σ» := «Σ»))
    (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
    (mapM_fnsems_lookup_init («Σ» := «Σ»)) WFS
  change PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
    (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp_s
      (MapM.smod («Σ» := «Σ»)) ★
      MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
      (fname.funid (fn_name MapHdr.init.{g+1})) = some (some fs) at Hfs
  rw [Hsrc] at Hfs
  cases Hfs
  iexists (SB.sandbox_body (SMod.fnsem_to_mod
    (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (mapI_init_fnsem («Σ» := «Σ»))))
  isplitl []
  · ipure_intro
    exact smod_link_left_sandbox_lookup_of_fnsems
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (∅ : specmap.{g+1} «Σ»)
      (MapI.smod («Σ» := «Σ»))
      (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
      (mapI_fnsems_lookup_init («Σ» := «Σ»)) WFT
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (sp_mem := sp_mem) STATE) => IST
  unfold MapI.init MapM.init
  cStepsS
  iintro %szUL
  rcases szUL with ⟨n⟩
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MapM.init_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, PRE⟩
  ipure Hvarg
  icases PRE with ⟨Hpre, P⟩
  ipure Hpre
  rcases Hpre with ⟨Harg, Hrange⟩
  have Harg' : arg =
      ((([Vint (Int.ofNat n)] : List val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvarg.symm.trans Harg
  rw [Harg']
  iunfold IstFull in IST
  icases IST with ⟨IST, MEMEQ⟩
  iunfold Ist in IST
  icases IST with (Hinit | Halloc)
  · icases Hinit with ⟨SIZES, MAPS, HPTR⟩
    letI hVargDown : COptionNorm
        (Any.downcast (T := List val.{g+1}) varg)
        (some [Vint (Int.ofNat n)]) :=
      ⟨by rw [Harg]; exact Any.upcast_downcast _⟩
    letI hArg : COptionNorm
        (pargs [Tint] [Vint (Int.ofNat n)])
        (some (zOfInt (Int.ofNat n) : Z.{g+1})) := ⟨rfl⟩
    rw [hVargDown.eq]
    cNormS
    rw [hArg.eq]
    cNormS
    cStepsS
    iexists ((((zOfInt 0 : Z.{g+1})↑) : Any.t.{g+1}))
    isplitl [SIZES]
    · iexact SIZES
    · iintro SIZES
      cStepsS
      cForceS (((Vundef : val.{g+1})↑) : Any.t.{g+1})
      cForceS
      isplitl []
      · iunfold MapM.init_spec, fspec_simple, fspec_mk
        isplitl []
        · ipure_intro
          rfl
        · iemp_intro
      · cStepsS
        cStepsT
        rw [hArg.eq]
        cNormT
        letI hNoAllocSpec : COptionNorm
            (PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
              (fname.funid (fn_name MemHdr.alloc.{g+1}))) none := ⟨rfl⟩
        cStepsT
        cNormT
        have HsizeDown :
            (zOfInt (Int.ofNat n) : Z.{g+1}).down = Int.ofNat n := rfl
        rw [HsizeDown]
        replace_t
        · exact CProgNormT.eq
        · have hMemCall
              (k : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
              msim_call_tgt (fn_name MemHdr.alloc.{g+1})
                  ((([Vint (Int.ofNat n)] : List val.{g+1})↑) : Any.t.{g+1}) k =
                (x <- MemTactics.mem_call («Σ» := «Σ») MemHdr.alloc.{g+1}
                    [Vint (Int.ofNat n)] ;;
                  k x) := by
              rfl
          rw [hMemCall]
          have HmemAllocLeft : PartialMap.get? (sandbox_fnsemmap
                (Mod.fnsems (MemA.t (Γ := Γ) (α := α) (β := β)
                  (τ := τ) sp_mem)))
                (fname.funid (fn_name MemHdr.alloc.{g+1})) =
              some (some (SB.sandbox_body (SMod.fnsem_to_mod
                (Γ := Γ) (α := α) (β := β) sp_mem
                (memA_alloc_fnsem («Σ» := «Σ»))))) := by
            exact smod_sandbox_lookup_of_fnsems
              (Γ := Γ) (α := α) (β := β) sp_mem
              (MemA.smod («Σ» := «Σ»))
              (memA_fnsems_lookup_alloc («Σ» := «Σ») (α := α))
          have HmemAllocLinked : PartialMap.get?
                (sandbox_fnsemmap (Mod.fnsems
                  (TGT (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
                (fname.funid (fn_name MemHdr.alloc.{g+1})) =
              PartialMap.get? (sandbox_fnsemmap
                (Mod.fnsems (MemA.t (Γ := Γ) (α := α) (β := β)
                  (τ := τ) sp_mem)))
                (fname.funid (fn_name MemHdr.alloc.{g+1})) := by
            unfold TGT
            exact cStart_sandbox_lookup_fnsems_r_2
              (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ))
              (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
              (fname.funid (fn_name MemHdr.alloc.{g+1})) WFT
              (cStart_sandbox_lookup_dom_of_some HmemAllocLeft)
          have HmemAlloc : PartialMap.get?
                (sandbox_fnsemmap (Mod.fnsems
                  (TGT (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
                (fname.funid (fn_name MemHdr.alloc.{g+1})) =
              some (some (SB.sandbox_body
                (MemA.mask («Σ» := «Σ»),
                  SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_mem
                    (fsp_some (MemA.alloc («Σ» := «Σ»)), fbody_trivial)))) := by
            rw [HmemAllocLinked, HmemAllocLeft]
            rfl
          have HallocRange :
              0 ≤ 8 * Int.ofNat n ∧ 8 * Int.ofNat n < modulus_64 := by
            constructor
            · have HnNonneg : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
              omega
            · exact Hrange
          iapply (MemTactics.wsim_mem_alloc
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (fl_s := sandbox_fnsemmap (Mod.fnsems
              (SRC (Γ := Γ) (α := α) (β := β) (τ := τ)
                (sp_s := sp_s) (sp_mem := sp_mem))))
            (fl_t := sandbox_fnsemmap (Mod.fnsems
              (TGT (Γ := Γ) (α := α) (β := β) (τ := τ)
                (sp_mem := sp_mem))))
            (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) (sp_mem := sp_mem) STATE)
            (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (sp_mem := sp_mem) STATE))
            (ps := true) (pt := true) (sp := sp_mem)
            (sz := Int.ofNat n) (msk := MemA.mask («Σ» := «Σ»))
            (k_s := _) (k_t := _) (E1 := ∅) (E2 := ∅) (grel := ibot)
            HmemAlloc (memA_mask_img («Σ» := «Σ») (α := α)) HallocRange)
          iintro %blk
          iintro M
          letI hAllocDown : COptionNorm
              (Any.downcast (T := val.{g+1})
                (((Vptr (blk, 0) : val.{g+1})↑) : Any.t.{g+1}))
              (some (Vptr (blk, 0) : val.{g+1})) :=
            ⟨Any.upcast_downcast (Vptr (blk, 0) : val.{g+1})⟩
          cNormT
          iapply wsim_sput_tgt
          isplitl [HPTR]
          · iexact HPTR
          · iintro HPTR
            let fls := sandbox_fnsemmap (Mod.fnsems
              (SRC (Γ := Γ) (α := α) (β := β) (τ := τ)
                (sp_s := sp_s) (sp_mem := sp_mem)))
            let flt := sandbox_fnsemmap (Mod.fnsems
              (TGT (Γ := Γ) (α := α) (β := β) (τ := τ)
                (sp_mem := sp_mem)))
            let mapIMask : emask.{g+1} «Σ» := msk_scp MapI.scopes msk_true
            let mapISp : specmap.{g+1} «Σ» := ∅
            let loopBody : Z.{g+1} →
                itree (crisE.{g+1} «Σ») (Z.{g+1} ⊕ Unit) :=
              fun i =>
                if i.down < Int.ofNat n then
                  do
                    let vptr ← (vadd (Vptr (blk, 0) : val.{g+1})
                      (Vint (i.down * Int.ofNat 8)))?
                    ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
                      [vptr, Vint 0] ;;;
                    Ret (E := crisE.{g+1} «Σ»)
                      (Sum.inl (zOfInt (i.down + 1) : Z.{g+1}))
                else
                  Ret (E := crisE.{g+1} «Σ») (Sum.inr ())
            let loopProg (cur : Nat) :
                itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
              SB.sandbox mapIMask
                (SModTr.trans (Γ := Γ) (α := α) (β := β) mapISp
                  (iterC (E := crisE.{g+1} «Σ») (R := Unit)
                    (I := Z.{g+1}) loopBody
                    (zOfInt (Int.ofNat cur) : Z.{g+1}))) ;;;
                SB.sandbox mapIMask
                  (SModTr.trans (Γ := Γ) (α := α) (β := β) mapISp
                    (vret <-
                      Ret (E := crisE.{g+1} «Σ»)
                        (R := val.{g+1}) Vundef ;;
                      Ret (E := crisE.{g+1} «Σ»)
                        (((vret : val.{g+1})↑) : Any.t.{g+1})))
            have HmemStoreLeft : PartialMap.get? (sandbox_fnsemmap
                  (Mod.fnsems (MemA.t (Γ := Γ) (α := α) (β := β)
                    (τ := τ) sp_mem)))
                  (fname.funid (fn_name MemHdr.store.{g+1})) =
                some (some (SB.sandbox_body (SMod.fnsem_to_mod
                  (Γ := Γ) (α := α) (β := β) sp_mem
                  (memA_store_fnsem («Σ» := «Σ»))))) := by
              exact smod_sandbox_lookup_of_fnsems
                (Γ := Γ) (α := α) (β := β) sp_mem
                (MemA.smod («Σ» := «Σ»))
                (memA_fnsems_lookup_store («Σ» := «Σ») (α := α))
            have HmemStoreLinked : PartialMap.get? flt
                  (fname.funid (fn_name MemHdr.store.{g+1})) =
                PartialMap.get? (sandbox_fnsemmap
                  (Mod.fnsems (MemA.t (Γ := Γ) (α := α) (β := β)
                    (τ := τ) sp_mem)))
                  (fname.funid (fn_name MemHdr.store.{g+1})) := by
              dsimp [flt]
              unfold TGT
              exact cStart_sandbox_lookup_fnsems_r_2
                (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ))
                (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
                (fname.funid (fn_name MemHdr.store.{g+1})) WFT
                (cStart_sandbox_lookup_dom_of_some HmemStoreLeft)
            have HmemStore : PartialMap.get? flt
                  (fname.funid (fn_name MemHdr.store.{g+1})) =
                some (some (SB.sandbox_body
                  (MemA.mask («Σ» := «Σ»),
                    SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_mem
                      (fsp_some (MemA.store («Σ» := «Σ»)),
                        fbody_trivial)))) := by
              rw [HmemStoreLinked, HmemStoreLeft]
              rfl
            letI hNoStoreSpec : COptionNorm
                (PartialMap.get? mapISp.1
                  (fname.funid (fn_name MemHdr.store.{g+1}))) none := ⟨rfl⟩
            have Hloop : ∀ cur rem : Nat, cur + rem = n →
                ⊢@{iProp «Σ»} iprop(
                  MapM.pending («Σ» := «Σ») -∗
                  (MapM.v_size ↦src
                    (((zOfInt (Int.ofNat n) : Z.{g+1})↑) : Any.t.{g+1})) -∗
                  (MapM.v_map ↦src
                    ((((fun _ : Z.{g+1} => zOfInt 0) :
                      Z.{g+1} → Z.{g+1})↑) : Any.t.{g+1})) -∗
                  (MapI.v_hptr ↦tgt
                    (((Vptr (blk, 0) : val.{g+1})↑) : Any.t.{g+1})) -∗
                  IstEq (STATE := STATE) (MemA.t (Γ := Γ) (α := α) (β := β)
                    (τ := τ) sp_mem) -∗
                  mem_points_to («Σ» := «Σ») (blk, 0)
                    (DFrac.own (1 : Qp))
                    (List.replicate cur (Vint 0 : val.{g+1}) ++
                      List.replicate rem Vundef) -∗
                  wsim (Γ := Γ) (α := α) (β := β) fls flt
                    (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                      (τ := τ) (sp_mem := sp_mem) STATE)
                    (∅, ∅) ibot Any.t.{g+1} Any.t.{g+1}
                    (ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) (τ := τ)
                      (sp_mem := sp_mem) STATE))
                    true true
                    (Ret (E := crisE.{g+1} «Σ»)
                      (((Vundef : val.{g+1})↑) : Any.t.{g+1}))
                    (loopProg cur)) := by
              intro cur rem Hsum
              induction rem generalizing cur with
              | zero =>
                  have Hcur : cur = n := by omega
                  subst cur
                  iintro P SIZES MAPS HPTR MEMEQ M
                  unfold loopProg loopBody
                  rw [unfold_iterC]
                  simp [zOfInt, ITree.on_left]
                  cStepsT
                  cStepsT
                  iapply wsim_ret
                  iunfold ist_with_eq
                  isplitl []
                  · ipure_intro
                    rfl
                  · iunfold IstFull
                    isplitl [P SIZES MAPS HPTR M]
                    · iunfold Ist
                      iright
                      isplitl [P]
                      · iexact P
                      · iexists (blk, 0)
                        iexists (fun _ : Z.{g+1} => zOfInt 0)
                        iexists (zOfInt (Int.ofNat n) : Z.{g+1})
                        isimp only [zOfInt]
                        iframe
                        iunfold mem_points_to
                        iunfold mem_points_to in M
                        have HzeroList :
                            fun_to_list (fun _ : Z.{g+1} => zOfInt 0)
                                (zOfInt (Int.ofNat n) : Z.{g+1}).down.toNat =
                              List.replicate n (Vint 0 : val.{g+1}) := by
                          change fun_to_list
                            (fun _ : Z.{g+1} => zOfInt 0) n =
                              List.replicate n (Vint 0 : val.{g+1})
                          exact fun_to_list_replicate n
                        simp only [zOfInt] at HzeroList
                        rw [HzeroList]
                        iexact M
                    · iexact MEMEQ
              | succ rem ih =>
                  iintro P SIZES MAPS HPTR MEMEQ M
                  have HcurLt : cur < n := by omega
                  have Hnext : cur + 1 + rem = n := by omega
                  have HlistLookup :
                      (List.replicate cur (Vint 0 : val.{g+1}) ++
                        List.replicate (rem + 1) (Vundef : val.{g+1}))[cur]? =
                        some (Vundef : val.{g+1}) := by
                    simp
                  iunfold mem_points_to in M
                  ihave Hacc := BigSepL.bigSepL_insert_acc HlistLookup $$ M
                  icases Hacc with ⟨IP, Mback⟩
                  have Hvadd :
                      vadd (Vptr (blk, 0) : val.{g+1})
                          (Vint ((cur : Int) * 8)) =
                        some (Vptr (blk, (cur : Int)) : val.{g+1}) := by
                    unfold vadd scale_int
                    simp [Int.dvd_mul_left, Int.mul_ediv_cancel]
                  unfold loopProg loopBody
                  rw [unfold_iterC]
                  simp [zOfInt, HcurLt]
                  cStepsT
                  rw [Hvadd]
                  cStepsT
                  cNormT
                  replace_t
                  · exact CProgNormT.eq
                  · have hMemCall
                        (k : Any.t.{g+1} →
                          itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
                        msim_call_tgt (fn_name MemHdr.store.{g+1})
                            ((([Vptr (blk, (cur : Int)), Vint 0] :
                              List val.{g+1})↑) : Any.t.{g+1}) k =
                          (x <- MemTactics.mem_call («Σ» := «Σ»)
                              MemHdr.store.{g+1}
                              [Vptr (blk, (cur : Int)), Vint 0] ;;
                            k x) := by
                        rfl
                    rw [hMemCall]
                    iapply (MemTactics.wsim_mem_store
                      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                      (fl_s := fls) (fl_t := flt)
                      (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) (τ := τ) (sp_mem := sp_mem) STATE)
                      (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ)
                        (sp_mem := sp_mem) STATE))
                      (ps := true) (pt := true) (sp := sp_mem)
                      (b := blk) (ofs := (cur : Int))
                      (v := Vint 0) (v' := Vundef)
                      (msk := MemA.mask («Σ» := «Σ»))
                      (k_s := _) (k_t := _) (E1 := ∅) (E2 := ∅)
                      (grel := ibot)
                      HmemStore
                      (memA_mask_img («Σ» := «Σ») (α := α))) $$ IP
                    iintro IP
                    letI hStoreDown : COptionNorm
                        (Any.downcast (T := val.{g+1})
                          (((Vint 0 : val.{g+1})↑) : Any.t.{g+1}))
                        (some (Vint 0 : val.{g+1})) :=
                      ⟨Any.upcast_downcast (Vint 0 : val.{g+1})⟩
                    cStepsT
                    ihave Hrec := ih (cur + 1) Hnext
                    isimp only [zOfInt] at Hrec
                    ihave Hrec := Hrec $$ P SIZES MAPS HPTR MEMEQ
                    have HsuccZ :
                        (zOfInt (Int.ofNat (cur + 1)) : Z.{g+1}) =
                          ⟨Int.ofNat cur + 1⟩ := by
                      simp [zOfInt]
                    ieval (unfold loopProg loopBody; rewrite [HsuccZ]) in Hrec
                    ieval (simp [zOfInt, itreeS.bind_ret_l]) in Hrec
                    simp only [ITree.on_left]
                    iapply Hrec
                    ihave Mlist := Mback $$ IP
                    have HlistUpdate :
                        List.replicate cur (Vint 0 : val.{g+1}) ++
                          (List.replicate (rem + 1)
                            (Vundef : val.{g+1})).set 0 (Vint 0) =
                        List.replicate (cur + 1) (Vint 0 : val.{g+1}) ++
                          List.replicate rem (Vundef : val.{g+1}) := by
                      rw [← repeat_update cur rem (Vint 0 : val.{g+1})
                        (Vundef : val.{g+1}) (Vundef : val.{g+1})]
                      simp [List.replicate_succ]
                    ieval (rewrite [HlistUpdate]) in Mlist
                    iunfold mem_points_to
                    ieval (simp)
                    iexact Mlist
            cNormT
            ihave Hdone := Hloop 0 n (by simp) $$
              P SIZES MAPS HPTR MEMEQ
            ieval (unfold loopProg loopBody) in Hdone
            ieval (simp only [itreeS.bind_ret_l]) in Hdone
            iapply Hdone
            isimp only [List.replicate_zero, List.nil_append]
            isimp at M
            iexact M
  · icases Halloc with ⟨P', _⟩
    iexfalso
    ihave BAD := MapM.pending_unique $$ P P'
    iexact BAD
@[rocq_alias MapIM.simF_get]
theorem simF_get [STATE : stateGS «Σ»]
    (MapInSp : MapM.sp («Σ» := «Σ») ⊆ sp_s) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (α := α) (β := β) (τ := τ)
        (sp_s := sp_s) (sp_mem := sp_mem))
      (Kt := TGT (α := α) (β := β) (τ := τ) (sp_mem := sp_mem))
      (Ist := IstFull (α := α) (β := β) (τ := τ) (sp_mem := sp_mem) STATE)
      (fname.funid (fn_name MapHdr.get.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  have Hsrc := smod_link_left_sandbox_lookup_of_fnsems
    (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s
    (MapM.smod («Σ» := «Σ»))
    (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
    (mapM_fnsems_lookup_get («Σ» := «Σ»)) WFS
  change PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
    (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp_s
      (MapM.smod («Σ» := «Σ»)) ★
      MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
      (fname.funid (fn_name MapHdr.get.{g+1})) = some (some fs) at Hfs
  rw [Hsrc] at Hfs
  cases Hfs
  iexists (SB.sandbox_body (SMod.fnsem_to_mod
    (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (mapI_get_fnsem («Σ» := «Σ»))))
  isplitl []
  · ipure_intro
    exact smod_link_left_sandbox_lookup_of_fnsems
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (∅ : specmap.{g+1} «Σ»)
      (MapI.smod («Σ» := «Σ»))
      (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
      (mapI_fnsems_lookup_get («Σ» := «Σ»)) WFT
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (sp_mem := sp_mem) STATE) => IST
  unfold MapI.get MapM.get
  cStepsS
  iintro %idx
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MapM.get_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, Harg⟩
  ipure Hvarg
  ipure Harg
  have Harg' : arg =
      ((([Vint idx.down] : List val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvarg.symm.trans Harg
  rw [Harg']
  iunfold IstFull in IST
  icases IST with ⟨IST, MEMEQ⟩
  iunfold Ist in IST
  icases IST with (Hinit | Halloc)
  · icases Hinit with ⟨SIZES, MAPS, HPTR⟩
    letI hVargDown : COptionNorm
        (Any.downcast (T := List val.{g+1}) varg)
        (some [Vint idx.down]) :=
      ⟨by rw [Harg]; exact Any.upcast_downcast _⟩
    letI hArg : COptionNorm (pargs [Tint] [Vint idx.down]) (some idx) :=
      ⟨by cases idx; rfl⟩
    rw [hVargDown.eq]
    cNormS
    rw [hArg.eq]
    cStepsS
    cNormS
    cStepsS
    iexists ((((zOfInt 0 : Z.{g+1})↑) : Any.t.{g+1}))
    isplitl [SIZES]
    · iexact SIZES
    · iintro SIZES
      cStepsS
      iintro %Hrange
      simp [zOfInt] at Hrange
      omega
  · icases Halloc with ⟨P, %bofs, %f, %sz, SIZES, MAPS, HPTR, M⟩
    rcases bofs with ⟨blk, ofs⟩
    letI hVargDown : COptionNorm
        (Any.downcast (T := List val.{g+1}) varg)
        (some [Vint idx.down]) :=
      ⟨by rw [Harg]; exact Any.upcast_downcast _⟩
    letI hArg : COptionNorm (pargs [Tint] [Vint idx.down]) (some idx) :=
      ⟨by cases idx; rfl⟩
    rw [hVargDown.eq]
    cNormS
    rw [hArg.eq]
    cStepsS
    cNormS
    cStepsS
    iexists ((((sz↑) : Any.t.{g+1})))
    isplitl [SIZES]
    · iexact SIZES
    · iintro SIZES
      cStepsS
      iintro %Hrange
      cNormS
      cStepsS
      iexists ((((f↑) : Any.t.{g+1})))
      isplitl [MAPS]
      · iexact MAPS
      · iintro MAPS
        cStepsS
        cForceS (((Vint ((f idx).down) : val.{g+1})↑) : Any.t.{g+1})
        cForceS
        isplitl []
        · iunfold MapM.get_spec, fspec_simple, fspec_mk
          ipure_intro
          exact ⟨rfl, True.intro⟩
        · rcases Hrange with ⟨HidxNonneg0, HidxLt⟩
          have HidxNonneg : (0 : Int) ≤ idx.down := by
            simpa using HidxNonneg0
          have HszPos : 0 < sz.down := by omega
          have HidxNatLt : Int.toNat idx.down < Int.toNat sz.down :=
            (Int.toNat_lt_toNat (n := idx.down) (m := sz.down) HszPos).mpr HidxLt
          have HidxToNat :
              (zOfInt (Int.ofNat (Int.toNat idx.down)) : Z.{g+1}) = idx := by
            cases idx
            simp [zOfInt, Int.toNat_of_nonneg HidxNonneg]
          have HlistLookup :
              (fun_to_list f (Int.toNat sz.down))[Int.toNat idx.down]? =
                some (Vint ((f idx).down) : val.{g+1}) := by
            have H := fun_to_list_lookup (f := f) (sz := Int.toNat sz.down)
              (i := Int.toNat idx.down) HidxNatLt
            rw [HidxToNat] at H
            exact H
          iunfold mem_points_to in M
          ihave Hacc := (BigSepL.bigSepL_lookup_acc HlistLookup).1 $$ M
          icases Hacc with ⟨IP, Mback⟩
          cStepsT
          rw [hArg.eq]
          cNormT
          cStepsT
          iexists (((Vptr (blk, ofs) : val.{g+1})↑) : Any.t.{g+1})
          isplitl [HPTR]
          · iexact HPTR
          · iintro HPTR
            letI hHptrDown : COptionNorm
                (Any.downcast (T := val.{g+1})
                  (((Vptr (blk, ofs) : val.{g+1})↑) : Any.t.{g+1}))
                (some (Vptr (blk, ofs) : val.{g+1})) :=
              ⟨Any.upcast_downcast (Vptr (blk, ofs) : val.{g+1})⟩
            have Hvadd :
                (vadd (Vptr (blk, ofs) : val.{g+1})
                  (Vint (idx.down * 8))) =
                some (Vptr (blk, ofs + Int.ofNat idx.down.toNat) : val.{g+1}) := by
              unfold vadd scale_int
              simp [Int.dvd_mul_left, Int.mul_ediv_cancel, HidxNonneg,
                Int.toNat_of_nonneg HidxNonneg]
            cNormT
            rw [Hvadd]
            letI hNoSpec : COptionNorm
                (PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
                  (fname.funid (fn_name MemHdr.load.{g+1}))) none := ⟨rfl⟩
            cStepsT
            cNormT
            replace_t
            · exact CProgNormT.eq
            · have hMemCall
                  (k : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
                  msim_call_tgt (fn_name MemHdr.load.{g+1})
                      ((([Vptr (blk, ofs + Int.ofNat idx.down.toNat)] :
                        List val.{g+1})↑) : Any.t.{g+1}) k =
                    (x <- MemTactics.mem_call («Σ» := «Σ») MemHdr.load.{g+1}
                        [Vptr (blk, ofs + Int.ofNat idx.down.toNat)] ;;
                      k x) := by
                  rfl
              rw [hMemCall]
              have HmemLoadLeft : PartialMap.get? (sandbox_fnsemmap
                    (Mod.fnsems (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
                    (fname.funid (fn_name MemHdr.load.{g+1})) =
                  some (some (SB.sandbox_body (SMod.fnsem_to_mod
                    (Γ := Γ) (α := α) (β := β) sp_mem
                    (memA_load_fnsem («Σ» := «Σ»))))) := by
                exact smod_sandbox_lookup_of_fnsems (Γ := Γ) (α := α) (β := β) sp_mem
                  (MemA.smod («Σ» := «Σ»))
                  (memA_fnsems_lookup_load («Σ» := «Σ») (α := α))
              have HmemLoadLinked : PartialMap.get?
                    (sandbox_fnsemmap (Mod.fnsems
                      (TGT (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
                    (fname.funid (fn_name MemHdr.load.{g+1})) =
                  PartialMap.get? (sandbox_fnsemmap
                    (Mod.fnsems (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
                    (fname.funid (fn_name MemHdr.load.{g+1})) := by
                unfold TGT
                exact cStart_sandbox_lookup_fnsems_r_2
                  (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ))
                  (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
                  (fname.funid (fn_name MemHdr.load.{g+1})) WFT
                  (cStart_sandbox_lookup_dom_of_some HmemLoadLeft)
              have HmemLoad : PartialMap.get?
                    (sandbox_fnsemmap (Mod.fnsems
                      (TGT (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
                    (fname.funid (fn_name MemHdr.load.{g+1})) =
                  some (some (SB.sandbox_body
                    (MemA.mask («Σ» := «Σ»),
                      SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_mem
                        (fsp_some (MemA.load («Σ» := «Σ»)), fbody_trivial)))) := by
                rw [HmemLoadLinked, HmemLoadLeft]
                rfl
              iapply (MemTactics.wsim_mem_load_memA (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) (sp := sp_mem)
                (b := blk) (ofs := ofs + Int.ofNat idx.down.toNat)
                (q := (1 : Qp)) (v := Vint (f idx).down)) $$ %?_ IP
              · exact HmemLoad
              iintro IP
              letI hLoadDown : COptionNorm
                  (Any.downcast (T := val.{g+1})
                    (((Vint (f idx).down : val.{g+1})↑) : Any.t.{g+1}))
                  (some (Vint (f idx).down : val.{g+1})) :=
                ⟨Any.upcast_downcast (Vint (f idx).down : val.{g+1})⟩
              letI hUnint : COptionNorm
                  (unint (Vint (f idx).down : val.{g+1})) (some (f idx)) :=
                ⟨by cases f idx; rfl⟩
              cStepsT
              rw [hUnint.eq]
              cStepsT
              iapply wsim_ret
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                rfl
              · have HsetSame :
                    (fun_to_list f (Int.toNat sz.down)).set idx.down.toNat
                        (Vint (f idx).down : val.{g+1}) =
                      fun_to_list f (Int.toNat sz.down) := by
                  apply List.ext_getElem?
                  intro j
                  rw [List.getElem?_set]
                  by_cases hij : idx.down.toNat = j
                  · subst j
                    rcases List.getElem?_eq_some_iff.mp HlistLookup with ⟨hlt, hval⟩
                    simp [hlt, hval]
                  · simp [hij]
                ihave M := Mback $$ IP
                ieval (rewrite [HsetSame]) in M
                iunfold IstFull
                isplitl [P SIZES MAPS HPTR M]
                · iunfold Ist
                  iright
                  iframe
                  iunfold mem_points_to
                  isimpl
                  iexact M
                · iexact MEMEQ
@[rocq_alias MapIM.simF_set]
theorem simF_set [STATE : stateGS «Σ»]
    (MapInSp : MapM.sp («Σ» := «Σ») ⊆ sp_s) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (α := α) (β := β) (τ := τ)
        (sp_s := sp_s) (sp_mem := sp_mem))
      (Kt := TGT (α := α) (β := β) (τ := τ) (sp_mem := sp_mem))
      (Ist := IstFull (α := α) (β := β) (τ := τ) (sp_mem := sp_mem) STATE)
      (fname.funid (fn_name MapHdr.set.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  have Hsrc := smod_link_left_sandbox_lookup_of_fnsems
    (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s
    (MapM.smod («Σ» := «Σ»))
    (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
    (mapM_fnsems_lookup_set («Σ» := «Σ»)) WFS
  change PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
    (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp_s
      (MapM.smod («Σ» := «Σ»)) ★
      MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
      (fname.funid (fn_name MapHdr.set.{g+1})) = some (some fs) at Hfs
  rw [Hsrc] at Hfs
  cases Hfs
  iexists (SB.sandbox_body (SMod.fnsem_to_mod
    (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (mapI_set_fnsem («Σ» := «Σ»))))
  isplitl []
  · ipure_intro
    exact smod_link_left_sandbox_lookup_of_fnsems
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (∅ : specmap.{g+1} «Σ»)
      (MapI.smod («Σ» := «Σ»))
      (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
      (mapI_fnsems_lookup_set («Σ» := «Σ»)) WFT
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (sp_mem := sp_mem) STATE) => IST
  unfold MapI.set MapM.set
  cStepsS
  iintro %kv
  rcases kv with ⟨idx, v⟩
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MapM.set_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, Harg⟩
  ipure Hvarg
  ipure Harg
  have Harg' : arg =
      ((([Vint idx.down, Vint v.down] : List val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvarg.symm.trans Harg
  rw [Harg']
  iunfold IstFull in IST
  icases IST with ⟨IST, MEMEQ⟩
  iunfold Ist in IST
  icases IST with (Hinit | Halloc)
  · icases Hinit with ⟨SIZES, MAPS, HPTR⟩
    letI hVargDown : COptionNorm
        (Any.downcast (T := List val.{g+1}) varg)
        (some [Vint idx.down, Vint v.down]) :=
      ⟨by rw [Harg]; exact Any.upcast_downcast _⟩
    letI hArg : COptionNorm
        (pargs [Tint, Tint] [Vint idx.down, Vint v.down]) (some (idx, v)) :=
      ⟨by cases idx; cases v; rfl⟩
    rw [hVargDown.eq]
    cNormS
    rw [hArg.eq]
    cStepsS
    cNormS
    cStepsS
    iexists ((((zOfInt 0 : Z.{g+1})↑) : Any.t.{g+1}))
    isplitl [SIZES]
    · iexact SIZES
    · iintro SIZES
      cStepsS
      iintro %Hrange
      simp [zOfInt] at Hrange
      omega
  · icases Halloc with ⟨P, %bofs, %f, %sz, SIZES, MAPS, HPTR, M⟩
    rcases bofs with ⟨blk, ofs⟩
    letI hVargDown : COptionNorm
        (Any.downcast (T := List val.{g+1}) varg)
        (some [Vint idx.down, Vint v.down]) :=
      ⟨by rw [Harg]; exact Any.upcast_downcast _⟩
    letI hArg : COptionNorm
        (pargs [Tint, Tint] [Vint idx.down, Vint v.down]) (some (idx, v)) :=
      ⟨by cases idx; cases v; rfl⟩
    rw [hVargDown.eq]
    cNormS
    rw [hArg.eq]
    cStepsS
    cNormS
    cStepsS
    iexists ((((sz↑) : Any.t.{g+1})))
    isplitl [SIZES]
    · iexact SIZES
    · iintro SIZES
      cStepsS
      iintro %Hrange
      rcases Hrange with ⟨HidxNonneg0, HidxLt⟩
      have HidxNonneg : (0 : Int) ≤ idx.down := by
        simpa using HidxNonneg0
      have HszPos : 0 < sz.down := by omega
      have HidxNatLt : Int.toNat idx.down < Int.toNat sz.down :=
        (Int.toNat_lt_toNat (n := idx.down) (m := sz.down) HszPos).mpr HidxLt
      have HidxToNat :
          (zOfInt (Int.ofNat (Int.toNat idx.down)) : Z.{g+1}) = idx := by
        cases idx
        simp [zOfInt, Int.toNat_of_nonneg HidxNonneg]
      have HlistLookup :
          (fun_to_list f (Int.toNat sz.down))[Int.toNat idx.down]? =
            some (Vint ((f idx).down) : val.{g+1}) := by
        have H := fun_to_list_lookup (f := f) (sz := Int.toNat sz.down)
          (i := Int.toNat idx.down) HidxNatLt
        rw [HidxToNat] at H
        exact H
      iunfold mem_points_to in M
      ihave Hacc := BigSepL.bigSepL_insert_acc HlistLookup $$ M
      icases Hacc with ⟨IP, Mback⟩
      cStepsT
      rw [hArg.eq]
      cNormT
      cStepsT
      iexists (((Vptr (blk, ofs) : val.{g+1})↑) : Any.t.{g+1})
      isplitl [HPTR]
      · iexact HPTR
      · iintro HPTR
        letI hHptrDown : COptionNorm
            (Any.downcast (T := val.{g+1})
              (((Vptr (blk, ofs) : val.{g+1})↑) : Any.t.{g+1}))
            (some (Vptr (blk, ofs) : val.{g+1})) :=
          ⟨Any.upcast_downcast (Vptr (blk, ofs) : val.{g+1})⟩
        have Hvadd :
            vadd (Vptr (blk, ofs) : val.{g+1}) (Vint (idx.down * 8)) =
              some (Vptr (blk, ofs + Int.ofNat idx.down.toNat) : val.{g+1}) := by
          unfold vadd scale_int
          simp [Int.dvd_mul_left, Int.mul_ediv_cancel,
            Int.toNat_of_nonneg HidxNonneg]
        cNormT
        rw [Hvadd]
        letI hNoSpec : COptionNorm
            (PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
              (fname.funid (fn_name MemHdr.store.{g+1}))) none := ⟨rfl⟩
        cStepsT
        cNormT
        replace_t
        · exact CProgNormT.eq
        · have hMemCall
              (k : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
              msim_call_tgt (fn_name MemHdr.store.{g+1})
                  ((([Vptr (blk, ofs + Int.ofNat idx.down.toNat),
                    Vint v.down] : List val.{g+1})↑) : Any.t.{g+1}) k =
                (x <- MemTactics.mem_call («Σ» := «Σ») MemHdr.store.{g+1}
                    [Vptr (blk, ofs + Int.ofNat idx.down.toNat), Vint v.down] ;;
                  k x) := by
              rfl
          rw [hMemCall]
          have HmemStoreLeft : PartialMap.get? (sandbox_fnsemmap
                (Mod.fnsems (MemA.t (Γ := Γ) (α := α) (β := β)
                  (τ := τ) sp_mem)))
                (fname.funid (fn_name MemHdr.store.{g+1})) =
              some (some (SB.sandbox_body (SMod.fnsem_to_mod
                (Γ := Γ) (α := α) (β := β) sp_mem
                (memA_store_fnsem («Σ» := «Σ»))))) := by
            exact smod_sandbox_lookup_of_fnsems
              (Γ := Γ) (α := α) (β := β) sp_mem
              (MemA.smod («Σ» := «Σ»))
              (memA_fnsems_lookup_store («Σ» := «Σ») (α := α))
          have HmemStoreLinked : PartialMap.get?
                (sandbox_fnsemmap (Mod.fnsems
                  (TGT (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
                (fname.funid (fn_name MemHdr.store.{g+1})) =
              PartialMap.get? (sandbox_fnsemmap
                (Mod.fnsems (MemA.t (Γ := Γ) (α := α) (β := β)
                  (τ := τ) sp_mem)))
                (fname.funid (fn_name MemHdr.store.{g+1})) := by
            unfold TGT
            exact cStart_sandbox_lookup_fnsems_r_2
              (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ))
              (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
              (fname.funid (fn_name MemHdr.store.{g+1})) WFT
              (cStart_sandbox_lookup_dom_of_some HmemStoreLeft)
          have HmemStore : PartialMap.get?
                (sandbox_fnsemmap (Mod.fnsems
                  (TGT (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
                (fname.funid (fn_name MemHdr.store.{g+1})) =
              some (some (SB.sandbox_body
                (MemA.mask («Σ» := «Σ»),
                  SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_mem
                    (fsp_some (MemA.store («Σ» := «Σ»)), fbody_trivial)))) := by
            rw [HmemStoreLinked, HmemStoreLeft]
            rfl
          iapply (MemTactics.wsim_mem_store
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (fl_s := sandbox_fnsemmap (Mod.fnsems
              (SRC (Γ := Γ) (α := α) (β := β) (τ := τ)
                (sp_s := sp_s) (sp_mem := sp_mem))))
            (fl_t := sandbox_fnsemmap (Mod.fnsems
              (TGT (Γ := Γ) (α := α) (β := β) (τ := τ)
                (sp_mem := sp_mem))))
            (Ist := IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) (sp_mem := sp_mem) STATE)
            (RR := ist_with_eq (IstFull (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (sp_mem := sp_mem) STATE))
            (ps := true) (pt := true)
            (sp := sp_mem) (b := blk)
            (ofs := ofs + Int.ofNat idx.down.toNat)
            (v := Vint v.down) (v' := Vint (f idx).down)
            (msk := MemA.mask («Σ» := «Σ»))
            (k_s := _) (k_t := _)
            (E1 := ∅) (E2 := ∅) (grel := ibot)
            HmemStore (memA_mask_img («Σ» := «Σ») (α := α))) $$ IP
          iintro IP
          letI hStoreDown : COptionNorm
              (Any.downcast (T := val.{g+1})
                (((Vint 0 : val.{g+1})↑) : Any.t.{g+1}))
              (some (Vint 0 : val.{g+1})) :=
            ⟨Any.upcast_downcast (Vint 0 : val.{g+1})⟩
          cStepsT
          cNormS
          cStepsS
          iexists ((((f↑) : Any.t.{g+1})))
          isplitl [MAPS]
          · iexact MAPS
          · iintro MAPS
            cNormS
            iapply wsim_sput_src
            isplitl [MAPS]
            · iexact MAPS
            · iintro MAPS
              cStepsS
              cForceS (((Vundef : val.{g+1})↑) : Any.t.{g+1})
              cForceS
              isplitl []
              · iunfold MapM.set_spec, fspec_simple, fspec_mk
                ipure_intro
                exact ⟨rfl, True.intro⟩
              · cStepsT
                cStepsS
                iapply wsim_ret
                iunfold ist_with_eq
                isplitl []
                · ipure_intro
                  rfl
                · ihave Mlist := Mback $$ IP
                  ieval (rewrite [fun_to_list_update, HidxToNat]) in Mlist
                  iunfold IstFull
                  isplitl [P SIZES MAPS HPTR Mlist]
                  · iunfold Ist
                    iright
                    iframe
                    iunfold mem_points_to
                    isimpl
                    iexact Mlist
                  · iexact MEMEQ
@[rocq_alias MapIM.simF_set_by_user]
theorem simF_set_by_user [STATE : stateGS «Σ»]
    (MapInSp : MapM.sp («Σ» := «Σ») ⊆ sp_s) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (α := α) (β := β) (τ := τ)
        (sp_s := sp_s) (sp_mem := sp_mem))
      (Kt := TGT (α := α) (β := β) (τ := τ) (sp_mem := sp_mem))
      (Ist := IstFull (α := α) (β := β) (τ := τ) (sp_mem := sp_mem) STATE)
      (fname.funid (fn_name MapHdr.set_by_user.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fs %Hfs
  have Hsrc := smod_link_left_sandbox_lookup_of_fnsems
    (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s
    (MapM.smod («Σ» := «Σ»))
    (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
    (mapM_fnsems_lookup_set_by_user («Σ» := «Σ»)) WFS
  change PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
    (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp_s
      (MapM.smod («Σ» := «Σ»)) ★
      MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)))
      (fname.funid (fn_name MapHdr.set_by_user.{g+1})) = some (some fs) at Hfs
  rw [Hsrc] at Hfs
  cases Hfs
  iexists (SB.sandbox_body (SMod.fnsem_to_mod
    (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (mapI_set_by_user_fnsem («Σ» := «Σ»))))
  isplitl []
  · ipure_intro
    exact smod_link_left_sandbox_lookup_of_fnsems
      (Γ := Γ) (α := α) (β := β) (τ := τ)
      (∅ : specmap.{g+1} «Σ»)
      (MapI.smod («Σ» := «Σ»))
      (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
      (mapI_fnsems_lookup_set_by_user («Σ» := «Σ»)) WFT
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (sp_mem := sp_mem) STATE) => IST
  unfold MapI.set_by_user MapM.set_by_user
  cNormS
  iapply wsim_take_src_fspec
  iintro %idx
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MapM.set_by_user_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, Harg⟩
  ipure Hvarg
  ipure Harg
  have Harg' : arg = ((([Vint idx.down] : List val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvarg.symm.trans Harg
  rw [Harg']
  letI hVargDown : COptionNorm (Any.downcast (T := List val.{g+1}) varg)
      (some [Vint idx.down]) := ⟨by rw [Harg]; exact Any.upcast_downcast _⟩
  letI hArg : COptionNorm (pargs [Tint] [Vint idx.down]) (some idx) :=
    ⟨by cases idx; rfl⟩
  rw [hVargDown.eq]
  cNormS
  rw [hArg.eq]
  cNormS
  cStepsT
  rw [hArg.eq]
  cNormT
  cStepsS
  iapply wsim_io
  iintro %inp
  have HSetSpecS0 : PartialMap.get? (MapM.sp («Σ» := «Σ»)).1
      (fname.funid (fn_name MapHdr.set.{g+1})) =
        some ((MapM.set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»)) := by
    rfl
  have HSetSpecS : PartialMap.get? sp_s.1 (fname.funid (fn_name MapHdr.set.{g+1})) =
      some ((MapM.set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»)) :=
    MapInSp.1 _ _ HSetSpecS0
  letI : COptionNorm (PartialMap.get? sp_s.1 (fname.funid (fn_name MapHdr.set.{g+1})))
      (some ((MapM.set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»))) := ⟨HSetSpecS⟩
  cStepsS
  replace_s <;> try rw [HSetSpecS]
  cNormS
  cStepsS
  let vin : Z.{g+1} := zOfInt inp.down
  cForceS (idx, vin)
  cForceS ((([Vint idx.down, Vint inp.down] : List val.{g+1})↑) : Any.t.{g+1})
  iapply wsim_guarantee_src
  isplitl []
  · iunfold MapM.set_spec, fspec_simple, fspec_mk
    ipure_intro
    exact ⟨rfl, rfl⟩
  · cStepsS
    have HNoSetSpecT :
        PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
          (fname.funid (fn_name MapHdr.set.{g+1})) = none := by
      rfl
    letI : COptionNorm
        (PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
          (fname.funid (fn_name MapHdr.set.{g+1}))) none := ⟨HNoSetSpecT⟩
    cStepsT
    replace_t <;> try rw [HNoSetSpecT]
    cNormT
    cStepsT
    cCall [IST] as (ret) IST
    iapply wsim_take_src
    iintro %vret
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold MapM.set_spec, fspec_simple, fspec_mk in ASM
    icases ASM with ⟨Hret, TEMP⟩
    ipure Hret
    rw [Hret]
    cStepsS
    cStepsT
    cases hRet : (Any.downcast (T := val.{g+1}) ret) with
    | none =>
        letI : COptionNorm (Any.downcast (T := val.{g+1}) ret) none := ⟨hRet⟩
        cStepsS
        iintro %empty
        exact False.elim empty.down.down
    | some rv =>
        letI : COptionNorm (Any.downcast (T := val.{g+1}) ret) (some rv) := ⟨hRet⟩
        cStepsS
        cStepsT
        iapply wsim_choose_src
        iexists (((rv : val.{g+1})↑) : Any.t.{g+1})
        cNormS
        iapply wsim_guarantee_src
        isplitl []
        · iunfold MapM.set_by_user_spec, fspec_simple, fspec_mk
          isplitl []
          · ipure_intro
            rfl
          · iemp_intro
        · cNormS
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro
            rfl
          · iexact IST

private theorem mapM_dom_mapI_dom (fn : fname) :
    fn ∈ FinMapDom.dom (Mod.fnsems
      (MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s)) →
    fn ∈ FinMapDom.dom (Mod.fnsems
      (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ))) := by
  intro Hfn
  rw [Iris.Std.elem_of_dom] at Hfn ⊢
  simp [MapM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, MapM.smod,
    MapM.fnsems, cStart_lookup_extTreeMap_map] at Hfn
  by_cases hinit : fname.funid (fn_name MapHdr.init.{g+1}) = fn
  · rw [← hinit]
    simp [MapI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, MapI.smod,
      MapI.fnsems, cStart_lookup_extTreeMap_map]
    rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
    rfl
  · rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne hinit] at Hfn
    by_cases hget : fname.funid (fn_name MapHdr.get.{g+1}) = fn
    · rw [← hget]
      simp [MapI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, MapI.smod,
        MapI.fnsems, cStart_lookup_extTreeMap_map]
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
      rfl
    · rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne hget] at Hfn
      by_cases hset : fname.funid (fn_name MapHdr.set.{g+1}) = fn
      · rw [← hset]
        simp [MapI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, MapI.smod,
          MapI.fnsems, cStart_lookup_extTreeMap_map]
        rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
        rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
        rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
        rfl
      · rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne hset] at Hfn
        by_cases hsetuser : fname.funid (fn_name MapHdr.set_by_user.{g+1}) = fn
        · rw [← hsetuser]
          simp [MapI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, MapI.smod,
            MapI.fnsems, cStart_lookup_extTreeMap_map]
          rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
          rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
          rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
          rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
          rfl
        · rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert_ne hsetuser] at Hfn
          change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn).isSome = true at Hfn
          rw [Iris.Std.lookup_empty] at Hfn
          cases Hfn

set_option maxHeartbeats 2000000 in
private theorem sim_fun_of_mapM_dom [STATE : stateGS «Σ»]
    (MapInSp : MapM.sp («Σ» := «Σ») ⊆ sp_s) :
    ∀ fn, fn ∈ FinMapDom.dom (Mod.fnsems
      (MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s)) →
      ⊢@{iProp «Σ»} ISim.sim_fun (α := α) (β := β)
        (ctx := contextuality.open)
        (Ks := SRC (α := α) (β := β) (τ := τ) (sp_s := sp_s)
          (sp_mem := sp_mem))
        (Kt := TGT (α := α) (β := β) (τ := τ) (sp_mem := sp_mem))
        (Ist := IstFull (α := α) (β := β) (τ := τ)
          (sp_mem := sp_mem) STATE) fn := by
  intro fn Hfn
  change fn ∈ FinMapDom.dom (Mod.fnsems
    (MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s)) at Hfn
  rw [Iris.Std.elem_of_dom] at Hfn
  simp [MapM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, MapM.smod, MapM.fnsems,
    cStart_lookup_extTreeMap_map] at Hfn
  by_cases hinit : fname.funid (fn_name MapHdr.init.{g+1}) = fn
  · rw [← hinit]
    exact simF_init (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      (sp_s := sp_s) (sp_mem := sp_mem) MapInSp
  · rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne hinit] at Hfn
    by_cases hget : fname.funid (fn_name MapHdr.get.{g+1}) = fn
    · rw [← hget]
      exact simF_get (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (sp_s := sp_s) (sp_mem := sp_mem) MapInSp
    · rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne hget] at Hfn
      by_cases hset : fname.funid (fn_name MapHdr.set.{g+1}) = fn
      · rw [← hset]
        exact simF_set (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (sp_s := sp_s) (sp_mem := sp_mem) MapInSp
      · rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne hset] at Hfn
        by_cases hsetuser : fname.funid (fn_name MapHdr.set_by_user.{g+1}) = fn
        · rw [← hsetuser]
          exact simF_set_by_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) (sp_s := sp_s) (sp_mem := sp_mem) MapInSp
        · rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert_ne hsetuser] at Hfn
          change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn).isSome = true at Hfn
          rw [Iris.Std.lookup_empty] at Hfn
          cases Hfn

set_option maxHeartbeats 2000000 in
@[rocq_alias MapIM.sim]
theorem sim
    (MapInSp : MapM.sp («Σ» := «Σ») ⊆ sp_s) :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (SRC (α := α) (β := β) (τ := τ)
        (sp_s := sp_s) (sp_mem := sp_mem))
      (TGT (α := α) (β := β) (τ := τ) (sp_mem := sp_mem)) := by
  iapply (ISim_reflR contextuality.open
    (MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s)
    (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ))
    (MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_mem)
    (Ist («Σ» := «Σ»)))
  · iintro %STATE
    iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      change List.Subperm MapM.scopes MapI.scopes
      exact List.Subperm.refl _
    · iintro SRC TGT
      iunfold state_init_src in SRC
      iunfold state_init_tgt in TGT
      icases SRC with ⟨SRC, _⟩
      icases TGT with ⟨TGT, _⟩
      have SRCEQ :
          state_slice
              (LawfulSet.ofList (Mod.scopes
                (MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s)) :
                GSet String)
              (Mod.initial_st
                (MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s)) =
            (PartialMap.insert
              (PartialMap.singleton MapM.v_map
                (((fun _ : Z.{g+1} => zOfInt 0) :
                  Z.{g+1} → Z.{g+1})↑))
              MapM.v_size ((zOfInt 0 : Z.{g+1})↑) :
              GMap key (Any.t.{g+1})) := by
        apply Std.ExtTreeMap.ext_getElem?_iff.mpr
        rintro ⟨scope, field⟩
        change PartialMap.get? (state_slice
            (LawfulSet.ofList MapM.scopes : GSet String)
            (MapM.initial_st : initMap.{g+1})) (sf scope field) =
          PartialMap.get?
            (PartialMap.insert
              (PartialMap.singleton MapM.v_map
                (((fun _ : Z.{g+1} => zOfInt 0) :
                  Z.{g+1} → Z.{g+1})↑))
              MapM.v_size ((zOfInt 0 : Z.{g+1})↑) :
              GMap key (Any.t.{g+1})) (sf scope field)
        rw [state_slice_lookup]
        simp only [MapM.scopes, MapM.initial_st, MapM.v_map,
          MapM.v_size, sf, Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.LawfulPartialMap.get?_insert,
          Iris.Std.LawfulPartialMap.get?_singleton]
        by_cases hs : scope = "Map" <;>
          by_cases hm : field = "map" <;>
          by_cases hz : field = "size" <;>
          simp [hs, hm, hz, eq_comm, PartialMap.ofList,
            Iris.Std.get?_empty]
      have TGTEQ :
          state_slice
              (LawfulSet.ofList (Mod.scopes
                (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ))) :
                GSet String)
              (Mod.initial_st
                (MapI.t (Γ := Γ) (α := α) (β := β) (τ := τ))) =
            (PartialMap.singleton MapI.v_hptr
              (((Vnullptr : val.{g+1})↑) : Any.t.{g+1}) :
              GMap key (Any.t.{g+1})) := by
        apply Std.ExtTreeMap.ext_getElem?_iff.mpr
        rintro ⟨scope, field⟩
        change PartialMap.get? (state_slice
            (LawfulSet.ofList MapI.scopes : GSet String)
            (MapI.initial_st : initMap.{g+1})) (sf scope field) =
          PartialMap.get?
            (PartialMap.singleton MapI.v_hptr
              (((Vnullptr : val.{g+1})↑) : Any.t.{g+1}) :
              GMap key (Any.t.{g+1})) (sf scope field)
        rw [state_slice_lookup]
        simp only [MapI.scopes, MapI.initial_st, MapI.v_hptr, sf,
          Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.LawfulPartialMap.get?_insert,
          Iris.Std.LawfulPartialMap.get?_singleton]
        by_cases hs : scope = "Map" <;>
          by_cases hh : field = "hptr" <;>
          simp [hs, hh, eq_comm, PartialMap.ofList,
            Iris.Std.get?_empty]
      ieval (rewrite [SRCEQ]) in SRC
      ieval (rewrite [TGTEQ]) in TGT
      have Hnone :
          PartialMap.get?
              (PartialMap.singleton MapM.v_map
                (((fun _ : Z.{g+1} => zOfInt 0) :
                  Z.{g+1} → Z.{g+1})↑) :
                GMap key (Any.t.{g+1}))
              MapM.v_size = none := by
        apply Iris.Std.LawfulPartialMap.get?_singleton_ne
        simp [MapM.v_map, MapM.v_size, sf]
      ieval (rewrite [equiv_iff.mpr
        (Iris.BI.BigSepM.bigSepM_insert
          (Φ := fun k v => points_to_src k v) Hnone)]) in SRC
      icases SRC with ⟨SIZE, MAP⟩
      ieval (rewrite [equiv_iff.mpr
        (Iris.BI.BigSepM.bigSepM_singleton
          (Φ := fun k v => points_to_src k v))]) in MAP
      ieval (rewrite [equiv_iff.mpr
        (Iris.BI.BigSepM.bigSepM_singleton
          (Φ := fun k v => points_to_tgt k v))]) in TGT
      iunfold Ist
      ileft
      iframe
  · iintro %STATE
    iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · intro k v Hlookup
        simp [MapM.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          MapM.smod, MapM.fnsems, cStart_lookup_extTreeMap_map] at Hlookup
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
        exact mapM_dom_mapI_dom (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) (sp_s := sp_s) fn Hfn
    · iintro %fn %Hfn
      exact sim_fun_of_mapM_dom (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) (sp_s := sp_s) (sp_mem := sp_mem)
        MapInSp fn Hfn

@[rocq_alias MapIM.ctxr]
theorem ctxr
    (MapInSp : MapM.sp («Σ» := «Σ») ⊆ sp_s) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (TGT (α := α) (β := β) (τ := τ) (sp_mem := sp_mem))
      (SRC (α := α) (β := β) (τ := τ)
        (sp_s := sp_s) (sp_mem := sp_mem)) := by
  iapply (main_adequacy (τ := τ)
    (TGT (Γ := Γ) (α := α) (β := β) (τ := τ) (sp_mem := sp_mem))
    (SRC (Γ := Γ) (α := α) (β := β) (τ := τ)
      (sp_s := sp_s) (sp_mem := sp_mem)))
  iapply (sim (sp_s := sp_s) (sp_mem := sp_mem) MapInSp)

end MapIM

end

end CRIS
