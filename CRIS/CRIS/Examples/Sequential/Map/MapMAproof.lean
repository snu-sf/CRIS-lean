/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Map.MapA
public import CRIS.Examples.Sequential.Map.MapM
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Map intermediate-to-abstract proof

Lean port of `sequential/map/MapMAproof.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace MapMA

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [mapMGS «Σ»] [mapGS «Σ»]

variable (sp_s sp_t : specmap.{g+1} «Σ»)

local instance (priority := default + 20) cMaskPass_msk_scp_mapA_v_map_sget :
    CMaskPass (msk_scp MapA.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet MapA.v_map)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, MapA.scopes, MapA.v_map, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 20) cMaskPass_msk_scp_mapA_v_map_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_scp MapA.scopes msk_true)
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut MapA.v_map v)) where
  eq := by
    classical
    simp [msk_scp, SB.msk_default, subevent_pg_cris_eq, MapA.scopes, MapA.v_map, sf]
    exact bool_decide_eq_true_2 True True.intro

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

@[rocq_alias MapMA.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(
    ∃ f : Z.{g+1} → Z.{g+1}, ∃ sz : Z.{g+1},
      (MapA.v_map ↦src (((f↑) : Any.t.{g+1}))) ∗
      (MapM.v_size ↦tgt (((sz↑) : Any.t.{g+1}))) ∗
      (MapM.v_map ↦tgt (((f↑) : Any.t.{g+1}))) ∗
      ((⌜f = (fun _ : Z.{g+1} => zOfInt 0) ∧ sz = zOfInt 0⌝ ∗
          MapM.pending («Σ» := «Σ») ∗ MapA.initial_map («Σ» := «Σ»)) ∨
        MapA.pending («Σ» := «Σ») ∗
          MapA.auth_allocated («Σ» := «Σ») f ∗
          MapA.auth_unallocated («Σ» := «Σ») sz))

@[rocq_alias MapMA.MapA]
abbrev MapA : Mod.t.{g+1} «Σ» :=
  CRIS.MapA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_s

@[rocq_alias MapMA.MapM]
abbrev MapM : Mod.t.{g+1} «Σ» :=
  CRIS.MapM.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp_t

private theorem MapA_sandbox_lookup_init :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MapA (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_s)))
        (fname.funid (fn_name MapHdr.init.{g+1})) =
      some (SB.sandbox_body
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_s
          (msk_scp CRIS.MapA.scopes msk_true,
            (fsp_some (CRIS.MapA.init_spec («Σ» := «Σ»)), fbody_trivial)))) := by
  rw [sandbox_fnsemmap_lookup]
  rfl

private theorem MapM_sandbox_lookup_init :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MapM (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_t)))
        (fname.funid (fn_name MapHdr.init.{g+1})) =
      some (SB.sandbox_body
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_t
          (msk_scp CRIS.MapM.scopes msk_true,
            (fsp_some (CRIS.MapM.init_spec («Σ» := «Σ»)),
              cfunU (E := crisE.{g+1} «Σ») MapHdr.init.{g+1} CRIS.MapM.init)))) := by
  rw [sandbox_fnsemmap_lookup]
  rfl

private theorem MapA_sandbox_lookup_get :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MapA (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_s)))
        (fname.funid (fn_name MapHdr.get.{g+1})) =
      some (SB.sandbox_body
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_s
          (msk_scp CRIS.MapA.scopes msk_true,
            (fsp_some (CRIS.MapA.get_spec («Σ» := «Σ»)),
              cfunN (E := crisE.{g+1} «Σ») MapHdr.get.{g+1} CRIS.MapA.get)))) := by
  rw [sandbox_fnsemmap_lookup]
  rfl

private theorem MapM_sandbox_lookup_get :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MapM (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_t)))
        (fname.funid (fn_name MapHdr.get.{g+1})) =
      some (SB.sandbox_body
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_t
          (msk_scp CRIS.MapM.scopes msk_true,
            (fsp_some (CRIS.MapM.get_spec («Σ» := «Σ»)),
              cfunU (E := crisE.{g+1} «Σ») MapHdr.get.{g+1} CRIS.MapM.get)))) := by
  rw [sandbox_fnsemmap_lookup]
  rfl

private theorem MapA_sandbox_lookup_set :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MapA (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_s)))
        (fname.funid (fn_name MapHdr.set.{g+1})) =
      some (SB.sandbox_body
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_s
          (msk_scp CRIS.MapA.scopes msk_true,
            (fsp_some (CRIS.MapA.set_spec («Σ» := «Σ»)),
              cfunN (E := crisE.{g+1} «Σ») MapHdr.set.{g+1} CRIS.MapA.set)))) := by
  rw [sandbox_fnsemmap_lookup]
  rfl

private theorem MapM_sandbox_lookup_set :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MapM (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_t)))
        (fname.funid (fn_name MapHdr.set.{g+1})) =
      some (SB.sandbox_body
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_t
          (msk_scp CRIS.MapM.scopes msk_true,
            (fsp_some (CRIS.MapM.set_spec («Σ» := «Σ»)),
              cfunU (E := crisE.{g+1} «Σ») MapHdr.set.{g+1} CRIS.MapM.set)))) := by
  rw [sandbox_fnsemmap_lookup]
  rfl

private theorem MapA_sandbox_lookup_set_by_user :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MapA (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_s)))
        (fname.funid (fn_name MapHdr.set_by_user.{g+1})) =
      some (SB.sandbox_body
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_s
          (msk_scp CRIS.MapA.scopes msk_true,
            (fsp_some (CRIS.MapA.set_by_user_spec («Σ» := «Σ»)),
              cfunN (E := crisE.{g+1} «Σ») MapHdr.set_by_user.{g+1}
                CRIS.MapA.set_by_user)))) := by
  rw [sandbox_fnsemmap_lookup]
  rfl

private theorem MapM_sandbox_lookup_set_by_user :
    PartialMap.get?
        (sandbox_fnsemmap (Mod.fnsems (MapM (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) sp_t)))
        (fname.funid (fn_name MapHdr.set_by_user.{g+1})) =
      some (SB.sandbox_body
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_t
          (msk_scp CRIS.MapM.scopes msk_true,
            (fsp_some (CRIS.MapM.set_by_user_spec («Σ» := «Σ»)),
              cfunU (E := crisE.{g+1} «Σ») MapHdr.set_by_user.{g+1}
                CRIS.MapM.set_by_user)))) := by
  rw [sandbox_fnsemmap_lookup]
  rfl

@[rocq_alias MapMA.simF_init]
theorem simF_init [STATE : stateGS «Σ»]
    (MapInSpS : MapA.sp («Σ» := «Σ») ⊆ sp_s)
    (MapInSpT : MapM.sp («Σ» := «Σ») ⊆ sp_t) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open (MapA (τ := τ) sp_s) (MapM (τ := τ) sp_t)
      (Ist STATE) (fname.funid (fn_name MapHdr.init.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_weaken EXTS (MapA_sandbox_lookup_init (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) sp_s)] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_t
      (msk_scp CRIS.MapM.scopes msk_true,
        (fsp_some (CRIS.MapM.init_spec («Σ» := «Σ»)),
          cfunU (E := crisE.{g+1} «Σ») MapHdr.init.{g+1} CRIS.MapM.init))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact MapM_sandbox_lookup_init (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_t
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (Ist STATE) => IST
  unfold MapM.init
  cNormS
  iapply wsim_take_src_fspec
  iintro %szUL
  rcases szUL with ⟨n⟩
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MapA.init_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, PRE⟩
  ipure Hvarg
  icases PRE with ⟨Hpre, P⟩
  ipure Hpre
  rcases Hpre with ⟨Harg, Hrange⟩
  have Harg' : arg = ((([Vint (Int.ofNat n)] : List val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvarg.symm.trans Harg
  rw [Harg']
  iunfold Ist in IST
  icases IST as (f sz0) ⟨MAPS, SIZE, MAPT, Hcases⟩
  icases Hcases with (Hleft | Hright)
  · icases Hleft with ⟨Hinit, PM, INIT⟩
    ipure Hinit
    rcases Hinit with ⟨rfl, rfl⟩
    letI hArg : COptionNorm (pargs [Tint] [Vint (Int.ofNat n)])
        (some (zOfInt (Int.ofNat n) : Z.{g+1})) := ⟨by rfl⟩
    cForceT (ULift.up n)
    cForceT ((([Vint (Int.ofNat n)] : List val.{g+1})↑) : Any.t.{g+1})
    cForceT
    isplitl [PM]
    · iunfold MapM.init_spec, fspec_simple, fspec_mk
      isimpl
      iframe
      ipure_intro
      exact ⟨rfl, ⟨rfl, Hrange⟩⟩
    · cStepsT
      rw [hArg.eq]
      simp only [unwrapU]
      replace_t
      · hnorm_itr
      · cStepsT
        iexists (((zOfInt 0 : Z.{g+1})↑) : Any.t.{g+1})
        isplitl [SIZE]
        · iexact SIZE
        · iintro SIZE
          cStepsT
          iintro %ret
          cStepsT
          iintro TPOST
          iunfold MapM.init_spec, fspec_simple, fspec_mk in TPOST
          icases TPOST with ⟨Hret, TEMP⟩
          ipure Hret
          ihave Hinit := MapA.initialize (sz := n) $$ INIT
          imod Hinit with ⟨B, U, INITPTS⟩
          cForceS (((Vundef : val.{g+1})↑) : Any.t.{g+1})
          cStepsS
          cForceS ret
          cForceS
          isplitl [INITPTS]
          · iunfold MapA.init_spec, fspec_simple, fspec_mk
            isimpl
            iframe
            ipure_intro
            exact ⟨Hret, rfl⟩
          · cStepsT
            cStepsS
            iapply wsim_ret
            iunfold ist_with_eq
            isplitl []
            · ipure_intro
              rfl
            · iunfold Ist
              iexists (fun _ : Z.{g+1} => zOfInt 0)
              iexists (zOfInt (Int.ofNat n) : Z.{g+1})
              iframe
              iright
              iframe
  · icases Hright with ⟨P', B, U⟩
    iexfalso
    ihave BAD := MapA.pending_unique $$ P P'
    iexact BAD

@[rocq_alias MapMA.simF_get]
theorem simF_get [STATE : stateGS «Σ»]
    (MapInSpS : MapA.sp («Σ» := «Σ») ⊆ sp_s)
    (MapInSpT : MapM.sp («Σ» := «Σ») ⊆ sp_t) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open (MapA (τ := τ) sp_s) (MapM (τ := τ) sp_t)
      (Ist STATE) (fname.funid (fn_name MapHdr.get.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_weaken EXTS (MapA_sandbox_lookup_get (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) sp_s)] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_t
      (msk_scp CRIS.MapM.scopes msk_true,
        (fsp_some (CRIS.MapM.get_spec («Σ» := «Σ»)),
          cfunU (E := crisE.{g+1} «Σ») MapHdr.get.{g+1} CRIS.MapM.get))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact MapM_sandbox_lookup_get (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_t
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (Ist STATE) => IST
  unfold MapM.get MapA.get
  cNormS
  iapply wsim_take_src_fspec
  iintro %kv
  rcases kv with ⟨idx, v⟩
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MapA.get_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, MAP⟩
  icases MAP with ⟨Harg, MAP⟩
  ipure Hvarg
  ipure Harg
  have Harg' : arg = ((([Vint idx.down] : List val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvarg.symm.trans Harg
  rw [Harg']
  rw [Harg]
  iunfold Ist in IST
  icases IST as (f sz) ⟨MAPS, SIZE, MAPT, Hcases⟩
  icases Hcases with (Hleft | Hright)
  · icases Hleft with ⟨Hinit, P0, INIT0⟩
    iexfalso
    ihave BAD := MapA.initial_map_points_to (k := idx) (v := v) $$ INIT0
    ihave BAD := BAD $$ MAP
    iexact BAD
  · icases Hright with ⟨P, B, U⟩
    letI hVargDown : COptionNorm (Any.downcast (T := List val.{g+1}) varg)
        (some [Vint idx.down]) := ⟨by rw [Harg]; exact Any.upcast_downcast _⟩
    letI hArg : COptionNorm (pargs [Tint] [Vint idx.down]) (some idx) :=
      ⟨by cases idx; rfl⟩
    cNormS
    rw [hArg.eq]
    cStepsS
    iexists (((f↑) : Any.t.{g+1}))
    iframe
    iintro MAPS
    cStepsS
    ihave %Hrange := MapA.auth_unallocated_points_to (sz := sz) (k := idx) (v := v) $$ U MAP
    cForceT idx
    cForceT
    cForceT
    isplitl []
    · iunfold MapM.get_spec, fspec_simple, fspec_mk
      ipure_intro
      exact ⟨rfl, rfl⟩
    · cStepsT
      rw [hArg.eq]
      cStepsT
      iexists (((sz↑) : Any.t.{g+1}))
      isplitl [SIZE]
      · iexact SIZE
      · iintro SIZE
        cNormT
        cForceT
        isplitl []
        · ipure_intro
          exact Hrange
        · cStepsT
          iexists (((f↑) : Any.t.{g+1}))
          isplitl [MAPT]
          · iexact MAPT
          · iintro MAPT
            cStepsT
            iintro %ret
            cStepsT
            iintro TPOST
            iunfold MapM.get_spec, fspec_simple, fspec_mk in TPOST
            icases TPOST with ⟨Hret, TEMP⟩
            ipure Hret
            ihave %Hget := MapA.auth_allocated_get (f := f) (k := idx) (v := v) $$ B MAP
            rw [Hget] at Hret
            cStepsS
            cForceS ret
            cForceS
            isplitl [MAP]
            · iunfold MapA.get_spec, fspec_simple, fspec_mk
              isimpl
              iframe
              ipure_intro
              rw [Hget]
              exact ⟨Hret, rfl⟩
            · cStepsT
              cStepsS
              iapply wsim_ret
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                rfl
              · iunfold Ist
                iexists f
                iexists sz
                iframe
                iright
                iframe

@[rocq_alias MapMA.simF_set]
theorem simF_set [STATE : stateGS «Σ»]
    (MapInSpS : MapA.sp («Σ» := «Σ») ⊆ sp_s)
    (MapInSpT : MapM.sp («Σ» := «Σ») ⊆ sp_t) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open (MapA (τ := τ) sp_s) (MapM (τ := τ) sp_t)
      (Ist STATE) (fname.funid (fn_name MapHdr.set.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_weaken EXTS (MapA_sandbox_lookup_set (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) sp_s)] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_t
      (msk_scp CRIS.MapM.scopes msk_true,
        (fsp_some (CRIS.MapM.set_spec («Σ» := «Σ»)),
          cfunU (E := crisE.{g+1} «Σ») MapHdr.set.{g+1} CRIS.MapM.set))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact MapM_sandbox_lookup_set (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_t
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (Ist STATE) => IST
  unfold MapM.set MapA.set
  cNormS
  iapply wsim_take_src_fspec
  iintro %x
  rcases x with ⟨k, w, v⟩
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MapA.set_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, ASM⟩
  icases ASM with ⟨Harg, MAP⟩
  ipure Hvarg
  ipure Harg
  have Harg' : arg = ((([Vint k.down, Vint v.down] : List val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvarg.symm.trans Harg
  rw [Harg']
  rw [Harg]
  iunfold Ist in IST
  icases IST as (f sz) ⟨MAPS, SIZE, MAPT, Hcases⟩
  icases Hcases with (Hleft | Hright)
  · icases Hleft with ⟨Hinit, P0, INIT0⟩
    iexfalso
    ihave BAD := MapA.initial_map_points_to (k := k) (v := w) $$ INIT0
    ihave BAD := BAD $$ MAP
    iexact BAD
  · icases Hright with ⟨P, B, U⟩
    letI hVargDown : COptionNorm (Any.downcast (T := List val.{g+1}) varg)
        (some [Vint k.down, Vint v.down]) :=
      ⟨by rw [Harg]; exact Any.upcast_downcast _⟩
    letI hArg : COptionNorm
        (pargs [Tint, Tint] [Vint k.down, Vint v.down]) (some (k, v)) :=
      ⟨by cases k; cases v; rfl⟩
    cNormS
    rw [hArg.eq]
    cStepsS
    iexists (((f↑) : Any.t.{g+1}))
    iframe
    iintro MAPS
    cNormS
    cStepsS
    iexists (((f↑) : Any.t.{g+1}))
    iframe
    iintro MAPS
    cNormS
    ihave %Hrange := MapA.auth_unallocated_points_to (sz := sz) (k := k) (v := w) $$ U MAP
    cForceT (k, v)
    cForceT
    cForceT
    isplitl []
    · iunfold MapM.set_spec, fspec_simple, fspec_mk
      ipure_intro
      exact ⟨rfl, rfl⟩
    · cStepsT
      rw [hArg.eq]
      cStepsT
      iexists (((sz↑) : Any.t.{g+1}))
      isplitl [SIZE]
      · iexact SIZE
      · iintro SIZE
        cNormT
        cForceT
        isplitl []
        · ipure_intro
          exact Hrange
        · cStepsT
          iexists (((f↑) : Any.t.{g+1}))
          isplitl [MAPT]
          · iexact MAPT
          · iintro MAPT
            cNormT
            cStepsT
            iexists (((f↑) : Any.t.{g+1}))
            isplitl [MAPT]
            · iexact MAPT
            · iintro MAPT
              cStepsT
              iintro %ret
              cStepsT
              iintro TPOST
              iunfold MapM.set_spec, fspec_simple, fspec_mk in TPOST
              icases TPOST with ⟨Hret, TEMP⟩
              ipure Hret
              ihave Hupd := MapA.auth_allocated_set
                (f := f) (k := k) (v := v) (w := w) $$ B MAP
              imod Hupd with ⟨B, MAP⟩
              cStepsS
              cForceS ret
              cForceS
              isplitl [MAP]
              · iunfold MapA.set_spec, fspec_simple, fspec_mk
                isimpl
                iframe
                ipure_intro
                exact ⟨Hret, rfl⟩
              · cStepsT
                cStepsS
                iapply wsim_ret
                iunfold ist_with_eq
                isplitl []
                · ipure_intro
                  rfl
                · iunfold Ist
                  iexists (Iris.Std.fn_insert k v f)
                  iexists sz
                  iframe
                  iright
                  iframe

@[rocq_alias MapMA.simF_set_by_user]
theorem simF_set_by_user [STATE : stateGS «Σ»]
    (MapInSpS : MapA.sp («Σ» := «Σ») ⊆ sp_s)
    (MapInSpT : MapM.sp («Σ» := «Σ») ⊆ sp_t) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open (MapA (τ := τ) sp_s) (MapM (τ := τ) sp_t)
      (Ist STATE) (fname.funid (fn_name MapHdr.set_by_user.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_weaken EXTS (MapA_sandbox_lookup_set_by_user (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) sp_s)] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp_t
      (msk_scp CRIS.MapM.scopes msk_true,
        (fsp_some (CRIS.MapM.set_by_user_spec («Σ» := «Σ»)),
          cfunU (E := crisE.{g+1} «Σ») MapHdr.set_by_user.{g+1}
            CRIS.MapM.set_by_user))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact MapM_sandbox_lookup_set_by_user (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) sp_t
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (Ist STATE) => IST
  unfold MapM.set_by_user MapA.set_by_user
  cNormS
  iapply wsim_take_src_fspec
  iintro %x
  rcases x with ⟨k, w⟩
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MapA.set_by_user_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, ASM⟩
  icases ASM with ⟨Harg, MAP⟩
  ipure Hvarg
  ipure Harg
  have Harg' : arg = ((([Vint k.down] : List val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvarg.symm.trans Harg
  rw [Harg']
  rw [Harg]
  letI hVargDown : COptionNorm (Any.downcast (T := List val.{g+1}) varg)
      (some [Vint k.down]) := ⟨by rw [Harg]; exact Any.upcast_downcast _⟩
  letI hArg : COptionNorm (pargs [Tint] [Vint k.down]) (some k) :=
    ⟨by cases k; rfl⟩
  cNormS
  rw [hArg.eq]
  cNormS
  cForceT k
  cForceT
  cForceT
  isplitl []
  · iunfold MapM.set_by_user_spec, fspec_simple, fspec_mk
    ipure_intro
    exact ⟨Harg, Harg⟩
  · cNormT
    rw [hVargDown.eq]
    cNormT
    rw [hArg.eq]
    cNormT
    iapply wsim_io
    iintro %inp
    have HSetSpecT0 : PartialMap.get? (MapM.sp («Σ» := «Σ»)).1
        (fname.funid (fn_name MapHdr.set.{g+1})) =
          some ((MapM.set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»)) := by
      rfl
    have HSetSpecT : PartialMap.get? sp_t.1 (fname.funid (fn_name MapHdr.set.{g+1})) =
        some ((MapM.set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»)) :=
      MapInSpT.1 _ _ HSetSpecT0
    letI : COptionNorm (PartialMap.get? sp_t.1 (fname.funid (fn_name MapHdr.set.{g+1})))
        (some ((MapM.set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»))) := ⟨HSetSpecT⟩
    cStepsT
    cSimpl
    cStepsT
    replace_t
    · rw [HSetSpecT]
    · cNormT
      cStepsT
      iintro %TFS
      rcases TFS with ⟨tk, tv⟩
      cStepsT
      iintro %targ
      cStepsT
      iintro GRT
      iunfold MapM.set_spec, fspec_simple, fspec_mk in GRT
      icases GRT with ⟨HargCall, HpreCall⟩
      ipure HargCall
      ipure HpreCall
      rw [← HargCall]
      have HSetSpecS0 : PartialMap.get? (MapA.sp («Σ» := «Σ»)).1
          (fname.funid (fn_name MapHdr.set.{g+1})) =
            some ((MapA.set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»)) := by
        rfl
      have HSetSpecS : PartialMap.get? sp_s.1 (fname.funid (fn_name MapHdr.set.{g+1})) =
          some ((MapA.set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»)) :=
        MapInSpS.1 _ _ HSetSpecS0
      letI : COptionNorm (PartialMap.get? sp_s.1 (fname.funid (fn_name MapHdr.set.{g+1})))
          (some ((MapA.set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»))) := ⟨HSetSpecS⟩
      cStepsS
      replace_s <;> try rw [HSetSpecS]
      cNormS
      cStepsS
      let vin : Z.{g+1} := zOfInt inp.down
      cForceS (k, w, vin)
      cForceS ((([Vint k.down, Vint inp.down] : List val.{g+1})↑) : Any.t.{g+1})
      iapply wsim_guarantee_src
      isplitl [MAP]
      · iunfold MapA.set_spec, fspec_simple, fspec_mk
        isimpl
        iframe
        ipure_intro
        exact ⟨rfl, rfl⟩
      · cNormS
        cNormT
        cCall [IST] as (ret) IST
        iapply wsim_take_src
        iintro %vret
        iapply wsim_take_tgt
        iexists vret
        cNormS
        iapply wsim_assume_src
        iintro ASM
        iunfold MapA.set_spec, fspec_simple, fspec_mk in ASM
        icases ASM with ⟨Hret, MAP⟩
        ipure Hret
        cNormS
        cNormT
        iapply wsim_assume_tgt
        isplitl []
        · iunfold MapM.set_spec, fspec_simple, fspec_mk
          isplitl []
          · ipure_intro
            exact Hret
          · iemp_intro
        · icases MAP with ⟨Hvundef, MAP⟩
          ipure Hvundef
          rw [Hvundef]
          letI hVundefDown : COptionNorm
              (Any.downcast (T := val.{g+1})
                (((Vundef : val.{g+1})↑) : Any.t.{g+1}))
              (some (Vundef : val.{g+1})) :=
            ⟨Any.upcast_downcast (Vundef : val.{g+1})⟩
          replace_s <;> try rw [hVundefDown.eq]
          cNormS
          cNormT
          cForceS (((Vundef : val.{g+1})↑) : Any.t.{g+1})
          iapply wsim_guarantee_src
          isplitl [MAP]
          · iunfold MapA.set_by_user_spec, fspec_simple, fspec_mk
            isimpl
            iframe
            ipure_intro
            exact ⟨rfl, rfl⟩
          · cNormS
            iapply wsim_choose_tgt
            iintro %tret
            cNormT
            iapply wsim_guarantee_tgt
            iintro TPOST
            iunfold MapM.set_by_user_spec, fspec_simple, fspec_mk in TPOST
            icases TPOST with ⟨Htret, TEMP⟩
            ipure Htret
            rw [← Htret]
            cNormS
            cNormT
            iapply wsim_ret
            iunfold ist_with_eq
            isplitl []
            · ipure_intro
              rfl
            · iframe

private theorem MapA_initial_state_slice :
    state_slice (LawfulSet.ofList CRIS.MapA.scopes : GSet String)
        (CRIS.MapA.initial_st : initMap.{g+1}) =
      (PartialMap.singleton CRIS.MapA.v_map
        (((fun _ : Z.{g+1} => zOfInt 0) : Z.{g+1} → Z.{g+1})↑) :
        GMap key (Any.t.{g+1})) := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  rintro ⟨scope, field⟩
  change PartialMap.get? (state_slice
      (LawfulSet.ofList CRIS.MapA.scopes : GSet String)
      (CRIS.MapA.initial_st : initMap.{g+1})) (sf scope field) =
    PartialMap.get?
      (PartialMap.singleton CRIS.MapA.v_map
        (((fun _ : Z.{g+1} => zOfInt 0) : Z.{g+1} → Z.{g+1})↑) :
        GMap key (Any.t.{g+1})) (sf scope field)
  rw [state_slice_lookup]
  simp only [CRIS.MapA.scopes, CRIS.MapA.initial_st, CRIS.MapA.v_map, sf,
    Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.LawfulPartialMap.get?_insert,
    Iris.Std.LawfulPartialMap.get?_singleton]
  by_cases hs : scope = "Map" <;>
    by_cases hm : field = "map" <;>
    simp [hs, hm, eq_comm, PartialMap.ofList, Iris.Std.get?_empty]

private theorem MapM_initial_state_slice :
    state_slice (LawfulSet.ofList CRIS.MapM.scopes : GSet String)
        (CRIS.MapM.initial_st : initMap.{g+1}) =
      (PartialMap.insert
        (PartialMap.singleton CRIS.MapM.v_map
          (((fun _ : Z.{g+1} => zOfInt 0) : Z.{g+1} → Z.{g+1})↑))
        CRIS.MapM.v_size ((zOfInt 0 : Z.{g+1})↑) :
        GMap key (Any.t.{g+1})) := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  rintro ⟨scope, field⟩
  change PartialMap.get? (state_slice
      (LawfulSet.ofList CRIS.MapM.scopes : GSet String)
      (CRIS.MapM.initial_st : initMap.{g+1})) (sf scope field) =
    PartialMap.get?
      (PartialMap.insert
        (PartialMap.singleton CRIS.MapM.v_map
          (((fun _ : Z.{g+1} => zOfInt 0) : Z.{g+1} → Z.{g+1})↑))
        CRIS.MapM.v_size ((zOfInt 0 : Z.{g+1})↑) :
        GMap key (Any.t.{g+1})) (sf scope field)
  rw [state_slice_lookup]
  simp only [CRIS.MapM.scopes, CRIS.MapM.initial_st, CRIS.MapM.v_map,
    CRIS.MapM.v_size, sf, Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.LawfulPartialMap.get?_insert,
    Iris.Std.LawfulPartialMap.get?_singleton]
  by_cases hs : scope = "Map" <;>
    by_cases hm : field = "map" <;>
    by_cases hz : field = "size" <;>
    simp [hs, hm, hz, eq_comm, PartialMap.ofList, Iris.Std.get?_empty]

private theorem sim_body
    (MapInSpS : MapA.sp («Σ» := «Σ») ⊆ sp_s)
    (MapInSpT : MapM.sp («Σ» := «Σ») ⊆ sp_t) :
    MapA.init_cond («Σ» := «Σ») ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (α := α) (β := β) contextuality.open
        (MapA (τ := τ) sp_s) (MapM (τ := τ) sp_t) := by
  iintro INIT
  iunfold ISim.t
  iintro %STATE
  iexists (Ist STATE)
  isplitl [INIT]
  · iunfold ISim.init_ist
    iintro %Hwf
    isplitl []
    · ipure_intro
      simp [MapA, MapM, CRIS.MapA.t, CRIS.MapM.t, SMod.to_mod,
        Mod.scopes, SMod.scopes, CRIS.MapA.smod, CRIS.MapM.smod,
        CRIS.MapA.scopes, CRIS.MapM.scopes]
    · iintro SRC TGT
      iunfold state_init_src in SRC
      iunfold state_init_tgt in TGT
      ieval (simp only [MapA, MapM, CRIS.MapA.t, CRIS.MapM.t, SMod.to_mod,
        Mod.scopes, Mod.initial_st, SMod.scopes, SMod.initial_st,
        CRIS.MapA.smod, CRIS.MapM.smod]; rewrite [MapA_initial_state_slice]) in SRC
      ieval (simp only [MapA, MapM, CRIS.MapA.t, CRIS.MapM.t, SMod.to_mod,
        Mod.scopes, Mod.initial_st, SMod.scopes, SMod.initial_st,
        CRIS.MapA.smod, CRIS.MapM.smod]; rewrite [MapM_initial_state_slice]) in TGT
      icases SRC with ⟨MAPS, _SRC⟩
      icases TGT with ⟨TGT, _TGT⟩
      ieval (rewrite [equiv_iff.mpr
        (Iris.BI.BigSepM.bigSepM_singleton
          (Φ := fun k v => points_to_src k v))]) in MAPS
      have Hnone :
          PartialMap.get?
            (PartialMap.singleton CRIS.MapM.v_map
              (((fun _ : Z.{g+1} => zOfInt 0) : Z.{g+1} → Z.{g+1})↑) :
              GMap key (Any.t.{g+1})) CRIS.MapM.v_size = none := by
        apply Iris.Std.LawfulPartialMap.get?_singleton_ne
        simp [CRIS.MapM.v_map, CRIS.MapM.v_size, sf]
      ieval (rewrite [equiv_iff.mpr
        (Iris.BI.BigSepM.bigSepM_insert
          (Φ := fun k v => points_to_tgt k v) Hnone)]) in TGT
      icases TGT with ⟨SIZE, MAPT⟩
      ieval (rewrite [equiv_iff.mpr
        (Iris.BI.BigSepM.bigSepM_singleton
          (Φ := fun k v => points_to_tgt k v))]) in MAPT
      iunfold CRIS.MapA.init_cond in INIT
      icases INIT with ⟨INIT, PM⟩
      iunfold Ist
      iexists (fun _ : Z.{g+1} => zOfInt 0)
      iexists (zOfInt 0 : Z.{g+1})
      isplitl [MAPS]
      · iexact MAPS
      isplitl [SIZE]
      · iexact SIZE
      isplitl [MAPT]
      · iexact MAPT
      · ileft
        isplitl []
        · ipure_intro
          exact ⟨rfl, rfl⟩
        · iframe
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · intro k v Hlookup
        simp [CRIS.MapA.t, SMod.to_mod, Mod.fnsems,
          SMod.fnsems, CRIS.MapA.smod, CRIS.MapA.fnsems,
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
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») k = some none at hget
            rw [Iris.Std.lookup_empty] at hget
            cases hget
        | some _ =>
            simp
      · intro fn Hfn
        rw [Iris.Std.elem_of_dom] at Hfn ⊢
        simp [CRIS.MapA.t, CRIS.MapM.t, SMod.to_mod, Mod.fnsems,
          SMod.fnsems, CRIS.MapA.smod, CRIS.MapM.smod,
          CRIS.MapA.fnsems, CRIS.MapM.fnsems,
          cStart_lookup_extTreeMap_map] at Hfn ⊢
        by_cases hinit : fname.funid (fn_name MapHdr.init.{g+1}) = fn
        · rw [← hinit]
          rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
          simp
        · rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert_ne hinit] at Hfn ⊢
          by_cases hget : fname.funid (fn_name MapHdr.get.{g+1}) = fn
          · rw [← hget]
            rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
            simp
          · rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_ne hget] at Hfn ⊢
            by_cases hset : fname.funid (fn_name MapHdr.set.{g+1}) = fn
            · rw [← hset]
              rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]
              simp
            · rw [Iris.Std.LawfulPartialMap.ofList_cons,
                Iris.Std.lookup_insert_ne hset] at Hfn ⊢
              by_cases hsetuser :
                  fname.funid (fn_name MapHdr.set_by_user.{g+1}) = fn
              · rw [← hsetuser]
                rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert]
                simp
              · rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert_ne hsetuser] at Hfn
                change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn).isSome =
                  true at Hfn
                rw [Iris.Std.lookup_empty] at Hfn
                cases Hfn
    · iintro %fn %Hfn
      rw [Iris.Std.elem_of_dom] at Hfn
      simp [MapA, CRIS.MapA.t, SMod.to_mod, Mod.fnsems,
        SMod.fnsems, CRIS.MapA.smod, CRIS.MapA.fnsems,
        cStart_lookup_extTreeMap_map] at Hfn
      by_cases hinit : fname.funid (fn_name MapHdr.init.{g+1}) = fn
      · rw [← hinit]
        exact simF_init (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (sp_s := sp_s) (sp_t := sp_t) MapInSpS MapInSpT
      · rw [Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert_ne hinit] at Hfn
        by_cases hget : fname.funid (fn_name MapHdr.get.{g+1}) = fn
        · rw [← hget]
          exact simF_get (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (sp_s := sp_s) (sp_t := sp_t) MapInSpS MapInSpT
        · rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert_ne hget] at Hfn
          by_cases hset : fname.funid (fn_name MapHdr.set.{g+1}) = fn
          · rw [← hset]
            exact simF_set (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              (sp_s := sp_s) (sp_t := sp_t) MapInSpS MapInSpT
          · rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_ne hset] at Hfn
            by_cases hsetuser :
                fname.funid (fn_name MapHdr.set_by_user.{g+1}) = fn
            · rw [← hsetuser]
              exact simF_set_by_user (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) (sp_s := sp_s) (sp_t := sp_t) MapInSpS MapInSpT
            · rw [Iris.Std.LawfulPartialMap.ofList_cons,
                Iris.Std.lookup_insert_ne hsetuser] at Hfn
              change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn).isSome =
                true at Hfn
              rw [Iris.Std.lookup_empty] at Hfn
              cases Hfn

@[rocq_alias MapMA.sim]
theorem sim
    (MapInSpS : MapA.sp («Σ» := «Σ») ⊆ sp_s)
    (MapInSpT : MapM.sp («Σ» := «Σ») ⊆ sp_t) :
    MapA.init_cond («Σ» := «Σ») ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (α := α) (β := β) contextuality.open
        (MapA (τ := τ) sp_s) (MapM (τ := τ) sp_t) := by
  exact sim_body (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (sp_s := sp_s) (sp_t := sp_t) MapInSpS MapInSpT

@[rocq_alias MapMA.ctxr]
theorem ctxr
    (MapInSpS : MapA.sp («Σ» := «Σ») ⊆ sp_s)
    (MapInSpT : MapM.sp («Σ» := «Σ») ⊆ sp_t) :
    MapA.init_cond («Σ» := «Σ») ⊢@{iProp «Σ»}
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (MapM (τ := τ) sp_t) (MapA (τ := τ) sp_s) := by
  iintro INIT
  iapply (main_adequacy (τ := τ) (MapM (τ := τ) sp_t)
    (MapA (τ := τ) sp_s))
  iapply (sim (sp_s := sp_s) (sp_t := sp_t) MapInSpS MapInSpT)
  iexact INIT

end MapMA

end

end CRIS
