/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.Cancel
public import CRIS.Examples.Sequential.Cannon.CannonMainIAproof
public import CRIS.Simulations.CtxRefine.CtxRefineFacts
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Linked sequential cannon example

Partial Lean port of `sequential/cannon/CannonAll.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

noncomputable section

namespace CannonAll

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [cannonGS «Σ»]

@[rocq_alias smod_src]
def smod_src : SMod.t.{g+1} «Σ» :=
  CannonA.smod.{g} («Σ» := «Σ») ☆ MainA.smod.{g} («Σ» := «Σ») 1

@[rocq_alias mod_top]
def mod_top : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅
    (SMod.cancel (smod_src.{g} («Σ» := «Σ»)))

@[rocq_alias mod_tgt]
def mod_tgt : Mod.t.{g+1} «Σ» :=
  CannonI.t.{g} (Γ := Γ) (α := α) (β := β) (τ := τ) ★
    MainI.t.{g} (Γ := Γ) (α := α) (β := β) (τ := τ) 1

@[rocq_alias sp]
def sp : specmap.{g+1} «Σ» :=
  SMod.sp_from (smod_src.{g} («Σ» := «Σ»))

@[rocq_alias mod_src]
def mod_src : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β)
    (sp.{g} («Σ» := «Σ»)) (smod_src.{g} («Σ» := «Σ»))

omit α β in
private theorem CannonA_sp_subset_sp :
    CannonA.sp («Σ» := «Σ») ⊆ sp.{g} («Σ» := «Σ») := by
  constructor
  · intro k v hk
    unfold CannonA.sp at hk
    rw [Iris.Std.lookup_singleton_Some] at hk
    rcases hk with ⟨hk, hv⟩
    subst k
    subst v
    change PartialMap.get? (SMod.sp_core_from
      (smod_src.{g} («Σ» := «Σ»))) (fname.funid (fn_name CannonHdr.fire.{g})) =
        some (fspec_to_rel (CannonA.fire_spec.{g} («Σ» := «Σ»)))
    rw [lookup_sp_from (smod_src.{g} («Σ» := «Σ»))
      (fn_name CannonHdr.fire.{g})
      (some (some (msk_scp CannonA.scopes msk_true,
        fsp_some (fspec_to_rel (CannonA.fire_spec.{g} («Σ» := «Σ»))),
        cfunU (fn_type CannonHdr.fire.{g}) (CannonA.fire.{g} («Σ» := «Σ»)))))]
    · rfl
    · unfold smod_src SMod.add SMod.fnsems CannonA.smod CannonA.fnsems MainA.smod MainA.fnsems
      rw [lookup_union_with_uwnd]
      dsimp only [SMod.fnsems]
      let fireKey : fname := fname.funid (fn_name CannonHdr.fire.{g})
      let fireSem : Option (fnsem_type.{g+1} «Σ») :=
        some (msk_scp CannonA.scopes msk_true,
          fsp_some (fspec_to_rel (CannonA.fire_spec.{g} («Σ» := «Σ»))),
          cfunU (fn_type CannonHdr.fire.{g}) (CannonA.fire.{g} («Σ» := «Σ»)))
      let mainSem : Option (fnsem_type.{g+1} «Σ») :=
        some (msk_scp MainA.scopes msk_true,
          fsp_some (fspec_to_rel (MainA.main_spec.{g} («Σ» := «Σ»))),
          MainA.main.{g} 1)
      let fireMap : GMap fname (Option (fnsem_type.{g+1} «Σ»)) :=
        PartialMap.singleton fireKey fireSem
      let mainMap : GMap fname (Option (fnsem_type.{g+1} «Σ»)) :=
        PartialMap.singleton fname.entry mainSem
      change
        (match PartialMap.get? fireMap fireKey,
            PartialMap.get? mainMap fireKey with
          | some x, some y => uwnd x y
          | some x, none => some x
          | none, some x => some x
          | none, none => none) = some fireSem
      have hfire :
          PartialMap.get? fireMap fireKey = some fireSem := by
        dsimp [fireMap]
        rw [Iris.Std.lookup_singleton_Some]
        exact ⟨rfl, rfl⟩
      have hmain :
          PartialMap.get? mainMap fireKey = none := by
        dsimp [mainMap]
        exact Iris.Std.lookup_singleton_ne (by
          intro h
          dsimp [fireKey] at h
          cases h)
      rw [hfire, hmain]
  · intro h
    cases h

omit α β τ [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
  [cannonGS «Σ»] in
private theorem msk_scp_true_img_call (scopes : List String) :
    img_msk (msk_scp scopes (msk_true («Σ» := «Σ»))) ∧
      call_msk (msk_scp scopes (msk_true («Σ» := «Σ»))) := by
  constructor
  · unfold img_msk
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
  · unfold call_msk
    intro fn x y
    constructor <;> simp [msk_scp, msk_true, subevent_call_cris_eq]

omit α β τ [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] in
private theorem CannonA_smod_cancellable :
    SMod.cancellable (CannonA.smod.{g} («Σ» := «Σ»)) := by
  intro fn v hv
  unfold CannonA.smod CannonA.fnsems at hv
  rw [Iris.Std.lookup_singleton_Some] at hv
  rcases hv with ⟨_, hv⟩
  subst v
  exact msk_scp_true_img_call (scopes := CannonA.scopes)

omit α β τ [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] in
private theorem MainA_smod_cancellable :
    SMod.cancellable (MainA.smod.{g} («Σ» := «Σ») 1) := by
  intro fn v hv
  unfold MainA.smod MainA.fnsems at hv
  rw [Iris.Std.lookup_singleton_Some] at hv
  rcases hv with ⟨_, hv⟩
  subst v
  exact msk_scp_true_img_call (scopes := MainA.scopes)

omit α β τ [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] in
private theorem smod_src_cancellable :
    SMod.cancellable (smod_src.{g} («Σ» := «Σ»)) := by
  unfold smod_src
  apply SMod.cancellable_add
  · exact CannonA_smod_cancellable
  · exact MainA_smod_cancellable

omit α β τ [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] in
private theorem smod_src_entry_sp :
    PartialMap.get? (SMod.sp_from (smod_src.{g} («Σ» := «Σ»))).1 fname.entry =
      fsp_some (fspec_to_rel (MainA.main_spec.{g} («Σ» := «Σ»))) := by
  change PartialMap.get? (SMod.sp_core_from (smod_src.{g} («Σ» := «Σ»)))
      fname.entry = some (fspec_to_rel (MainA.main_spec.{g} («Σ» := «Σ»)))
  unfold SMod.sp_core_from
  rw [lookup_omap_id]
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change (Option.map (fun x : fnsem_type.{g+1} «Σ» => x.2.1)
      (PartialMap.get? (omap_id (SMod.fnsems (smod_src.{g} («Σ» := «Σ»))))
        fname.entry)).bind id =
    some (fspec_to_rel (MainA.main_spec.{g} («Σ» := «Σ»)))
  rw [lookup_omap_id]
  unfold smod_src SMod.add SMod.fnsems CannonA.smod CannonA.fnsems MainA.smod MainA.fnsems
  rw [lookup_union_with_uwnd]
  rw [Iris.Std.lookup_singleton_ne (by intro h; cases h)]
  rw [Iris.Std.lookup_singleton]
  rfl

@[rocq_alias cancel_src]
theorem cancel_src :
    iprop(CannonA.Ball («Σ» := «Σ») ∗
      Cancel.init_res (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (mod_src.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        (mod_top.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) := by
  iintro ⟨Hball, Hinit⟩
  iapply (refines_trans
    (mod_src.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
      (SMod.sp_from (smod_src.{g} («Σ» := «Σ»)))
      (smod_src.{g} («Σ» := «Σ»)))
    (mod_top.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
  isplitl []
  · iapply ctxr_refines
    unfold mod_src sp
    iapply Cancel.prepare
    · intro _fn _arg _msk _p _hlookup _fc hdiff
      exact False.elim (hdiff rfl)
    · rfl
    · intro hsp
      cases hsp
  · let P := (MainA.main_spec.{g} («Σ» := «Σ»)).precond (ULift.up ())
    let Q := (MainA.main_spec.{g} («Σ» := «Σ»)).postcond (ULift.up ())
    have Hentry :
        fspec_flat
          (PartialMap.get? (SMod.sp_from (smod_src.{g} («Σ» := «Σ»))).1
            fname.entry) P Q := by
      rw [smod_src_entry_sp]
      simpa [P, Q, fspec_flat, fsp_some, or_else] using
        (fspec_to_rel_satisfy (MainA.main_spec.{g} («Σ» := «Σ»))
          (ULift.up ()))
    have Hpost : ∀ varg arg, Q varg arg ⊢ iprop(⌜varg = arg⌝) := by
      intro varg arg
      change (iprop(⌜varg = arg⌝ ∗ True) : iProp «Σ») ⊢ iprop(⌜varg = arg⌝)
      iintro ⟨%Heq, _Htrue⟩
      ipure_intro
      exact Heq
    have Hpre : CannonA.Ball («Σ» := «Σ») ⊢
        P
          (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ()))
          (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())) := by
      change CannonA.Ball («Σ» := «Σ») ⊢
        iprop(⌜
          (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())) =
            (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ()))⌝ ∗
          CannonA.Ball («Σ» := «Σ»))
      iintro Hball'
      isplitl []
      · ipure_intro
        rfl
      · iexact Hball'
    unfold mod_top
    iapply (Cancel.cancel (τ := τ)
      (M := smod_src.{g} («Σ» := «Σ»)) (P := P) (Q := Q)
      (CANCELLABLE := smod_src_cancellable)
      (ENTRY := Hentry) (POST := Hpost))
    iunfold Cancel.init_res in Hinit
    icases Hinit with ⟨_Htid, _Hyield, _HwinvTop, Htidauth, Hyieldauth⟩
    isplitl [Hball]
    · iapply Hpre
      iexact Hball
    · isplitl [Htidauth]
      · iexact Htidauth
      · iexact Hyieldauth

@[rocq_alias src_tgt]
theorem src_tgt :
    CannonA.Ready («Σ» := «Σ») ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (mod_tgt.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        (mod_src.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) := by
  iintro READY
  iapply ctxr_refines
  unfold mod_src mod_tgt smod_src
  rw [SMod.to_mod_add]
  jIntros (ctx_refines_BiProset (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))
    ⟨CANNON, MAIN⟩
  jPoseProof (CannonIA.ctxr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) (sp := sp.{g} («Σ» := «Σ»))) $$ READY with CANNON as CANNON
  jPoseProof (CannonMainIA.ctxr (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) (sp := sp.{g} («Σ» := «Σ»))
    (CannonA_sp_subset_sp.{g} («Σ» := «Σ»))) with MAIN as MAIN
  jFrame

@[rocq_alias top_tgt]
theorem top_tgt :
    iprop(CannonA.Ready («Σ» := «Σ») ∗ CannonA.Ball («Σ» := «Σ») ∗
      Cancel.init_res (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (mod_tgt.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
        (mod_top.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)) := by
  iintro ⟨Hready, Hball, Hinit⟩
  iapply (refines_trans
    (mod_tgt.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (mod_src.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (mod_top.{g} (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)))
  isplitl [Hready]
  · iapply src_tgt
    iexact Hready
  · iapply cancel_src
    iframe

omit [cannonGS «Σ»] in
private theorem cannonI_t_wf :
    Mod.wf (CannonI.t.{g} (Γ := Γ) (α := α) (β := β) (τ := τ) :
      Mod.t.{g+1} «Σ») := by
  constructor
  · intro k v hv
    simp [CannonI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, CannonI.smod,
      CannonI.fnsems, cStart_lookup_extTreeMap_map] at hv
    rcases hv with ⟨a, hget, hv⟩
    subst v
    rw [Iris.Std.lookup_singleton_Some] at hget
    rcases hget with ⟨_, ha⟩
    subst a
    rfl
  · simp [CannonI.t, SMod.to_mod, Mod.scopes, SMod.scopes, CannonI.smod,
      CannonI.scopes]

omit [cannonGS «Σ»] in
private theorem mainI_t_wf :
    Mod.wf (MainI.t.{g} (Γ := Γ) (α := α) (β := β) (τ := τ) 1 :
      Mod.t.{g+1} «Σ») := by
  constructor
  · intro k v hv
    simp [MainI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems, MainI.smod,
      MainI.fnsems, cStart_lookup_extTreeMap_map] at hv
    rcases hv with ⟨a, hget, hv⟩
    subst v
    rw [Iris.Std.lookup_singleton_Some] at hget
    rcases hget with ⟨_, ha⟩
    subst a
    rfl
  · simp [MainI.t, SMod.to_mod, Mod.scopes, SMod.scopes, MainI.smod,
      MainI.scopes]

omit [cannonGS «Σ»] in
@[rocq_alias tgt_wf]
theorem tgt_wf :
    Mod.wf (mod_tgt.{g} (Γ := Γ) (α := α) (β := β) (τ := τ) :
      Mod.t.{g+1} «Σ») := by
  unfold mod_tgt
  apply Mod.add_wf
  · exact cannonI_t_wf (Γ := Γ) (α := α) (β := β) (τ := τ)
  · exact mainI_t_wf (Γ := Γ) (α := α) (β := β) (τ := τ)
  · simp [Mod.fnsems, CannonI.t, CannonI.smod, CannonI.fnsems,
      MainI.t, MainI.smod, MainI.fnsems, SMod.to_mod]
    apply Iris.Std.map_disjoint_singleton_l
    exact Iris.Std.lookup_singleton_ne (by intro h; cases h)
  · simp [Mod.scopes, CannonI.t, CannonI.smod, CannonI.scopes,
      MainI.t, MainI.smod, MainI.scopes, SMod.to_mod, SMod.scopes]

@[reducible, rocq_alias «CannonAll.Γ»]
noncomputable def behavioralΓ : HRA.{g+2} where
  len := (GRAs.app (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
    (cannonΓ.{g+2}).toGRA).len
  lookup := (GRAs.app (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
    (cannonΓ.{g+2}).toGRA).lookup

@[reducible, rocq_alias «CannonAll.Σ»]
noncomputable def behavioralSigma : GRA.{g+2} :=
  GRAs.app
    (GRAs.app (behavioralΓ.{g}).toGRA
      («invΣ».{g+2} (inv_instances.α (Γ := behavioralΓ.{g}))))
    («stateΣ».{g+1})

omit α in
@[rocq_alias CannonAll.behavioral_refinement]
theorem behavioral_refinement :
    ∃ (β : GATIntp.t (iProp behavioralSigma.{g})
          (inv_instances.α (Γ := behavioralΓ.{g})))
      (τ : TypG.t.{g+2})
      (Hinv : invGS behavioralΓ.{g} behavioralSigma.{g}
        (inv_instances.α (Γ := behavioralΓ.{g})))
      (_ : @crisG behavioralΓ.{g} behavioralSigma.{g}
        (inv_instances.α (Γ := behavioralΓ.{g})) β τ inferInstance Hinv)
      (_ : cannonGS behavioralSigma.{g})
      (src_res : GRAUR behavioralSigma.{g}),
      ✓ src_res ∧ refines_lmod
        (Mod.to_lmod
          (mod_tgt.{g} (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
            (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ))
          (Discrete.CMRA.unit : GRAUR behavioralSigma.{g}))
        (Mod.to_lmod
          (mod_top.{g} (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
            (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ))
          src_res) := by
  apply (own_admin_soundness («Σ» := behavioralSigma.{g}))
  letI : subHG behavioralΓ.{g} behavioralSigma.{g} := inferInstance
  letI : subG (invΓ.{g+2}).toGRA (behavioralΓ.{g}).toGRA := by
    change subG (invΓ.{g+2}).toGRA
      (GRAs.app (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
        (cannonΓ.{g+2}).toGRA)
    apply subG.subG_app_l
  letI : subG
      («invΣ».{g+2} (inv_instances.α (Γ := behavioralΓ.{g})))
      behavioralSigma.{g} := by
    unfold behavioralSigma
    apply subG.subG_app_l
  letI : invGpreS behavioralΓ.{g} behavioralSigma.{g}
      (inv_instances.α (Γ := behavioralΓ.{g})) := inferInstance
  letI : subG (concΓ.{g+2}).toGRA (behavioralΓ.{g}).toGRA := by
    change subG (concΓ.{g+2}).toGRA
      (GRAs.app (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
        (cannonΓ.{g+2}).toGRA)
    apply subG.subG_app_l
  letI : concGpreS behavioralSigma.{g} := subG_concGH behavioralΓ.{g} behavioralSigma.{g}
  letI : cannonGpreS behavioralSigma.{g} :=
    letI : subG (cannonΓ.{g+2}).toGRA (behavioralΓ.{g}).toGRA := by
      change subG (cannonΓ.{g+2}).toGRA
        (GRAs.app (GRAs.app (invΓ.{g+2}).toGRA (concΓ.{g+2}).toGRA)
          (cannonΓ.{g+2}).toGRA)
      apply subG.subG_app_r
    subG_cannonGpreSH behavioralΓ.{g} behavioralSigma.{g}
  imod (cris_alloc (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g}))
    as (Hinv β τ Hcris) HcrisRes
  letI : invGS behavioralΓ.{g} behavioralSigma.{g}
      (inv_instances.α (Γ := behavioralΓ.{g})) := Hinv
  letI : GATIntp.t (iProp behavioralSigma.{g})
      (inv_instances.α (Γ := behavioralΓ.{g})) := β
  letI : crisG behavioralΓ.{g} behavioralSigma.{g}
      (inv_instances.α (Γ := behavioralΓ.{g})) β τ := Hcris
  imod (cannon_alloc (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ))
    as (Hcannon) HcannonRes
  letI : cannonGS behavioralSigma.{g} := Hcannon
  icases HcrisRes with ⟨HwinvTop, Htid, Hyield, Htidauth, Hyieldauth⟩
  ihave ⟨HwinvTop, HwinvEmpty⟩ :=
    winv_split_empty (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β)
      ((⊤ : CoPset), (⊤ : CoPset)) $$ HwinvTop
  icases HcannonRes with ⟨Hready, Hball⟩
  iapply own_bupd_intro
  iexists β, τ, Hinv, Hcris, Hcannon
  iapply (refines_adequacy
    (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
    (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ)
    (mod_tgt.{g} (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ))
    (mod_top.{g} (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ))
    (tgt_wf (Γ := behavioralΓ.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ)))
  isplitl [HwinvEmpty]
  · iexact HwinvEmpty
  · iapply (top_tgt (Γ := behavioralΓ.{g}) («Σ» := behavioralSigma.{g})
      (α := inv_instances.α (Γ := behavioralΓ.{g})) (β := β) (τ := τ))
    isplitl [Hready]
    · iexact Hready
    · isplitl [Hball]
      · iexact Hball
      · unfold Cancel.init_res
        isplitl [Htid]
        · iexact Htid
        · isplitl [Hyield]
          · iexact Hyield
          · isplitl [HwinvTop]
            · iexact HwinvTop
            · isplitl [Htidauth]
              · iexact Htidauth
              · iexact Hyieldauth

end CannonAll

end
end CRIS
