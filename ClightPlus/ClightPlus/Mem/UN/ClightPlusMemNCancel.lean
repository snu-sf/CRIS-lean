/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.UN.ClightPlusMemUNproof
public import ClightPlus.ProofMode.ClightPlusMaskProof

@[expose] public section

/-! Erase memory ownership contracts while retaining the thirteen concrete N operations. -/
namespace ClightPlus
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
set_option maxHeartbeats 4000000
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

omit [clightmemGS «Σ»] in
private theorem scope_mask_cancellable (scopes : List String) :
    img_msk (msk_scp scopes (msk_true («Σ» := «Σ»))) ∧
      call_msk (msk_scp scopes (msk_true («Σ» := «Σ»))) := by
  constructor
  · simp [img_msk, msk_scp, msk_true,
      subevent_core_cris_eq, subevent_ag_cris_eq]
  · intro fn x y
    constructor <;> rfl

theorem memory_cancellable (genv : GEnv.t.{0}) :
    SMod.cancellable (MemN.Mod («Σ» := «Σ») genv) := by
  change FinMap.map_Forall _ (MemN.fnsems genv)
  unfold MemN.fnsems
  apply fname_ofList_map_Forall
  intro fn entry H
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H
  all_goals cases H; exact scope_mask_cancellable («Σ» := «Σ») _

include τ crisG0 in
theorem cancelled_memory_refinement (genv : GEnv.t.{0}) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (SMod.to_mod (Γ := Γ) (β := β) ∅ (SMod.cancel (MemN.Mod genv)))
      (MemI.t_mode (Γ := Γ) (β := β) (τ := τ) genv .N) := by
  apply mask_refinement (Γ := Γ) (β := β) (τ := τ)
  · rfl
  · rfl
  · intro fn entry H
    simp only [MemI.t_mode, SMod.to_mod, SMod.fnsems, MemI.Mod_mode,
      PartialMap.get?, Std.ExtTreeMap.getElem?_map] at H
    change (PartialMap.get? (MemI.fnsems_mode («Σ» := «Σ») genv .N) fn).map _ = _ at H
    cases E : PartialMap.get? (MemI.fnsems_mode («Σ» := «Σ») genv .N) fn with
    | none => simp [E] at H
    | some rawentry =>
      simp only [E, Option.map, Option.some.injEq] at H
      subst entry
      unfold MemI.fnsems_mode at E
      simp only [LawfulPartialMap.ofList_cons,
        lookup_insert_Some, lookup_empty] at E
      rcases E with ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨_, Hfalse⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals first
      | contradiction
      | refine ⟨MemI.mask, msk_scp MemN.scopes msk_true, _, rfl, ?_, real_scope_sub _⟩
        simp (disch := decide) only [fn_name, SMod.to_mod, SMod.fnsems, SMod.cancel, MemN.Mod,
          PartialMap.get?, Std.ExtTreeMap.getElem?_map, MemN.fnsems,
          LawfulPartialMap.ofList_cons, lookup_insert, lookup_insert_ne, Option.map]
        rfl
end
end ClightPlus
