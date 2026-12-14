module
public import ClightPlus.Assemblies.Argv.Contracts
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Assemblies.Argv
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode ModuleTemplate ModularCertification Ctypes Clightdefs
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option smartUnfolding false
open CRIS itreeS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
omit [clightmemGS «Σ»] in
include τ crisG0 in
theorem target_wf (args : Startup.arguments) : Mod.wf (ArgvWholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog args .U) := by
  change Mod.wf
    (InitI.t_input (Γ := Γ) (β := β) (τ := τ) .U prog (.Argv args) (get_genv prog) ★
      SMod.to_mod (Γ := Γ) (β := β) ∅ (compile prog (get_genv prog) (get_ce prog) (get_public prog)) ★
      MemI.t (Γ := Γ) (β := β) (τ := τ) (get_genv prog) ★
      ExtI.Default (Γ := Γ) (β := β) (τ := τ))
  have DOMAIN (fn : fname) :
      fn ∈ FinMapDom.dom (SMod.to_mod (Γ := Γ) (β := β) (∅ : specmap «Σ»)
        (compile prog (get_genv prog) (get_ce prog) (get_public prog))).fnsems ↔
      fn = fname.funid "main" := by
    rw [cStart_dom_to_mod]
    exact function_domain .U fn
  wf_decompose
  · apply Iris.Std.map_disjoint_dom_2
    intro fn LEFT RIGHT
    set_unfold in LEFT
    set_unfold in RIGHT
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at LEFT RIGHT
    repeat' (rcases LEFT with LEFT | LEFT)
    all_goals try subst fn
    all_goals exact (by decide : ¬ _) RIGHT
  ·
    change List.Nodup _
    dsimp only [Mod.scopes, Mod.add, InitI.t, InitI.t_mode, InitI.t_input, InitI.Mod_input, InitI.entry_module, MemI.t, MemI.t_mode,
      ExtI.Default, ExtI.Default_mode, ExtI.t, ExtI.t_mode, SMod.to_mod,
      SMod.scopes, InitI.Mod, InitI.Mod_mode, MemI.Mod, MemI.Mod_mode,
      ExtI.Mod, ExtI.Mod_mode, compile, compile_mode]
    unfold MemI.scopes
    have SORT (xs : List String) : (merge_sort Iris.Std.String.le xs).Nodup ↔ xs.Nodup :=
      (merge_sort_Permutation Iris.Std.String.le xs).nodup_iff
    simpa only [List.nil_append, List.append_nil, SORT] using
      (by decide : (["Mem"] : List String).Nodup)
  · apply Iris.Std.map_disjoint_dom_2
    intro fn LEFT RIGHT
    have LEFT' := (DOMAIN fn).mp LEFT
    have RIGHT' := (LinkLibE.clight_elem_dom_fnsems_add _ _ fn).mp RIGHT
    set_unfold in RIGHT'
    rcases LEFT' with rfl
    all_goals exact (by decide : ¬ _) RIGHT'
  ·
    change List.Nodup _
    dsimp only [Mod.scopes, Mod.add, InitI.t, InitI.t_mode, InitI.t_input, InitI.Mod_input, InitI.entry_module, MemI.t, MemI.t_mode,
      ExtI.Default, ExtI.Default_mode, ExtI.t, ExtI.t_mode, SMod.to_mod,
      SMod.scopes, InitI.Mod, InitI.Mod_mode, MemI.Mod, MemI.Mod_mode,
      ExtI.Mod, ExtI.Mod_mode, compile, compile_mode]
    unfold MemI.scopes
    have SORT (xs : List String) : (merge_sort Iris.Std.String.le xs).Nodup ↔ xs.Nodup :=
      (merge_sort_Permutation Iris.Std.String.le xs).nodup_iff
    simpa only [List.nil_append, List.append_nil, SORT] using
      (by decide : (["Mem"] : List String).Nodup)
  · apply Iris.Std.map_disjoint_dom_2
    intro fn LEFT RIGHT
    simp only [InitI.t_input, cStart_dom_to_mod, InitI.Mod_input, InitI.entry_module, SMod.fnsems] at LEFT
    have ENTRY : fname.entry = fn := by
      by_contra NE
      change (PartialMap.get? _ fn).isSome = true at LEFT
      rw [lookup_singleton_ne NE] at LEFT
      cases LEFT
    subst fn
    have RIGHT' := (LinkLibE.clight_elem_dom_fnsems_add _ _ fname.entry).mp RIGHT
    rcases RIGHT' with PROG | REST
    · have IMP := (DOMAIN fname.entry).mp PROG
      rcases IMP with H
      all_goals contradiction
    · have REST' := (LinkLibE.clight_elem_dom_fnsems_add _ _ fname.entry).mp REST
      set_unfold in REST'
      exact (by decide : ¬ _) REST'
  ·
    change List.Nodup _
    dsimp only [Mod.scopes, Mod.add, InitI.t, InitI.t_mode, InitI.t_input, InitI.Mod_input, InitI.entry_module, MemI.t, MemI.t_mode,
      ExtI.Default, ExtI.Default_mode, ExtI.t, ExtI.t_mode, SMod.to_mod,
      SMod.scopes, InitI.Mod, InitI.Mod_mode, MemI.Mod, MemI.Mod_mode,
      ExtI.Mod, ExtI.Mod_mode, compile, compile_mode]
    unfold MemI.scopes
    have SORT (xs : List String) : (merge_sort Iris.Std.String.le xs).Nodup ↔ xs.Nodup :=
      (merge_sort_Permutation Iris.Std.String.le xs).nodup_iff
    simpa only [List.nil_append, List.append_nil, SORT] using
      (by decide : (["Mem"] : List String).Nodup)

end
end ClightPlus.Assemblies.Argv
