/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.ClightPlusMemN

@[expose] public section

/-! Exact memory specification lookups, transported through explicit table inclusion. -/
open CRIS itreeS Iris BI Iris.Std
namespace ClightPlus
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]
namespace MemA
variable (genv : GEnv.t.{0})
theorem lookup_load : PartialMap.get? (sp («Σ» := «Σ») genv).1
    (fname.funid (fn_name MemName.load)) = fsp_some (load_spec («Σ» := «Σ»)) := by
  simp [fsp_some, sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
    MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load,
    lookup_insert_ne, lookup_insert]
theorem lookup_store : PartialMap.get? (sp («Σ» := «Σ») genv).1
    (fname.funid (fn_name MemName.store)) = fsp_some (store_spec («Σ» := «Σ»)) := by
  simp [fsp_some, sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
    MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, MemName.store,
    lookup_insert_ne, lookup_insert]
end MemA
namespace MemN
variable (genv : GEnv.t.{0}) {sp' : specmap.{0} «Σ»}
theorem lookup_load_of_inclusion (MEMORY : sp genv ⊆ sp') :
    PartialMap.get? sp'.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)) := by
  apply MEMORY.1
  exact MemA.lookup_load genv
theorem lookup_store_of_inclusion (MEMORY : sp genv ⊆ sp') :
    PartialMap.get? sp'.1 (fname.funid (fn_name MemName.store)) =
      fsp_some (MemA.store_spec («Σ» := «Σ»)) := by
  apply MEMORY.1
  exact MemA.lookup_store genv
end MemN
end
end ClightPlus
