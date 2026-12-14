/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ClightPlus.Mem.ClightPlusMemA
public import ClightPlus.Mem.ClightPlusMemI
public import CRIS.Simulations.MSim.TacticsInit

@[expose] public section
namespace ClightPlus
open CRIS itreeS

/-- Start an abstract-to-concrete memory simulation by rewriting both finite
function-map lookups before reducing the selected entries. -/
macro "cStartMemIA" : tactic =>
  `(tactic| (
     run_tac do
       let applied ← CRIS.cStartApplyFunExplicit
       Lean.Elab.Tactic.setGoals (applied.premises ++ applied.rest)
     case Hsrc =>
       intro WFS WFT
       unfold MemA.t SMod.to_mod Mod.fnsems SMod.fnsems MemA.Mod
       simp only [sandbox_fnsemmap_lookup, CRIS.cStart_lookup_extTreeMap_map]
       unfold MemA.fnsems_mema
       simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
         Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
       rfl
     case Htgt =>
       intro WFS WFT
       unfold MemI.t SMod.to_mod Mod.fnsems SMod.fnsems MemI.Mod
       simp only [sandbox_fnsemmap_lookup, CRIS.cStart_lookup_extTreeMap_map]
       unfold MemI.fnsems
       simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
         Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
       rfl
     intro STATE WFS WFT
     _cStart_fun_body))

end ClightPlus
