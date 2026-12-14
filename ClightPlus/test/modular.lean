module
public import ClightPlus.ProgramProof.ClightPlusModularCertification
public import ClightPlus.ProgramProof.ClightPlusModuleResources
public import ClightPlus.ProgramProof.ClightPlusModuleBindings
public import ClightPlus.Examples.Modular.All
public import ClightPlus.Examples.Modular.Data
public import ClightPlus.Assemblies.ModularAdapted.Assembly
public meta import Lean
@[expose] public section
open Lean in
run_meta do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #["ClightPlus.ModuleTemplate.", "ClightPlus.ModularCertification.",
    "ClightPlus.ModularExample.", "ClightPlus.Modules.", "ClightPlus.Assemblies."]
  let exports := #[``ClightPlus.compile_link_eq_mode, ``ClightPlus.compile_fnsems_perm_mode,
    ``ClightPlus.get_fnsems_find_mode, ``ClightPlus.get_fnsems_find_inv_mode,
    ``ClightPlus.cancelled_module_refinement,
    ``ClightPlus.WholeTemplate.refinement_of_refinement,
    ``ClightPlus.ArgvWholeTemplate.refinement_of_refinement]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if prefixes.any (name.toString.startsWith ·) || exports.contains name then
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom in {name}: {ax}"
      checked := checked + 1
  logInfo m!"Checked assumptions of {checked} modular declarations."
