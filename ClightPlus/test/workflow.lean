module
public import ClightPlus.Assemblies.Pointer.Assembly
public import ClightPlus.Assemblies.Argv.Assembly
public import ClightPlus.Assemblies.Coverage.Assembly
public meta import Lean
@[expose] public section
example : ClightPlus.Certification.claim_all_args ClightPlus.Modules.Pointer.AST.prog :=
  ClightPlus.Assemblies.Pointer.certified
example : ClightPlus.Certification.claim_all_args ClightPlus.Modules.Argv.AST.prog :=
  ClightPlus.Assemblies.Argv.certified
example : ClightPlus.Certification.claim_all_args ClightPlus.Modules.Coverage.AST.prog :=
  ClightPlus.Assemblies.Coverage.certified
open Lean in
run_meta do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #["ClightPlus.Modules.Pointer.", "ClightPlus.Modules.Argv.",
    "ClightPlus.Modules.Coverage.", "ClightPlus.Assemblies.Pointer.",
    "ClightPlus.Assemblies.Argv.", "ClightPlus.Assemblies.Coverage."]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if prefixes.any (name.toString.startsWith ·) then
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom in {name}: {ax}"
      checked := checked + 1
  logInfo m!"Checked assumptions of {checked} workflow example declarations."
