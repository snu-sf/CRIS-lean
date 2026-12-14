module
public import ClightPlus.Examples.Pointer.PointerAll
public meta import Lean
@[expose] public section
example : ClightPlus.Certification.claim ClightPlus.Pointer.AST.prog :=
  ClightPlus.Pointer.lmod_refinement
open Lean in
run_meta do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "ClightPlus.Pointer." then
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom in {name}: {ax}"
      checked := checked + 1
  logInfo m!"Checked assumptions of {checked} pointer declarations."
#print axioms ClightPlus.Pointer.lmod_refinement
