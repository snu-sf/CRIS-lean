module
public import ClightPlus.ProgramProof.ClightPlusCertification
public meta import Lean
@[expose] public section
open Lean in
run_meta do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #["ClightPlus.InitTemplate.", "ClightPlus.ExternalTemplate.",
    "ClightPlus.WholeTemplate.", "ClightPlus.Certification."]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if prefixes.any (name.toString.startsWith ·) ||
        #[``ClightPlus.memory_cancellable, ``ClightPlus.cancelled_memory_refinement].contains name then
      let axioms ← collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Unexpected axiom in {name}: {ax}"
      checked := checked + 1
  logInfo m!"Checked assumptions of {checked} certification declarations."
