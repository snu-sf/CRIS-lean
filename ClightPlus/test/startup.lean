module
public import ClightPlus.Examples.Pointer.PointerArgsAll
public import ClightPlus.ProgramProof.ClightPlusStartupFacts
public meta import Lean
@[expose] public section
example : ClightPlus.Certification.claim_all_args ClightPlus.Pointer.AST.prog :=
  ClightPlus.Pointer.lmod_refinement_all_args
example : ClightPlus.Startup.valid_input [] := ClightPlus.StartupProof.empty_valid_input
example (b : ClightPlus.Byte.int) :
    ClightPlus.decode_val ClightPlus.Mint8unsigned
      (ClightPlus.encode_val ClightPlus.Mint8unsigned (ClightPlus.Startup.byte_value b)) =
      ClightPlus.Startup.byte_value b := ClightPlus.StartupProof.byte_roundtrip b
open Lean in
run_meta do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #["ClightPlus.Startup.", "ClightPlus.StartupSpec.", "ClightPlus.StartupProof.",
    "ClightPlus.ArgvInitTemplate.", "ClightPlus.ArgvWholeTemplate.", "ClightPlus.ArgsTemplate.",
    "ClightPlus.Certification.", "ClightPlus.InitI."]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if prefixes.any (name.toString.startsWith ·) ||
        name == ``ClightPlus.Pointer.lmod_refinement_all_args then
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom in {name}: {ax}"
      checked := checked + 1
  logInfo m!"Checked assumptions of {checked} startup declarations."
