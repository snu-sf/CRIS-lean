# CRIS for Lean

CRIS (Contextual Refinement with Imaginary Specifications) is a Lean port of the Rocq framework. It includes interaction trees, simulation and cancellation proofs, and sequential and concurrent examples.

## Build

Install Lean via elan and initialize the pinned submodules from the repository root.

```sh
git submodule update --init --recursive
cd CRIS
lake build
```

The toolchain is Lean 4.36.0. The submodules pin the official Iris release `v4.36.0` and Paco's `master` at `58db4526`. Lake loads Iris from `Iris/Iris` and the interaction-tree library from `itreeS`, which depends on Paco and mathlib.

The default build checks every CRIS module, including the examples and proof-mode tests. Import `CRIS` to use the framework and its refinement results.

CRIS uses the upstream Iris resource-algebra interfaces, BI, and proof mode. As in the Rocq development, CRIS defines its unindexed resource predicates in `CRIS/CRIS/IrisSystem`. Their later modality is the identity, and their strong update supports the ownership and invariant proofs. The algebra and standard-library extensions used by CRIS live in `CRIS/CRIS/IrisCompat`.

## ClightPlus

ClightPlus is a separate Lake package. It uses the same toolchain and
dependencies as CRIS. After building CRIS, run the following commands
from the repository root.

```sh
cd ClightPlus
lake build
lake build ClightPlusTacticTests ClightPlusFailureModeTests \
  ClightPlusInterpreterModeTests ClightPlusMemoryUNTests \
  ClightPlusContractTests ClightPlusCertificationTests \
  ClightPlusPointerTests ClightPlusStartupTests ClightPlusWorkflowTests \
  ClightPlusModularTests ClightPlusVerificationTests ClightPlusSetupTests
```

Import `ClightPlus` for the compiler, memory model and program proof
templates. The `ClightPlus/Modules` examples prove individual function
contracts. The `ClightPlus/Assemblies` examples connect those contracts to
linked programs. The CompCert dependency subset in `ClightPlus/CompCert`
contains the syntax and semantics used by this development.

The certification tests check the assumptions of selected declarations.
The event model in `CompCert/Events.lean` declares external functions and
inline assembly semantics and their properties as parameters.
