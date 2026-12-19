# CRIS synchronization with Rocq 5632c793

## Baseline and coverage

Lean commit `ab32103` has no recorded exact Rocq revision. The closest
identifiable state is around `12e97a84`–`8d6649a4`. It already has a
function-start lookup fallback. It still represents a key as a pair,
passes the invariant explicitly to module simulation and uses nested
options for simulation lookups. These precede the changes in `f283588e`,
`b2fdccdf` and `83d38e5e`. The port therefore includes the intervening
core changes up to `9477e3f4`.

Run the declaration audit from the repository root with a local Rocq checkout.

```sh
for old in 9477e3f4 8d6649a4
do
  python3 -B scripts/audit_cris_sync.py --baseline ~/CRIS --lean-root . \
    --old "$old" --new 5632c793 > "/tmp/cris-sync-$old.md"
done
```

| Old revision | Added | Header changed | Moved | Moved and changed | Moved with proof edits | Proof only | Rows with Lean candidates |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `9477e3f4` | 153 | 12 | 36 | 14 | 4 | 11 | 230 / 230 |
| `8d6649a4` | 175 | 145 | 35 | 15 | 4 | 50 | 424 / 424 |

The counts exclude removed and unchanged declarations. The audit reports
name and file matches. It cannot establish equivalence of statements or proofs.
Its `pending-*` statuses include matched changes. For the main range,
`pending-add` includes 151 additions and 46 unchanged rows. Two new local
`wf_src` lemmas appear under `pending-move`.

Manual checks for the split modules and the earlier range follow.

* The audit selects `MIRed.yield` and `MIRed.spawn` for two unqualified
  names. The actual definitions are `HelpingOnOff.yield` and
  `HelpingOnOff.spawn` in `Library/Helping/HelpingOnOffBaseCore.lean`.
  The role proofs share the `wf_src` lemma from that file.
* Rocq's local `Let _msim` in `ISim.v` corresponds to direct applications
  of `_msim` to both function maps and the invariant in `ISim.lean`.
* Seven removals follow the upstream changes. Three private context
  extension lemmas give way to `ISim_sim_fun_extend_ctx` and its map
  lemma. Flattening the lookup result eliminates the `msim_nodupC`
  closure and its three lemmas.
* The three earlier `pending-remove` rows are intentional. Lean keeps `sf`
  as a definition constructing the new `key` structure and retains
  `ctxr_swap` and `ctxr_compose_mix` for existing clients.

## Proof structure

* The invariant witness is chosen after state allocation. The function map
  extension relation carries the context through function simulation.
  Cancellation and filtering use the corresponding per-function lemmas.
* `Tr.has_error` follows a finite prefix of completed interactions.
  `Beh.improves_safe` transports safety by trace inclusion. The extended
  behavior and prophecy proofs handle the error case explicitly.
* Tamed triples and updates use the scheduler and atomic accessor rules.
  `ElimInvLarge` handles witnesses above the universe of Iris's native
  `ElimInv` instance. Small witnesses still use that instance.
* Helping introduces the request resources and `prehelp` first. The
  definitions of `run` and `help` change together with the erasure proof so
  that the intermediate revision builds. The main coinduction dispatches
  to the ordinary, owner and helper lemmas. The owner proof separates
  prehelp, execution of one's own job, foreign jobs and helping.
  The final rules cover completed requests and both no-namespace variants.

## Tactic fidelity checklist

Each test path below is relative to the new `test/tactics/` tree and omits
`.lean`. The comments above the individual examples identify the branch
and its observable result. Tests of committed failures distinguish those
arms from optional fallbacks.

| Rocq branch | Lean operation and distinguishing test | Test path |
| --- | --- | --- |
| `_hnorm_itr` entry, expand, context, reduce true or false | Simplify at each entry, descend through the context, then resume expansion or stop. Test an absent context and non-definitional reductions. | `ProofMode/HNorm` |
| Source and target normalization | Select the respective program, including a framed relation. Reject an invalid target or a dependent argument. | `ProofMode/HNorm` |
| Bounded set membership | Check zero fuel, singleton, left union and right union, then continue through Boolean conjunction or list membership. | `ProofMode/HNormInstances` |
| Scope and call filters | Reduce symbolic reads and writes, raw events, a filtered call and a spawn. Leave unknown membership unresolved. | `ProofMode/MaskNormalization` |
| `greplace_s`, `greplace_t`, `gcNormS`, `gcNormT` | Inspect the two program arguments of `gpaco7`, abstract all occurrences and put the equality first. Reject a different head. | `Simulations/GSim/GSimTactics` |
| `iIst` | Select the invariant of `isim` and reject an unrelated goal even with a local `Ist`. | `Simulations/MSim/ITactics` |
| `prove_inline_cond` | Try direct evidence, extensions, submaps and concrete lookup. Backtrack on an unrelated submap. Reject self-inclusions and cycles. | `Simulations/MSim/InlineCond` |
| `simpl_sp` | Prefer direct equality to weakening. Leave an absent lookup or missing fact alone. | `Simulations/MSim/LookupTactics` |
| `rewrite_fnsem_lookup` | Use an opaque lookup first. Otherwise expose aliases, module addition, sandbox and spec conversion. Check singleton, insertion hit and miss, unsupported heads and first occurrence only. | `Simulations/MSim/LookupTactics` |
| `solve_msk`, `msk_solve` | Try assumption, a cleared context, then the original context. Compute closed decisions, exclude either open branch, or preserve an undecided condition. | `Simulations/MSim/MaskTactics` |
| `cSimpl_in H` | `cSimpl in H` rewrites splits and casts for both universes, injects homogeneous or heterogeneous casts, strips `some` and splits pairs. Stop at other heads without substitution. | `Simulations/MSim/Tactics` |
| `cStartModSim` | Common right module or direct constructor, with inferred or explicit invariant, retained frame and invalid goal. | `Simulations/MSim/TacticsInit` and `CRIS.Simulations.MSim.Test.TacticsInit` |
| `cStartFunSim` | Direct or single wand, persistent or spatial introduction, existing proof-mode context, opaque lookup evidence, unsupported head and committed premise failure. | `Simulations/MSim/TacticsInit` |
| `solve_ndisj` | Decompose unions, search subsets and disjointness, normalize differences, use symmetry only for a right difference and prove distinct siblings by congruence. Reject equal siblings and unrelated goals. | `IrisCompat/Std/NamespaceSolver` |
| `iAuIntro`, `iAaccIntro` | Separate the spatial context, introduce default or explicit patterns, frame the selection, keep unresolved masks first and reject unrelated goals. | `IrisSystem/Atomic` |
| `LocalInvOpen`, `iinv` | Try explicit evidence or level and mask obligations. Check arithmetic, disjointness, set inclusion, failed opens and reduction before identity. | `Library/Scheduler/LocalWInv` |
| `tAaccIntro`, opening invariants | Simple or relational accessor, committed source-post failure, invalid goal, small and large witnesses. | `Library/Scheduler/TameAtomicRules` |
| `tForceT` | Recognize a bound target update or the triple form, preserving the retry condition. Test a bad source, unsupported simulation, missing bind and strict or optional fallback. | `Library/Scheduler/TameAtomicRules` |
| Prophecy dispatch | Recognize `tame_update_proph`, retain the last yield and commit on a failed premise. Unknown heads fail in strict mode and leave the goal intact in optional mode. | `Library/Scheduler/TameAtomicProph` |
| Prehelp stop | `_helpingPrehelpZero` selects `k false`. Reject the wrong flag, side, event or relation. | `Library/Helping/HelpingTactics` |

The existing `CRIS.Examples.Sequential.ImpSystem.Mem.Test.MemTactics` tests
exercise the concrete memory lookup path. `Common/Behavior` checks error
prefixes, safety transfer and the different behaviors of empty `Take` and
empty `Choose`. The default Lake target includes all 17 regression modules
and the existing examples.

## Validation

Run from the `CRIS` package directory. The last line of each build follows
its command.

```sh
lake build $(find test/tactics -name '*.lean' | sed 's/\.lean$//;s|/|.|g' | sort) \
  CRIS.Simulations.MSim.Test.TacticsInit \
  CRIS.Examples.Sequential.ImpSystem.Mem.Test.MemTactics
# Build completed successfully (3274 jobs).
lake build
# Build completed successfully (3633 jobs).
```

A scan with `Lean.collectAxioms` over the theorem constants from all
`CRIS` and `test.tactics` modules found 8,706 constants and only
`propext`, `Classical.choice` and `Quot.sound`. The two length checks in
`helping_exports_long` now use kernel reduction through `decide`.

To repeat the check from the same directory, run this Bash block.

```bash
set -euo pipefail
{
  echo 'import Lean'
  echo 'import CRIS'
  find CRIS test/tactics -name '*.lean' | sort | sed 's/\.lean$//;s|/|.|g;s/^/import /'
  cat <<'LEAN'
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (n, info) in env.constants do
    unless info matches .thmInfo _ do continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`CRIS).isPrefixOf mod || (`test.tactics).isPrefixOf mod do continue
    count := count + 1
    for ax in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{n} uses {ax}"
  logInfo m!"Checked {count} theorem constants"
LEAN
} | lake env lean --stdin
# Checked 8706 theorem constants
```
