# Porting Coq tactics to Lean — required method

## Scope
Applies to any task described as "port", "translate", or "reimplement" a Coq
`Ltac`/`Ltac2` tactic in Lean 4.

## Rule 1 — Fidelity of control structure is the deliverable
The port must reproduce the SOURCE TACTIC'S CONTROL STRUCTURE, not merely its
input/output behavior.

- A Coq tactic that does `match goal` / `lazymatch goal` MUST be ported as an
  explicit discrimination on the goal `Expr` in `TacticM`, using `Qq` `~q(...)`
  patterns (or `Lean.Meta` `let_expr`/`matchExpr`). One Lean match-arm per Coq
  branch, IN THE SAME ORDER.
- FORBIDDEN as a substitute for goal-matching: `repeat (...)`,
  `first | ... | ...` used to emulate the whole tactic, `simp`/`aesop` blanket
  calls, or any "try everything until something sticks" approach. These discard
  the branch structure and are an automatic rejection.
- `match goal` → Lean `match` on the `Expr` (commit by structure, body may fail).
  `lazymatch goal` → SAME, and you must NOT add backtracking across arms:
  once an arm's PATTERN matches, that arm is committed; if its body fails, the
  whole tactic fails. Do not wrap arms in `first` or `try` to recover.
- Coq inner `match` (the backtracking kind, e.g. on a reduced term) → Lean
  `match` on the reduced `Expr`; its fallback arm is a real alternative. Preserve
  this distinction explicitly and note it in a comment.
- Recursive Coq tactics → `partial def` (or an explicit fuel parameter). Mark
  which it is and why.

## Rule 2 — One arm per branch, annotated
Each Lean match-arm MUST carry a comment quoting the Coq branch it implements,
e.g. `-- Coq: | |- Ret _ = _ => reflexivity`. A reviewer must be able to line up
Coq branches and Lean arms 1:1. Missing or merged branches must be called out
explicitly with justification; silent merging is a rejection.

## Rule 3 — Name/idiom mapping table
At the top of the ported file, include a comment block mapping every Coq lemma/
tactic to its Lean counterpart you used (`eapply L` → `apply L`, `orb_true_r` →
`Bool.or_true`, `rewrite ! L /=` → `simp only [L]`, `eval cbn in t` →
`whnf`/`Meta.simp`, etc.). If you could not find a Lean counterpart, STOP and ask
rather than substituting a blanket tactic.

## Rule 4 — Tests are mandatory and branch-covering
No tactic port is complete without tests. For EACH match-arm:
- Provide at least one test whose goal matches that arm's pattern.
- The test's expected behavior must DISTINGUISH that arm from the catch-all and
  from adjacent arms (i.e. a port that collapsed branches into
  `repeat (rw; apply)` must FAIL at least one test). State, in a comment on the
  test, which faithful behavior it pins down.
- Tests live in `<TESTS_DIR>` (see below). Each is a real Lean `example`/`theorem`
  that the tactic closes, or an expected-failure test using
  `#guard_msgs`/`fail_if_success` where the Coq branch is meant to fail.
- Run the tests (`lake build <test target>` / `lake test`) and paste the result.
  Do not report success without a green build.

## Test location
- If I specify a path, use it.
- Otherwise default to `test/tactics/<TacticName>.lean`, mirroring the source
  module path. If that directory convention doesn't exist yet, create it and say
  so. Add the file to the lake test target.

## Output contract for every port task
1. The ported tactic file (with Rule-2 comments + Rule-3 mapping block).
2. The test file (Rule 4), one arm covered per `example`.
3. The build/test command you ran and its output.
4. A short "fidelity checklist": list each Coq branch and the Lean arm + test
   that covers it. If any branch is unported, say which and why.

## When you cannot be faithful
If a Coq construct has no clean Lean analogue, DO NOT silently fall
back to `repeat`/`simp`. Stop, state the gap, and ask which stub or dependency to
target.
