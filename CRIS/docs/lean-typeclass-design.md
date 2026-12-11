# Typeclass Design Notes: Lean 4 vs Coq

This note records design differences between Coq's and Lean 4's typeclass
search systems that come up repeatedly when porting Iris-style developments
(Iris-Coq → Iris-Lean, CRIS-Coq → CRIS-Lean).  Read this when you hit
errors like "cannot find synthesization order for instance" or "typeclass
instance problem is stuck", or when a Coq proof using `IsOp`,
`AsFractional`, etc. doesn't translate directly.

## Ownership in the current port

CRIS registers ownership instances with upstream Iris. Splitting an assertion uses
`Iris.IsOp .split a b₁ b₂`. Combining two assertions uses
`Iris.IsOp .merge a b₁ b₂`. The direction tells proof-mode search which of the
three resources it can infer. See the instances for `own` in
[Own.lean](../CRIS/IrisSystem/Own.lean).

The design discussion below describes the earlier, directionless version of
`IsOp` used during the original port.

## TL;DR

- Coq's TC search is **open unification**: every argument participates in
  unification; the search picks an instance whose conclusion fits.
- Lean's TC search is **input/output separated**: the class designer marks
  some positions as `outParam` (or `semiOutParam`); the search becomes a
  function from inputs to outputs.
- This trade gives Lean orders-of-magnitude better TC performance and
  predictability, at the cost of rejecting some Coq idioms (notably
  `IsOp`-driven `IntoSep` and friends).
- Practical workaround in Iris-Lean: write per-RA specialized instances
  whose inputs syntactically expose the output values.

## How TC search differs

### Coq's open-unification search

```coq
Class IntoSep {PROP : bi} (P Q1 Q2 : PROP) : Prop :=
  into_sep : P ⊢ Q1 ∗ Q2.

Global Instance into_sep_own γ a b1 b2 :
  IsOp a b1 b2 → IntoSep (own γ a) (own γ b1) (own γ b2).
```

When TC tries to solve `IntoSep (own γ (foo • bar)) ?Q1 ?Q2`:

1. Lookup candidate instances; `into_sep_own` matches.
2. Unify the conclusion: `a := foo • bar`, but `b1 b2 ?Q1 ?Q2` are still
   metavariables.
3. Premise `IsOp (foo • bar) ?b1 ?b2` is solved by `is_op_op : IsOp (a • b) a b`,
   forcing `?b1 := foo, ?b2 := bar`.
4. Outputs: `?Q1 := own γ foo, ?Q2 := own γ bar`.

Coq doesn't care about the order in which metavariables are resolved — it's
all one unification problem.  This is flexible but has well-known downsides:

- **Search space explodes.** Every instance whose conclusion *might* unify
  is a candidate; large developments (Iris-Coq) have spawned an entire
  cottage industry around `Hint Mode` declarations and instance priorities
  to keep TC search tractable.
- **Loops are easy.** With unconstrained search, a poorly-designed
  instance can recurse forever.
- **Errors are opaque.** "No instance found for `IntoSep _ _ _`" tells you
  almost nothing about which arguments are at fault.

Coq's `Hint Mode` directive is essentially a per-class annotation that
restricts which positions must be concrete before search starts.  It's an
afterthought feature, not enforced by the type system.

### Lean 4's input/output separation

Lean uses three annotations:

| Annotation       | Meaning                                                                                            |
|------------------|----------------------------------------------------------------------------------------------------|
| (default)        | Position is an **input**: must be concrete (or at least determinable) for TC search to start.       |
| `outParam α`     | Position is an **output**: TC search ignores it when keying the discrimination tree, fills it in based on the chosen instance. |
| `semiOutParam α` | A middle ground: TC may start with a metavariable here, but the position still keys the discrimination tree.                  |

Iris-Lean's `IntoSep` looks like:

```lean
class IntoSep [BI PROP] (P : PROP) (Q1 Q2 : outParam PROP) where
  into_sep : P ⊢ Q1 ∗ Q2
```

`Q1 Q2` are explicitly **outputs**.  TC search becomes a function: given
`P`, find an instance, get `Q1 Q2` as a side effect.  This makes TC fast
(discrimination tree keys on `P` only), predictable, and gives clear
error messages.

The cost: Lean enforces a **synthesization-order check** at instance
declaration time.  For each implicit argument of an instance, Lean asks
"can this be uniquely determined from the inputs and earlier-determined
implicits?"  If not, the instance is rejected.

This is what bites the `IsOp`-driven pattern in CRIS-Lean.

## The `IsOp` example

```lean
-- Verbatim Coq translation that does NOT compile in Lean:
instance into_sep_own {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (a b₁ b₂ : A) [IsOp a b₁ b₂] :
    IntoSep (own γ a) (own γ b₁) (own γ b₂)
```

Lean rejects this:

```
cannot find synthesization order for instance @into_sep_own
all remaining arguments have metavariables: @IsOp A inst✝¹ a ?b₁ ?b₂
```

Walking through Lean's check:

- The instance conclusion is `IntoSep (own γ a) (own γ b₁) (own γ b₂)`.
- `IntoSep`'s **inputs** are `P` (= `own γ a`); `Q1 Q2` are `outParam`.
- From `P = own γ a`, Lean recovers `γ` and `a`.
- `b₁` and `b₂` appear only in (i) the `outParam` slots `(own γ b₁) (own γ b₂)`
  and (ii) the `IsOp a b₁ b₂` premise.
- Output slots don't determine inputs (that's the whole point of
  `outParam`).  And the `IsOp` premise is supposed to be *checked*, not
  *solved*, in the synthesization-order pass.
- So `b₁ b₂` look unresolvable.  Reject.

In Coq, `IsOp` is checked by *running TC search on it*, which uses
unification to fill in `b₁ b₂` based on `a` and the available `IsOp`
instances.  Lean's order check happens *before* it would do that, so it
sees the metavariables and gives up.

## Three workarounds

### (a) Make `IsOp`'s `b₁ b₂` `outParam` upstream

```lean
class IsOp [CMRA α] (a : α) (b1 b2 : outParam α) : Prop where
  is_op : a = b1 • b2
```

Now `[IsOp a b₁ b₂]` is a function: given `a`, produce `b₁ b₂`.  The
synthesization-order check on `into_sep_own` walks:

1. From input `own γ a`, we get `γ a`.
2. Premise `IsOp a b₁ b₂` is now an output-mode constraint, so it
   *produces* `b₁ b₂` rather than constraining them.
3. With `b₁ b₂` known, the conclusion type-checks.

Pros: minimal-change Coq translation works.

Cons: this makes `IsOp` semantically a function on `a`.  Lean will commit
to the *first* matching `IsOp` instance forever.  Iris-Coq has multiple
`IsOp` instances (one per RA's natural decomposition), all of which would
need careful priority management.  The blast radius spans every dependent
instance.

### (b) Per-RA explicit instances *(currently used in CRIS-Lean)*

Don't rely on a generic `IsOp`-parametric instance.  Instead, for each
RA that has fractional structure, write specific instances whose inputs
syntactically expose the decomposition:

```lean
instance into_sep_ghost_var (γ : GName) (q₁ q₂ : PNat) (a : A) :
    IntoSep (ghost_var γ (q₁ + q₂) a) (ghost_var γ q₁ a) (ghost_var γ q₂ a) where
  into_sep := (ghost_var_split γ q₁ q₂ a).mp
```

`q₁ q₂` appear inside the input `ghost_var γ (q₁ + q₂) a`, so syntactic
unification on `P` determines them.  No `IsOp` premise needed.

Pros: local, additive, no upstream changes.  Mirrors Iris-Lean's existing
style for other RAs.

Cons: scales O(RA × proof-mode-class).  Decompositions that aren't
syntactically `_+_` (e.g., a fraction defined opaquely) aren't covered.

### (c) Drop `outParam` entirely

```lean
class IntoSep [BI PROP] (P : PROP) (Q1 Q2 : PROP) where
  ...
```

The `IsOp`-based instance compiles (now `Q1 Q2` are inputs, so they're
recovered from the conclusion).  But:

- TC search refuses to start when invoked with metavariable `Q1 Q2`
  ("typeclass instance problem is stuck").
- Every IPM destructuring tactic (`icases`, `imod`, `iframe`, `iapply`)
  internally constructs `IntoSep _ ?Q1 ?Q2` queries — they all break.
- The discrimination-tree lookup loses its key on `P` (or rather, becomes
  more permissive in unhelpful ways), hurting performance and
  predictability.

A non-starter as a general fix.  The `semiOutParam` middle ground
preserves invocation-time search but is still a more invasive upstream
change than (b).

## Practical recommendation for Iris-style ports

1. Default to **(b)**.  It's local, additive, and matches the pattern
   Iris-Lean already uses for other RAs.  The proof-mode class instances
   you typically need per RA:

   - `IntoSep`, `FromSep` — for `iCases "[H₁ H₂]"` and `iSplitL`.
   - `IntoAnd` — for `iCases "[H₁ H₂]"` over `∧` (rarer).
   - `CombineSepAs` (priority `default - 10` so fractional combines beat
     this) — for `iCombine "H₁ H₂" as "H"`.
   - `CombineSepGives` — for `iCombine "H₁ H₂" gives "%H"` (validity
     extraction).

2. Reach for **(a)** only if downstream code needs decompositions that
   aren't syntactically `_+_`.  Plan for an upstream PR that includes
   priority adjustments for every `IsOp` instance in `Iris.Algebra`.

3. **Never (c).**  The cost cascades through the entire IPM tactic
   surface.

## On `Fractional` / `AsFractional`

The public Iris package provides `Iris.Qp`, `Iris.Fractional`, and
`Iris.AsFractional`. Its proof mode supplies instances for splitting fractional
ownership and combining compatible fractions. CRIS instantiates these classes
for ghost variables and for both authoritative and fragment ownership of ghost
maps. See [GhostVar.lean](../CRIS/IrisSystem/Lib/GhostVar.lean) and
[GhostMap.lean](../CRIS/IrisSystem/Lib/GhostMap.lean).

## Quick reference

When porting a Coq Iris instance and Lean rejects it with "cannot find
synthesization order":

1. Check whether the instance's output positions are `outParam`.
2. Ask: is each implicit argument determined by a syntactic subterm of
   the inputs?
3. If yes → port directly.
4. If no → match against the *concrete* shape of the input (e.g.,
   `_+_`, `_•_`).  This is option (b).
5. If the input shape is opaque → consider option (a), but be aware of
   its downstream consequences.

When porting a Coq Iris user proof and `iCases` / `iCombine` / `imod`
fail to split a fraction or combine two halves:

1. Check `CRIS/CRIS/IrisSystem/Lib/<RA>.lean` for an `into_sep_X` /
   `from_sep_X` / `combine_sep_as_X` / `combine_sep_gives_X` instance.
2. If absent → add it following option (b).  Use `<RA>_split` /
   `<RA>_combine` (or `Fractional.fractional`) as the proof body.

## Further reading

- Lean reference manual on typeclasses: search for "outParam" and
  "synthesization order".
- Iris-Coq's `Hint Mode` declarations in `iris/proofmode/classes.v` —
  these are the Coq counterparts to Lean's `outParam` choices.
- `Iris.tactics.md` (in this repo) for the Lean-side IPM tactic surface.
- `CRIS/PORT-STATUS.md` for which proof-mode instances have actually
  been registered in CRIS-Lean.
