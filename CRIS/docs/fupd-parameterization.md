# The CRIS `(b, E)` fupd parameterization vs Lean's `BIFUpdate`

This note documents why CRIS-Lean does **not** register
`BIFUpdate (iProp Σ)` as an instance, while the Coq baseline does.  Read
this when you wonder why `=|n,Ew|={E1,E2}=>` desugars to a custom
`uPred_fupd` rather than the standard Lean `|={E1,E2}=>` notation, or
why `iMod` on a CRIS fupd dispatches via per-instance `ElimModal` rules
instead of the generic `BIFUpdate`-driven path.

## TL;DR

- CRIS's fupd carries two extra parameters compared to standard Iris:
  `b : Nat` (level cap) and `E : CoPset` (wsat-set).
- Coq lets you register **one `BiFUpd` instance per `(b, E)` pair** —
  `Global Instance uPred_bi_fupd n E : BiFUpd (iPropI Σ)`.
- Lean 4 typeclass resolution is **input → output**: `BIFUpdate` has one
  canonical instance per `PROP`, and there is no way to dispatch on the
  values of `b, E` at call site.  Multiple `BIFUpdate (iProp Σ)`
  instances differing only in `(b, E)` would be ambiguous.
- The Lean port keeps the six fupd mixin laws as standalone theorems
  (`uPred_fupd_mono`, `uPred_fupd_trans`, …) and registers
  `ElimModal`/`IntoAcc` instances directly on the parameterized
  `uPred_fupd Pred interp b E E1 E2 P`.  Downstream code uses the
  custom `=|n,Ew|={E1,E2}=>` notation, not the generic Iris one.

## What `b` and `E` mean

CRIS's fupd, from `theories/iris_system/invariants.v:436-440`, has the
shape

```coq
Local Definition uPred_fupd_def b (E E1 E2 : coPset) (P : iProp Σ) : iProp Σ :=
  wsatl b E ∗ ownE E1 o==∗ (wsatl b E ∗ ownE E2 ∗ P).
```

versus standard Iris's `bi_fupd`, which only has `(E1, E2, P)`.  The two
extra parameters are:

### `b : level` — the level cap for impredicativity

CRIS replaces Iris's step-indexing with **explicit level
stratification**: propositions at level `n` (`GTerm.t α n`) may only
mention resources at levels `< n`.  The fupd at level `b` is the
modality that can open invariants stored at any level `n < b`.

Concretely

```coq
Definition wsatl n X : iProp Σ := [∗ list] x ∈ (seq 0 n), wsat x X.
```

is the world-satisfaction up to but not including level `b`.  Different
proof contexts work at different `b`s — e.g., a proof about a level-3
protocol that opens level-2 invariants needs `b = 3`.  Higher-level
fupds can open everything lower-level fupds can, plus more (`fupd_mon`).

### `E : coPset` — the wsat-set (namespace coverage)

`wsatl b E` is parameterized by which set of namespaces it covers.
When you split a `winv (Ew, _)` along disjoint namespaces, each piece
has a different `E`.  Standard Iris implicitly works at "all
namespaces" (`⊤`); CRIS exposes `E` so that disjoint fragments can be
framed.

This shows up directly in `fupd_mon_namespace`:

```coq
Lemma fupd_mon_namespace n Ew Ew' E1 E2 P :
  Ew' ⊆ Ew → (=|n,Ew'|={E1,E2}=> P) ⊢ (=|n,Ew|={E1,E2}=> P).
```

i.e., the fupd is monotone in `E` (the wider the wsat-set, the more
namespaces are open for invariant access).

## Why Coq lets you parameterize the BiFUpd instance

Coq's typeclass resolution allows **multiple instances of the same
class differing only by parameters**:

```coq
Global Instance uPred_bi_fupd n E : BiFUpd (iPropI Σ) :=
  {| bi_fupd_mixin := (uPred_fupd_mixin n E) |}.
```

Every `(n, E)` pair produces a distinct `BiFUpd (iPropI Σ)` instance.
Coq's open-unification search picks the right one from the proof
context — typically the user writes `iMod` and Coq elaborates `n, E`
from the surrounding hypothesis types.

## Why Lean's `BIFUpdate` rejects this

Lean's `BIFUpdate` is declared (`Iris/BI/Updates.lean:36, 102`) as

```lean
class FUpd (PROP : Type _) where
  fupd : CoPset → CoPset → PROP → PROP

class BIFUpdate (PROP : Type _) [BI PROP] extends FUpd PROP where
  subset : ...
  except0 : ...
  mono : ...
  trans : ...
  mask_frame_r' : ...
  frame_r : ...
```

Two consequences:

### 1. `fupd` is fixed at three arguments

`fupd : CoPset → CoPset → PROP → PROP` has slots only for `(E1, E2, P)`.
There is no `b : Nat` or `E : CoPset` slot.  To embed CRIS's
`(b, E)`, we would have to **fix them at instance-declaration time**:

```lean
-- We could write this for any fixed n, E:
instance uPred_bi_fupd_at_3_top : BIFUpdate (iProp «Σ») where
  fupd := uPred_fupd Pred interp 3 ⊤
  ...
```

but that permanently locks the level cap and namespace set for *all*
`|={_,_}=>` notation users in the project.

### 2. There is one canonical instance per `PROP`

Lean 4's typeclass synthesizer is keyed by type.  You can technically
declare two `BIFUpdate (iProp Σ)` instances differing only in `(n, E)`,
but the resolver sees them both as candidates for the same head and
either flags ambiguity or arbitrarily picks one.  There is no
"context-dependent dispatch" the way Coq has: Lean does **not** look at
surrounding types to choose between two instances of the same head.

Concretely, if we tried

```lean
instance uPred_bi_fupd (n : Nat) (E : CoPset) : BIFUpdate (iProp «Σ») := ⟨...⟩
```

then `n` and `E` are **not determined** by the goal `BIFUpdate (iProp «Σ»)`,
and Lean reports the same "instance does not provide concrete values
for (semi-)out-params" error class we hit on `into_acc_inv` (and worse —
unlike `into_acc_inv`, there is no `synthInstance.checkSynthOrder false`
escape, because the resolver still has nothing to pick `n, E` *from*
when synthesizing a bare `BIFUpdate (iProp Σ)` query).

## How the Lean port works around it

We **register none** of `uPred_bi_fupd`/`uPred_bi_bupd_fupd`/
`uPred_bi_own_bupd_fupd` as typeclass instances.  Instead:

### Standalone laws

The six fupd mixin laws are proved as ordinary theorems on the
parameterized `uPred_fupd Pred (interp := interp) b E E1 E2 P`:

| Coq name (`uPred_fupd_mixin n E`) | Lean theorem in `Invariants.lean` |
|-----------------------------------|-----------------------------------|
| `uPred_fupd_intro_subseteq`       | `uPred_fupd_intro_subseteq`       |
| `uPred_fupd_except0`              | `uPred_fupd_except0`              |
| `uPred_fupd_mono`                 | `uPred_fupd_mono`                 |
| `uPred_fupd_trans`                | `uPred_fupd_trans`                |
| `uPred_fupd_mask_frame_r'`        | `uPred_fupd_mask_frame_r'`        |
| `uPred_fupd_frame_r`              | `uPred_fupd_frame_r`              |

A user who actively wants the `BIFUpdate (iProp Σ)` typeclass machinery
in a specific `(n, E)` context can construct a local bundle and write

```lean
letI : BIFUpdate (iProp «Σ») := {
  fupd := uPred_fupd Pred (interp := interp) n E
  subset := uPred_fupd_intro_subseteq Pred interp n E
  except0 := uPred_fupd_except0 Pred interp n E
  mono := uPred_fupd_mono Pred interp n E
  trans := uPred_fupd_trans Pred interp n E
  mask_frame_r' := uPred_fupd_mask_frame_r' Pred interp n E
  frame_r := uPred_fupd_frame_r Pred interp n E
}
```

inside their proof — the standalone laws give every field.  This is
analogous to Coq's `iMod` picking an instance, only made explicit.

### Custom notation

Notation `=|n,Ew|={E1,E2}=>` (declared in `Invariants.lean`) desugars
**directly** to `uPred_fupd Pred interp n Ew E1 E2`, **not** through the
`FUpd.fupd` projection.  This means you write the level and namespace
explicitly at every fupd, rather than having them implicit-via-
typeclass.

### Custom proof-mode instances

Tactical dispatch on the parameterized fupd is provided by direct
`ElimModal`/`IntoAcc` instances, which we register directly on
`uPred_fupd Pred interp …` rather than going through a `BIFUpdate`
abstraction:

| Lean instance                       | Purpose                                    |
|-------------------------------------|--------------------------------------------|
| `elim_modal_fupd_fupd_gen`          | `imod` of one fupd inside an outer fupd   |
| `elim_modal_fupd_fupd_simple`       | Simpler specialization (matched masks)    |
| `into_acc_inv`                      | `iinv` opens an `Inv N p` invariant       |
| `elim_winv_simple`                  | `imod` of fupd inside a `winv ==∗ Q` goal |

Several of these need `set_option synthInstance.checkSynthOrder false`
because the parameters `n, Ew, E, interp` are not determined by the
head of `Pacc` (the IPM-instance idiom — see
`Iris/ProofMode/Instances.lean` for analogous uses).

## Practical implications

- **Don't write `|={E1,E2}=>` in CRIS code.**  That notation is keyed
  to `FUpd.fupd` and would resolve via standard Iris's `BIFUpdate`,
  which we don't provide for `iProp Σ`.  Always use
  `=|n,Ew|={E1,E2}=>`.
- **`iMod` works directly on the parameterized form.**  Our
  `ElimModal` instances dispatch on `uPred_fupd Pred interp n Ew E1 E2`
  shapes, mirroring Coq's behaviour but going through different
  internals.
- **Don't try to register a `BIFUpdate (iProp Σ)` instance** with `n, E`
  as instance parameters — Lean rejects it for the reasons above.
  Construct local bundles via `letI` only when a downstream lemma
  explicitly requires `BIFUpdate`.

## Could this be fixed upstream?

In principle, Iris-Lean could:

1. Add an extra-parameter version of `BIFUpdate`, e.g.
   `class BIFUpdateExt (PROP : Type _) (Param : Type _) [BI PROP] where ...`,
   where `Param := Nat × CoPset` for CRIS's case.  This would work but
   diverges from Iris-Coq's class hierarchy, complicates downstream
   code that expects plain `BIFUpdate`, and adds a class with no other
   client.
2. Use a wrapper type `CRISFUpd Σ n E := iProp Σ` per `(n, E)` and put
   the canonical `BIFUpdate (CRISFUpd Σ n E)` instance on it.  But then
   every fupd-using proof would have to change types, and the wrapper
   is purely cosmetic.

Neither approach has clear benefits over keeping the current "no
bundled instance, six standalone laws" design, especially since CRIS
already needs custom proof-mode instances for the parameterized form
anyway.  The PORT-STATUS marks this as the only `Invariants.lean` item
that remains "deferred" — not because we're working on it, but to
record the deviation explicitly.
