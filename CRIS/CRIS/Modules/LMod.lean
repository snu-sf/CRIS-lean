/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.Fn
public import CRIS.Modules.LModTr
public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.PartialMap
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Local modules (CRIS port)

Lean port of `theories/modules/LMod.v`.

The monomorphic Coq baseline exposes only the local-module record, function
lookup, and compilation through `LModTr.trans`.  Finite-yield universe-lifting
helpers from the previous branch are intentionally not part of this public API.
-/

namespace CRIS

open itreeS
open Iris.Std
open scoped itreeS.ITreeNotations

namespace LMod

/-- Coq:
```coq
Record t (Σ : Type) : Type := mk {
  fnsems : gmap fname (Any.t → itree (lmodE Σ) Any.t);
  initial_st : lstateT Σ;
}.
```
-/
@[rocq_alias LMod.t]
structure t.{g} («Σ» : Type (g+1)) : Type (g+2) where
  fnsems : GMap fname (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g})
  initial_st : lstateT.{g} «Σ»

@[rocq_alias LMod.mk]
abbrev mk {«Σ» : Type (g+1)}
    (fnsems : GMap fname (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
    (initial_st : lstateT.{g} «Σ») : t.{g} «Σ» :=
  { fnsems := fnsems, initial_st := initial_st }

@[rocq_alias LMod.fnsems]
abbrev fnsems {«Σ» : Type (g+1)} (ms : t.{g} «Σ») :
    GMap fname (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) :=
  ms.fnsems

@[rocq_alias LMod.initial_st]
abbrev initial_st {«Σ» : Type (g+1)} (ms : t.{g} «Σ») : lstateT.{g} «Σ» :=
  ms.initial_st

/-- Coq:
```coq
Definition prog {Σ} (ms : t Σ) : string → option (Any.t → itree (lmodE Σ) Any.t) :=
  λ fn, (fnsems ms) !! (funid fn).
```
-/
@[rocq_alias LMod.prog]
def prog {«Σ» : Type (g+1)} (ms : t.{g} «Σ») :
    String → Option (Any.t.{g} → Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) :=
  fun fn => PartialMap.get? (fnsems ms) (fname.funid fn)

/-- Coq:
```coq
Definition compile (ms : t) : Any.t → itree coreE Any.t := λ arg,
  bd <- ((fnsems ms) !! entry)? ;;
  snd <$> LModTr.trans (prog ms) (bd arg) (initial_st ms).
```
-/
@[rocq_alias LMod.compile]
def compile {«Σ» : Type (g+1)} (ms : t.{g} «Σ») :
    Any.t.{g} → Citree.{g} coreE.{g} Any.t.{g} :=
  fun arg =>
    bd <- unwrapU (E := coreE.{g}) (PartialMap.get? (fnsems ms) fname.entry) ;;
    out <- LModTr.trans (prog ms) (bd arg) (initial_st ms) ;;
    Ret out.2

end LMod
end CRIS
