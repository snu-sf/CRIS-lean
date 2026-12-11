/-
Copyright (c) 2025-2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Software Foundations Lab
-/
module

public import CRIS.IrisCompat.Algebra.CMRA
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.Updates
public import Iris.Std.Positives
public import CRIS.IrisSystem.BaseLogic.UPred
public import CRIS.IrisSystem.Lib.Allocs
meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete Iris.Discrete.CMRA

/-!
# Global resource algebras (CRIS-style, setoid-free)

This file mirrors the CRIS `iris_system/iprop.v` design.  Without OFE/step
indexing, every CMRA is "discrete", so a `DRA` is just a Discrete.CMRA.

A `GRA` is indexed by `Fin len → DRA`, and the underlying `UCMRA` is the
discrete-function CMRA over per-index `allocs` cameras (one per ghost name).

Note: We follow the Coq convention of naming the GRA variable `Σ`, but in
Lean the bare `Σ` token clashes with the `Σ`-type (sigma) syntax, so we use
the «»-escaped form `«Σ»` whenever the identifier appears in binder position.
Users of this library can either use `«Σ»` directly or pick another variable
name (e.g. `Γ`, `G`).
-/

/-! ## Discrete resource algebras

In CRIS without step indexing every camera is automatically discrete, so a
`DRA` is just a Discrete.CMRA.  `DRA.{u}` is universe-polymorphic in the carrier
universe so that downstream resource algebras (notably the invariant
slots `OwnIRA α` for `α : GAT.t.{u}` in `Invariants.lean`) can live at
arbitrary universes. -/

@[rocq_alias DRA]
structure DRA.{u} where
  /-- The underlying carrier RA. -/
  RA : Type u
  cmra : CMRA RA

attribute [instance] DRA.cmra

/-- Smart constructor for a DRA from a CMRA. -/
@[rocq_alias DRA_mk]
def DRA.ofCMRA.{u} (RA : Type u) [CMRA RA] : DRA.{u} := ⟨RA, inferInstance⟩

/-! ## Ghost names

Following the CRIS pattern, a ghost name is a positive binary number (matching
Coq's `gname := positive`).  The constant `base_γ` is reserved for the "base"
name used to bootstrap the resource. -/

@[rocq_alias cris.gname]
abbrev GName := Pos

/-- Setoid-free counterpart of Rocq's canonical `gnameO := leibnizO gname`.
In Lean, `GName` already carries Leibniz equality, so the OFE wrapper erases. -/
@[rocq_alias gnameO]
abbrev gnameO := GName

/-- The base ghost name. -/
@[rocq_alias base_γ]
def base_γ : GName := Pos.P1

/-! ## Global resource algebras -/

@[rocq_alias GRA]
class GRA.{u} where
  /-- Number of resource algebras in this GRA. -/
  len : Nat
  /-- Lookup function from index to per-index DRA. -/
  lookup : Fin len → DRA.{u}

/-- An index into a GRA. -/
@[rocq_alias gid]
abbrev gid.{u} («Σ» : GRA.{u}) : Type := Fin «Σ».len

namespace GRA

/-- The carrier RA at index i. -/
@[rocq_alias GRA_lookup_RA]
abbrev RA.{u} («Σ» : GRA.{u}) (i : gid «Σ») : Type u := («Σ».lookup i).RA

/-- The CMRA instance at index i. -/
instance instCMRA.{u} («Σ» : GRA.{u}) (i : gid «Σ») : CMRA (RA «Σ» i) := («Σ».lookup i).cmra

end GRA

/-!
## Underlying UCMRA of a GRA

`GRAUR Σ = (i : gid Σ) → AllocsUR GName (GRA.RA Σ i)`: a dependent
discrete-function from indices to per-index `allocs` cameras over `GName`.
-/

@[rocq_alias GRAUR]
abbrev GRAUR.{u} («Σ» : GRA.{u}) : Type u := (i : gid «Σ») → AllocsUR GName (GRA.RA «Σ» i)

@[rocq_alias GRA_discrete]
instance instUCMRAGRAUR.{u} («Σ» : GRA.{u}) : UCMRA (GRAUR «Σ») := inferInstance

/-! ## The base resource

The initial resource pre-allocates every ghost name in every slot, so any
specific ghost name can later be split off into a fragment via `allocsAuth_alloc`.
-/

@[rocq_alias initial]
def initial.{u} («Σ» : GRA.{u}) : GRAUR «Σ» := fun i => allocsAuth (GRA.RA «Σ» i) (fun _ => True)

@[rocq_alias initial_valid]
theorem initial_valid.{u} («Σ» : GRA.{u}) : ✓ initial «Σ» := by
  intro i
  exact allocsAuth_valid (A := GRA.RA «Σ» i) (fun _ => True)

/-! ## inG: cameras included in a GRA -/

/-- A typeclass asserting that a CMRA `RA` matches some entry in `Σ`.

The `inG_heq` field witnesses that the CMRA structure on `RA` agrees with the
canonical one on `GRA.RA Σ inG_id`.  In practice, instances satisfy this by
`rfl`. -/
@[rocq_alias cris.inG]
class inG.{u} (RA : Type u) [iA : CMRA RA] («Σ» : GRA.{u}) where
  inG_id : gid «Σ»
  inG_prf : GRA.RA «Σ» inG_id = RA
  inG_heq : HEq (GRA.instCMRA «Σ» inG_id) iA := by rfl

/-! ## subG: GRA inclusion -/

/-- A typeclass for `Σ₁` being a "sub-GRA" of `Σ₂`.

The Coq fork's `subG` provides full UCMRA equality (equality of carriers
**and** CMRA structures) at every index.  In the Lean port we mirror
this via `DRA` equality: a `subG Σ₁ Σ₂` exhibits, for every index `i` in
`Σ₁`, an index `j` in `Σ₂` such that `Σ₁.lookup i = Σ₂.lookup j` as
DRAs (i.e., both the carrier RA and the CMRA structure agree). -/
@[rocq_alias subG]
class subG.{u} («Σ₁» «Σ₂» : GRA.{u}) where
  subG_in : ∀ i : gid «Σ₁»,
    Σ' j : gid «Σ₂», («Σ₁».lookup i) = («Σ₂».lookup j)

namespace subG

@[rocq_alias subG_refl]
instance subG_refl.{u} («Σ» : GRA.{u}) : subG «Σ» «Σ» where
  subG_in i := ⟨i, rfl⟩

/-- Type-level corollary: from `subG Σ₁ Σ₂` we obtain that the carriers
agree at the chosen index. -/
def subG_in_RA.{u} («Σ₁» «Σ₂» : GRA.{u}) [h : subG «Σ₁» «Σ₂»] (i : gid «Σ₁») :
    Σ' j : gid «Σ₂», GRA.RA «Σ₁» i = GRA.RA «Σ₂» j :=
  let ⟨j, hd⟩ := h.subG_in i
  ⟨j, congrArg DRA.RA hd⟩

end subG

/-! ## GRAs.app — concatenation of GRAs

This mirrors the Coq fork's `GRAs.app : GRA → GRA → GRA` from
`theories/iris_system/iprop.v`.  It produces a GRA whose lookup function
combines the two argument GRAs' lookup functions via `Fin.addCases`. -/

namespace GRAs

/-- The empty GRA (zero RAs). -/
@[rocq_alias GRAs.nil]
def nil.{u} : GRA.{u} where
  len := 0
  lookup i := i.elim0

/-- The singleton GRA from a single DRA. -/
@[rocq_alias GRAs.singleton]
def singleton.{u} (A : DRA.{u}) : GRA.{u} where
  len := 1
  lookup _ := A

/-- Concatenate two GRAs: lookup in the result splits between the two
    argument GRAs by index range. -/
@[rocq_alias GRAs.app]
def app.{u} («Σ₁» «Σ₂» : GRA.{u}) : GRA.{u} where
  len := «Σ₁».len + «Σ₂».len
  lookup := Fin.addCases «Σ₁».lookup «Σ₂».lookup

end GRAs

namespace subG

/-- `subG_app_l`: if `Σ ⊆ Σ₁`, then `Σ ⊆ Σ₁ ++ Σ₂`. -/
@[rocq_alias subG_app_l]
instance subG_app_l.{u} («Σ» «Σ₁» «Σ₂» : GRA.{u}) [h : subG «Σ» «Σ₁»] :
    subG «Σ» (GRAs.app «Σ₁» «Σ₂») where
  subG_in i :=
    let ⟨j, hj⟩ := h.subG_in i
    ⟨Fin.castAdd «Σ₂».len j, by
      show «Σ».lookup i = Fin.addCases «Σ₁».lookup «Σ₂».lookup (Fin.castAdd «Σ₂».len j)
      rw [Fin.addCases_left]
      exact hj⟩

@[rocq_alias subG_app_l_inG_id]
theorem subG_app_l_inG_id.{u} («Σ» «Σ₁» «Σ₂» : GRA.{u})
    (subGins : subG «Σ» «Σ₁») (i : gid «Σ») :
    (@subG_app_l «Σ» «Σ₁» «Σ₂» subGins).subG_in i =
      let ⟨j, jprf⟩ := subGins.subG_in i
      ⟨Fin.castAdd «Σ₂».len j, by
        show «Σ».lookup i =
          Fin.addCases «Σ₁».lookup «Σ₂».lookup (Fin.castAdd «Σ₂».len j)
        rw [Fin.addCases_left]
        exact jprf⟩ := by
  rfl

/-- `subG_app_r`: if `Σ ⊆ Σ₂`, then `Σ ⊆ Σ₁ ++ Σ₂`. -/
@[rocq_alias subG_app_r]
instance subG_app_r.{u} («Σ» «Σ₁» «Σ₂» : GRA.{u}) [h : subG «Σ» «Σ₂»] :
    subG «Σ» (GRAs.app «Σ₁» «Σ₂») where
  subG_in i :=
    let ⟨j, hj⟩ := h.subG_in i
    ⟨Fin.natAdd «Σ₁».len j, by
      show «Σ».lookup i = Fin.addCases «Σ₁».lookup «Σ₂».lookup (Fin.natAdd «Σ₁».len j)
      rw [Fin.addCases_right]
      exact hj⟩

@[rocq_alias subG_app_r_inG_id]
theorem subG_app_r_inG_id.{u} («Σ» «Σ₁» «Σ₂» : GRA.{u})
    (subGins : subG «Σ» «Σ₂») (i : gid «Σ») :
    (@subG_app_r «Σ» «Σ₁» «Σ₂» subGins).subG_in i =
      let ⟨j, jprf⟩ := subGins.subG_in i
      ⟨Fin.natAdd «Σ₁».len j, by
        show «Σ».lookup i =
          Fin.addCases «Σ₁».lookup «Σ₂».lookup (Fin.natAdd «Σ₁».len j)
        rw [Fin.addCases_right]
        exact jprf⟩ := by
  rfl

/-- `subG_inv`: from `subG (Σ₁ ++ Σ₂) Σ`, we obtain both `subG Σ₁ Σ` and
    `subG Σ₂ Σ`.  This is used by `solve_inG`-style instance resolution. -/
@[rocq_alias subG_inv]
def subG_inv.{u} («Σ₁» «Σ₂» «Σ» : GRA.{u}) (h : subG (GRAs.app «Σ₁» «Σ₂») «Σ») :
    subG «Σ₁» «Σ» × subG «Σ₂» «Σ» :=
  ⟨{ subG_in := fun i =>
       let ⟨j, hj⟩ := h.subG_in (Fin.castAdd «Σ₂».len i)
       ⟨j, by
         have hcase : (GRAs.app «Σ₁» «Σ₂»).lookup (Fin.castAdd «Σ₂».len i) =
                      «Σ₁».lookup i := Fin.addCases_left i
         exact hcase ▸ hj⟩ },
   { subG_in := fun i =>
       let ⟨j, hj⟩ := h.subG_in (Fin.natAdd «Σ₁».len i)
       ⟨j, by
         have hcase : (GRAs.app «Σ₁» «Σ₂»).lookup (Fin.natAdd «Σ₁».len i) =
                      «Σ₂».lookup i := Fin.addCases_right i
         exact hcase ▸ hj⟩ }⟩

end subG

@[rocq_alias subG_inG]
def subG_inG.{u} («Σ» : GRA.{u}) (A : DRA.{u})
    (H : subG (GRAs.singleton A) «Σ») : inG A.RA «Σ» := by
  rcases H.subG_in ⟨0, Nat.zero_lt_succ 0⟩ with ⟨j, Hj⟩
  have Hj' : A = «Σ».lookup j := by
    exact Hj
  cases Hj'
  exact { inG_id := j, inG_prf := rfl }

@[rocq_alias inG_id_subG_inG]
theorem inG_id_subG_inG.{u} (Γ : GRA.{u}) (RA : DRA.{u})
    (inΓ : subG (GRAs.singleton RA) Γ) :
    (subG_inG Γ RA inΓ).inG_id =
      (inΓ.subG_in ⟨0, Nat.zero_lt_succ 0⟩).1 := by
  unfold subG_inG
  rcases H : inΓ.subG_in ⟨0, Nat.zero_lt_succ 0⟩ with ⟨j, Hj⟩
  simp only
  have Hj' : RA = Γ.lookup j := by
    exact Hj
  cases Hj'
  rfl

/-! ## iProp -/

/-- The iProp type for a given GRA: a non-step-indexed predicate over the
    underlying resource carrier. -/
@[rocq_alias iProp]
abbrev iProp.{u} («Σ» : GRA.{u}) : Type u := UPred (GRAUR «Σ»)

@[rocq_alias iPropO]
abbrev iPropO.{u} («Σ» : GRA.{u}) : Type u := iProp «Σ»

@[rocq_alias iPropI]
abbrev iPropI.{u} («Σ» : GRA.{u}) : Type u := iProp «Σ»

end CRIS
