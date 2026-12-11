/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.IrisSystem.Invariants
public import CRIS.IrisSystem.SProp
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.Own
public import Iris.Std.CoPset
public import Iris.Std.Namespaces
public import Iris.Std.Positives
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std

/-! # Syntactic invariants (CRIS port)

Lean port of `theories/iris_system/syn_invariants.v`.

The Coq file lifts the resource-level invariant predicates
`ownI`/`ownIReserve`/`ownD`/`ownE`/`wsatAuth` from `invariants.v` to
their syntactic counterparts (`syn_inv`, `syn_winv`, etc.) and proves
they reduce to the semantic ones via `solve_sl_red`.

This Lean port:

* Defines the `SInv` module (syntax + smart constructors).
* Defines the derived syntactic invariant predicates (`syn_ownE`,
  `syn_inv_satall`, `syn_wsat`, `syn_wsatl`, `syn_wsats`, `syn_inv`,
  `syn_fupd`) and their `SLRed` reductions.
* Defines the bundled `Cris.synG`/`Cris.semG`, `cris_coreG`, the concrete
  `inv_instances` module, and `inv_instances.winv_alloc`. -/

/-! ## SInv: invariant-related ops

This module is universe-polymorphic.  The concrete CRIS instance below
uses `ST.t.{g}` at syntax universe `g+1`, so the invariant syntax can
coexist with ST payloads while avoiding the old hard-coded universe 1. -/

namespace SInv

/-- The four invariant-related operations. -/
inductive ops.{u} : Type u
  | _ownI (i : Pos)
  | _ownI_reserve (X : CoPset)
  | _ownD (i : Pos)
  | _wsat_auth (X : CoPset)

def arity.{u} : ops.{u} → Type u → Type u
  | ops._ownI _,         _ => ULift.{u} (Fin 1)
  | ops._ownI_reserve _, _ => ULift.{u} (Fin 0)
  | ops._ownD _,         _ => ULift.{u} (Fin 1)
  | ops._wsat_auth _,    _ => ULift.{u} (Fin 0)

@[rocq_alias SInv.syntax]
instance sat.{u} : SAT.t.{u} where
  ops := ops
  arity := arity

variable {α : GAT.t.{u}}
variable {Γ : HRA.{u}} {«Σ» : GRA.{u}}

/-- The semantic interpretation: maps each op to the corresponding
resource-level predicate from `Invariants.lean`. -/
@[rocq_alias SInv.interp_aux]
noncomputable def interpAux [iG : invGS Γ «Σ» α] [subHG Γ «Σ»]
    (n : level) (op : sat.ops) :
    (sat.arity op (GTerm.t_prev α n) → GTerm.t α n) →
    (sat.arity op (GTerm.t_prev α n) → iProp «Σ») →
    iProp «Σ» :=
  match op with
  | ops._ownI i =>
      fun syn _ => ownI («Σ» := «Σ») i (syn ⟨0⟩)
  | ops._ownI_reserve X =>
      fun _ _ => ownIReserve («Σ» := «Σ») n X
  | ops._ownD i =>
      fun syn _ => ownD («Σ» := «Σ») i (syn ⟨0⟩)
  | ops._wsat_auth X =>
      fun _ _ => wsatAuth («Σ» := «Σ») n X

@[reducible, rocq_alias SInv.interp]
noncomputable def interp (Γ : HRA.{u}) («Σ» : GRA.{u})
    [invGS Γ «Σ» α] [subHG Γ «Σ»] :
    SATIntp.t (iProp «Σ») α sat where
  sem := interpAux (Γ := Γ) («Σ» := «Σ»)

@[rocq_alias SInv.synG]
class synG (α : GAT.t.{u}) : Type u where
  synG_inG : GAT.inG sat α

attribute [reducible, instance] synG.synG_inG

@[rocq_alias SInv.semG]
class semG (α : GAT.t.{u}) [synG α]
    (Γ : HRA.{u}) («Σ» : GRA.{u}) [invGS Γ «Σ» α] [subHG Γ «Σ»]
    (β : GATIntp.t (iProp «Σ») α) : Prop where
  semG_inG_field : GATIntp.inG (iProp «Σ») sat α (interp Γ «Σ») β

attribute [instance] semG.semG_inG_field

variable [synG α]

/-- Syntactic `ownI`. -/
@[rocq_alias syn_ownI]
def syn_ownI {n : level} (i : Pos) (p : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat) (ops._ownI i) (fun _ => p)

/-- Syntactic `ownI_reserve`. -/
@[rocq_alias syn_ownI_reserve]
def syn_ownI_reserve {n : level} (X : CoPset) : GTerm.t α n :=
  GTerm.cur (A := sat) (ops._ownI_reserve X) (fun e => e.down.elim0)

/-- Syntactic `ownD`. -/
@[rocq_alias syn_ownD]
def syn_ownD {n : level} (i : Pos) (p : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat) (ops._ownD i) (fun _ => p)

/-- Syntactic `wsat_auth`. -/
@[rocq_alias syn_wsat_auth]
def syn_wsat_auth (n : level) (X : CoPset) : GTerm.t α n :=
  GTerm.cur (A := sat) (ops._wsat_auth X) (fun e => e.down.elim0)

/-! ### SLRed reduction lemmas for SInv operators.
These mirror `solve_sl_red` in Coq.  Each reduces to the corresponding
resource-level predicate via `SATRed.cur`.

Note: these are written as plain `theorem`s (not `instance`s) because
Lean's typeclass search cannot determine `Γ` and `β` from the
goal — they appear only in the dependencies (`semG α Γ Σ β`) and not
in the syntactic term `syn_ownI i p`.  Coq circumvents this by using
section variables for `Γ` and `β`.  Downstream proofs can apply these
lemmas explicitly via `exact (ownI_red ...)` or `(ownI_red ...).sl_red`. -/

@[rocq_alias ownI_red]
theorem ownI_red {α : GAT.t.{u}} {Γ : HRA.{u}} {«Σ» : GRA.{u}} [synG α]
    [iG : invGS Γ «Σ» α] [subHG Γ «Σ»]
    {β : GATIntp.t (iProp «Σ») α} [semG α Γ «Σ» β]
    (n : level) (i : Pos) (p : GTerm.t α n) :
    CRIS.SLRed (β := β) n (syn_ownI (α := α) (n := n) i p)
      (ownI («Σ» := «Σ») (iG := iG) i p) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_ownI i p) : iProp «Σ») ⊣⊢ _
    unfold syn_ownI
    rw [SATRed.cur (β := β) (B := interp Γ «Σ») n (ops._ownI i) _]
    exact .rfl

@[rocq_alias ownI_reserve_red]
theorem ownI_reserve_red {α : GAT.t.{u}} {Γ : HRA.{u}} {«Σ» : GRA.{u}} [synG α]
    [iG : invGS Γ «Σ» α] [subHG Γ «Σ»]
    {β : GATIntp.t (iProp «Σ») α} [semG α Γ «Σ» β]
    (n : level) (X : CoPset) :
    CRIS.SLRed (β := β) n (syn_ownI_reserve (α := α) (n := n) X)
      (ownIReserve («Σ» := «Σ») (iG := iG) n X) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_ownI_reserve X) : iProp «Σ») ⊣⊢ _
    unfold syn_ownI_reserve
    rw [SATRed.cur (β := β) (B := interp Γ «Σ») n (ops._ownI_reserve X) _]
    exact .rfl

@[rocq_alias ownD_red]
theorem ownD_red {α : GAT.t.{u}} {Γ : HRA.{u}} {«Σ» : GRA.{u}} [synG α]
    [iG : invGS Γ «Σ» α] [subHG Γ «Σ»]
    {β : GATIntp.t (iProp «Σ») α} [semG α Γ «Σ» β]
    (n : level) (i : Pos) (p : GTerm.t α n) :
    CRIS.SLRed (β := β) n (syn_ownD (α := α) (n := n) i p)
      (ownD («Σ» := «Σ») (iG := iG) i p) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_ownD i p) : iProp «Σ») ⊣⊢ _
    unfold syn_ownD
    rw [SATRed.cur (β := β) (B := interp Γ «Σ») n (ops._ownD i) _]
    exact .rfl

@[rocq_alias wsat_auth_red]
theorem wsat_auth_red {α : GAT.t.{u}} {Γ : HRA.{u}} {«Σ» : GRA.{u}} [synG α]
    [iG : invGS Γ «Σ» α] [subHG Γ «Σ»]
    {β : GATIntp.t (iProp «Σ») α} [semG α Γ «Σ» β]
    (n : level) (X : CoPset) :
    CRIS.SLRed (β := β) n (syn_wsat_auth (α := α) n X)
      (wsatAuth («Σ» := «Σ») (iG := iG) n X) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_wsat_auth n X) : iProp «Σ») ⊣⊢ _
    unfold syn_wsat_auth
    rw [SATRed.cur (β := β) (B := interp Γ «Σ») n (ops._wsat_auth X) _]
    exact .rfl

end SInv

/-! ## Cris.synG, Cris.semG, cris_coreG

These bundle together the syntactic / semantic ghost-state classes for
the full CRIS logic (`SL.synG` for the BI/Plainly/BUpd/iProp fragments
plus `SInv.synG`). -/

namespace Cris

/-- `Cris.synG` bundles the syntactic-class instances.  The syntax universe is
`g+1` because `ST.t.{g}` stores `Type g` payloads. -/
@[rocq_alias Cris.synG]
class synG (Γ : HRA.{g+1}) (τ : TypG.t.{g+1}) (α : GAT.t.{g+1}) : Type (g+1) where
  synG_STτ : STτ.t.{g} τ
  synG_SL  : SL.synG Γ τ α
  synG_SInv : SInv.synG α

attribute [reducible, instance] synG.synG_STτ synG.synG_SL synG.synG_SInv

@[rocq_alias Cris.semG]
class semG (Γ : HRA.{g+1}) (τ : TypG.t.{g+1}) (α : GAT.t.{g+1}) [synG Γ τ α]
    («Σ» : GRA.{g+1}) [subHG Γ «Σ»] [invGS Γ «Σ» α]
    (β : GATIntp.t (iProp «Σ») α) : Prop where
  semG_SL   : SL.semG Γ τ α «Σ» β
  semG_SInv : SInv.semG α Γ «Σ» β

attribute [instance] semG.semG_SL semG.semG_SInv

end Cris

/-- The bundled "core" Cris ghost class. -/
@[rocq_alias cris_coreG]
class cris_coreG (Γ : HRA.{g+1}) («Σ» : GRA.{g+1}) (α : GAT.t.{g+1})
    (β : GATIntp.t (iProp «Σ») α) (τ : TypG.t.{g+1})
    [subHG Γ «Σ»] [invGS Γ «Σ» α] : Type (g+1) where
  cris_synG : Cris.synG Γ τ α
  cris_semG : @Cris.semG Γ τ α cris_synG «Σ» _ _ β

attribute [reducible, instance] cris_coreG.cris_synG
attribute [instance] cris_coreG.cris_semG

/-! ## Derived syntactic constructors and SLRed instances

These mirror the Coq `derived`, `reduction` modules in `syn_invariants.v`.
The Coq fork places these in a section parameterized by:
* `invGS Γ Σ α` - which provides `inG ownERA Γ` (within the HRA Γ).
* `subHG Γ Σ` - to lift `inG _ Γ` to `inG _ Σ`.
* `SInv.synG α`, `SInv.semG α Γ Σ β` - the SInv module's syntactic+semantic.
* `SL.synG Γ τ α`, `SL.semG Γ τ α Σ β` - the BI/Plainly/BUpd/iProp modules.

The Lean definitions below now use the same `Γ`/`Σ` split as Coq:
`syn_ownE` uses the `ownERA` instance from `Γ`, and the semantic `ownE`
lifts that same instance through `subHG Γ Σ`. -/

/-! ### Syntactic `ownE` (uses `SPropiProp.syn_own` and a Γ-local `inG`) -/

namespace Cris

/-- Syntactic ownership of the enabled-namespace token. -/
@[rocq_alias syn_ownE]
def syn_ownE {α : GAT.t} {Γ : HRA} («Σ» : GRA)
    [iG : invGS Γ «Σ» α]
    [SPropiProp.synG Γ α]
    {n : Nat} (E : CoPset) : GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (M := OwnERA) iG.enabled_name
    (INM := iG.toinvGpreS.invGpreS_E)
    (OwnERA.valid E : OwnERA)

/-- Syntactic invariant-satisfaction body for a single (i, p) pair. -/
@[reducible]
def syn_inv_satall_body
    {α : GAT.t} {τ : TypG.t} {Γ : HRA} («Σ» : GRA)
    [iG : invGS Γ «Σ» α]
    [SPropBi.synG τ α] [SPropiProp.synG Γ α] [SInv.synG α]
    {n : Nat} (i : Pos) (p : GTerm.t α n) : GTerm.t α n :=
  SPropBi.syn_sep (τ := τ)
    (SInv.syn_ownI (α := α) (n := n) i p)
    (SPropBi.syn_or (τ := τ)
      (SPropBi.syn_sep (τ := τ) p (SInv.syn_ownD (α := α) (n := n) i p))
      (syn_ownE («Σ» := «Σ») (Γ := Γ) (α := α) (n := n) ({i} : CoPset)))

/-- Syntactic invariant satisfaction over a level-`n` invariant set.
    Each entry contributes either an invariant body (with `ownD`) or the
    corresponding `ownE` token. -/
@[rocq_alias syn_inv_satall]
def syn_inv_satall
    {α : GAT.t} {τ : TypG.t} {Γ : HRA} («Σ» : GRA)
    [iG : invGS Γ «Σ» α]
    [SPropBi.synG τ α] [SPropiProp.synG Γ α] [SInv.synG α]
    {n : Nat} (I : Iris.Std.GMap Pos (GTerm.t α n)) : GTerm.t α n :=
  SPropBi.syn_big_sepM (τ := τ) (α := α) (n := n) (K := Pos)
    (A := GTerm.t α n)
    (syn_inv_satall_body (α := α) (τ := τ) (Γ := Γ) «Σ» (iG := iG))
    I

/-! ### SLRed reduction lemma for `syn_ownE`

The proof relies on the Coq-faithful `invGpreS_E : inG OwnERA Γ.toGRA`
shape from `Invariants.lean`: `syn_ownE` and semantic `ownE` now use the
same Γ-local `inG` and the same `subHG Γ Σ` lift. -/

@[rocq_alias ownE_red]
theorem ownE_red {α : GAT.t} {Γ : HRA} {«Σ» : GRA}
    [iG : invGS Γ «Σ» α] [hsub : subHG Γ «Σ»]
    [SPropiProp.synG Γ α]
    {β : GATIntp.t (iProp «Σ») α} [SPropiProp.semG Γ α «Σ» β]
    {n : Nat} (E : CoPset) :
    CRIS.SLRed (β := β) n (syn_ownE («Σ» := «Σ») (Γ := Γ) (α := α) (n := n) E)
      (ownE («Σ» := «Σ») (iG := iG) E) := by
  refine ⟨?_⟩
  show (GTermSem.t (β := β) n
      (syn_ownE («Σ» := «Σ») (Γ := Γ) (α := α) (n := n) E) : iProp «Σ») ⊣⊢ _
  unfold syn_ownE ownE
  exact (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
    (M := OwnERA) (INM := iG.toinvGpreS.invGpreS_E)
    n iG.enabled_name (OwnERA.valid E)).sl_red

/-! ### World-satisfaction and user-facing syntactic predicates -/

/-- Syntactic world satisfaction restricted to a namespace set. -/
@[rocq_alias syn_wsat]
def syn_wsat {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {τ : TypG.t.{g+1}}
    {α : GAT.t.{g+1}}
    [iG : invGS Γ «Σ» α]
    [STτ.t.{g} τ] [SPropBi.synG τ α] [SPropiProp.synG Γ α] [SInv.synG α]
    (n : Nat) (X : CoPset) : GTerm.t α (n + 1) :=
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+1}))
    (ST.type.gmapT ST.type.sPropT)
    (fun I =>
      let dom := gmap_dom_coPset I
      SPropBi.syn_sep (τ := τ)
        (SPropBi.syn_pure (τ := τ) (dom ⊆ X))
        (SPropBi.syn_sep (τ := τ)
          (⤉ (syn_inv_satall (τ := τ) (Γ := Γ) («Σ» := «Σ») (α := α) I))
          (⤉ (SInv.syn_ownI_reserve (α := α) (n := n) (X \ dom)))))

/-- Syntactic list of world-satisfaction predicates up to level `n`. -/
@[rocq_alias syn_wsatl]
def syn_wsatl {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {τ : TypG.t.{g+1}}
    {α : GAT.t.{g+1}}
    [iG : invGS Γ «Σ» α]
    [STτ.t.{g} τ] [SPropBi.synG τ α] [SPropiProp.synG Γ α] [SInv.synG α] :
    (n : Nat) → CoPset → GTerm.t α n
  | 0,     _ => SPropBi.syn_emp (τ := τ)
  | n + 1, X =>
      SPropBi.syn_sep (τ := τ)
        (⤉ (syn_wsatl (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n X))
        (syn_wsat (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n X)

/-- Syntactic full world-satisfaction state. -/
@[rocq_alias syn_wsats]
def syn_wsats {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {τ : TypG.t.{g+1}}
    {α : GAT.t.{g+1}}
    [iG : invGS Γ «Σ» α]
    [STτ.t.{g} τ] [SPropBi.synG τ α] [SPropiProp.synG Γ α] [SInv.synG α]
    (n : Nat) (E : CoPset) : GTerm.t α n :=
  SPropBi.syn_sep (τ := τ)
    (SInv.syn_wsat_auth (α := α) n E)
    (syn_wsatl (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n E)

/-- User-facing syntactic invariant predicate. -/
@[rocq_alias syn_inv]
def syn_inv {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {τ : TypG.t.{g+1}}
    {α : GAT.t.{g+1}}
    [invGS Γ «Σ» α]
    [STτ.t.{g} τ] [SPropBi.synG τ α] [SPropiProp.synG Γ α] [SInv.synG α]
    {n : level} (N : Namespace) (p : GTerm.t α n) : GTerm.t α n :=
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+1}))
    (ST.type.baseT (ULift.{g, 0} Pos))
    (fun i =>
      SPropBi.syn_and (τ := τ)
        (SPropBi.syn_pure (τ := τ) (i.down.down ∈ (nclose N : CoPset)))
        (SInv.syn_ownI (α := α) (n := n) i.down.down p))

/-- Syntactic fancy update. -/
@[rocq_alias syn_fupd]
def syn_fupd {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {τ : TypG.t.{g+1}}
    {α : GAT.t.{g+1}}
    [iG : invGS Γ «Σ» α]
    [STτ.t.{g} τ] [SPropBi.synG τ α] [SPropiProp.synG Γ α] [SInv.synG α]
    {n : level} (Ew E1 E2 : CoPset) (P : GTerm.t α n) : GTerm.t α n :=
  SPropBi.syn_wand (τ := τ)
    (SPropBi.syn_sep (τ := τ)
      (syn_wsatl (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n Ew)
      (syn_ownE (Γ := Γ) («Σ» := «Σ») (α := α) (n := n) E1))
    (SPropiProp.syn_own_bupd (Γ := Γ)
      (SPropBi.syn_sep (τ := τ)
        (syn_wsatl (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n Ew)
        (SPropBi.syn_sep (τ := τ)
          (syn_ownE (Γ := Γ) («Σ» := «Σ») (α := α) (n := n) E2)
          P)))

attribute [irreducible] syn_inv syn_fupd

/-! ### SLRed reduction instances for derived invariant syntax -/

section reduction

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {τ : TypG.t.{g+1}}
variable {α : GAT.t.{g+1}}
variable [hsub : subHG Γ «Σ»] [iG : invGS Γ «Σ» α]
variable [synG Γ τ α]
variable {β : GATIntp.t (iProp «Σ») α} [semG Γ τ α «Σ» β]

local instance ownI_red_inst {n : Nat} (i : Pos) (p : GTerm.t α n) :
    SLRed (β := β) n (SInv.syn_ownI (α := α) (n := n) i p)
      (ownI («Σ» := «Σ») (iG := iG) i p) :=
  SInv.ownI_red (Γ := Γ) («Σ» := «Σ») (β := β) n i p

local instance ownI_reserve_red_inst {n : Nat} (X : CoPset) :
    SLRed (β := β) n (SInv.syn_ownI_reserve (α := α) (n := n) X)
      (ownIReserve («Σ» := «Σ») (iG := iG) n X) :=
  SInv.ownI_reserve_red (Γ := Γ) («Σ» := «Σ») (β := β) n X

local instance ownD_red_inst {n : Nat} (i : Pos) (p : GTerm.t α n) :
    SLRed (β := β) n (SInv.syn_ownD (α := α) (n := n) i p)
      (ownD («Σ» := «Σ») (iG := iG) i p) :=
  SInv.ownD_red (Γ := Γ) («Σ» := «Σ») (β := β) n i p

local instance wsat_auth_red_inst (n : Nat) (X : CoPset) :
    SLRed (β := β) n (SInv.syn_wsat_auth (α := α) n X)
      (wsatAuth («Σ» := «Σ») (iG := iG) n X) :=
  SInv.wsat_auth_red (Γ := Γ) («Σ» := «Σ») (β := β) n X

local instance ownE_red_inst {n : Nat} (E : CoPset) :
    SLRed (β := β) n (syn_ownE (Γ := Γ) («Σ» := «Σ») (α := α) (n := n) E)
      (ownE («Σ» := «Σ») (iG := iG) E) :=
  ownE_red (Γ := Γ) («Σ» := «Σ») (β := β) E

@[rocq_alias inv_satall_red]
instance inv_satall_red {n : Nat} (I : Iris.Std.GMap Pos (GTerm.t α n)) :
    SLRed (β := β) n
      (syn_inv_satall (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) I)
      (invSatall («Σ» := «Σ») (α := α) (β := β) (iG := iG) I) := by
  unfold syn_inv_satall invSatall syn_inv_satall_body
  infer_instance

@[rocq_alias wsat_red]
instance wsat_red {n : Nat} (X : CoPset) :
    SLRed (β := β) (n + 1)
      (syn_wsat (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n X)
      (wsat («Σ» := «Σ») (α := α) (β := β) (iG := iG) n X) := by
  unfold syn_wsat wsat
  haveI hf : ∀ I : Iris.Std.GMap Pos (GTerm.t α n),
      SLRed (β := β) (n + 1)
        (let dom := gmap_dom_coPset I
         SPropBi.syn_sep (τ := τ)
          (SPropBi.syn_pure (τ := τ) (dom ⊆ X))
          (SPropBi.syn_sep (τ := τ)
            (⤉ (syn_inv_satall (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) I))
            (⤉ (SInv.syn_ownI_reserve (α := α) (n := n) (X \ dom)))))
        (iprop(⌜gmap_dom_coPset I ⊆ X⌝ ∗ invSatall I ∗
          ownIReserve n (X \ gmap_dom_coPset I)) : iProp «Σ») := by
    intro I
    infer_instance
  exact (SPropBi.exist_red_ST (τ' := τ) (α' := α) (PROP' := iProp «Σ») (β' := β)
    (n + 1) (A := ST.type.gmapT ST.type.sPropT)
    (fun I =>
      let dom := gmap_dom_coPset I
      SPropBi.syn_sep (τ := τ)
        (SPropBi.syn_pure (τ := τ) (dom ⊆ X))
        (SPropBi.syn_sep (τ := τ)
          (⤉ (syn_inv_satall (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) I))
          (⤉ (SInv.syn_ownI_reserve (α := α) (n := n) (X \ dom)))))
    (fun I => iprop(⌜gmap_dom_coPset I ⊆ X⌝ ∗ invSatall I ∗
      ownIReserve n (X \ gmap_dom_coPset I))) (hf := hf))

@[rocq_alias wsatl_red]
instance wsatl_red : (n : Nat) → (X : CoPset) →
    SLRed (β := β) n
      (syn_wsatl (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n X)
      (wsatl («Σ» := «Σ») (α := α) (β := β) (iG := iG) n X)
  | 0, X => by
      refine ⟨?_⟩
      unfold syn_wsatl wsatl
      unfold Iris.BI.bigSepL Iris.Algebra.bigOpL
      exact (SPropBi.empty_red (PROP := iProp «Σ») (β := β) 0).sl_red
  | n + 1, X => by
      unfold syn_wsatl
      have hPrev : SLRed (β := β) n
          (syn_wsatl (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n X)
          (wsatl («Σ» := «Σ») (α := α) (β := β) (iG := iG) n X) :=
        wsatl_red n X
      haveI hPrevI := hPrev
      haveI hLift : SLRed (β := β) (n + 1)
          (⤉ (syn_wsatl (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n X))
          (wsatl («Σ» := «Σ») (α := α) (β := β) (iG := iG) n X) :=
        lift_red n
          (syn_wsatl (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n X)
          (wsatl («Σ» := «Σ») (α := α) (β := β) (iG := iG) n X)
      have hSep : SLRed (β := β) (n + 1)
          (SPropBi.syn_sep (τ := τ)
            (⤉ (syn_wsatl (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n X))
            (syn_wsat (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n X))
          (iprop(wsatl n X ∗ wsat n X) : iProp «Σ») := by
        infer_instance
      refine ⟨?_⟩
      exact hSep.sl_red.trans (wsatl_S (α := α) (β := β) n X).symm

@[rocq_alias wsats_red]
instance wsats_red (n : Nat) (E : CoPset) :
    SLRed (β := β) n
      (syn_wsats (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) n E)
      (wsats («Σ» := «Σ») (α := α) (β := β) (iG := iG) n E) := by
  unfold syn_wsats wsats
  infer_instance

@[rocq_alias inv_red]
instance inv_red {n : Nat} (N : Namespace) (p : GTerm.t α n) :
    SLRed (β := β) n
      (syn_inv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) N p)
      (inv «Σ» α (Γ := Γ) (n := n) N p) := by
  rw [inv_eq «Σ» α (Γ := Γ) (n := n)]
  unfold syn_inv inv_def
  haveI hf : ∀ i : ULift.{g+1, g} (ULift.{g, 0} Pos),
      SLRed (β := β) n
        (SPropBi.syn_and (τ := τ)
          (SPropBi.syn_pure (τ := τ) (i.down.down ∈ nclose N))
          (SInv.syn_ownI (α := α) (n := n) i.down.down p))
        (iprop(⌜i.down.down ∈ nclose N⌝ ∧ ownI (iG := iG) i.down.down p) :
          iProp «Σ») := by
    intro i
    infer_instance
  refine ⟨?_⟩
  exact ((SPropBi.exist_red_ST (τ' := τ) (α' := α) (PROP' := iProp «Σ») (β' := β)
    n (A := ST.type.baseT (ULift.{g, 0} Pos))
    (fun i => SPropBi.syn_and (τ := τ)
      (SPropBi.syn_pure (τ := τ) (i.down.down ∈ nclose N))
      (SInv.syn_ownI (α := α) (n := n) i.down.down p))
    (fun i => iprop(⌜i.down.down ∈ nclose N⌝ ∧ ownI (iG := iG) i.down.down p))).sl_red).trans
    ⟨BI.exists_elim (fun i : ULift.{g+1, g} (ULift.{g, 0} Pos) =>
      BI.exists_intro
        (Ψ := fun i : Pos => iprop(⌜i ∈ nclose N⌝ ∧ ownI (iG := iG) i p))
        i.down.down),
     BI.exists_elim (fun i : Pos =>
      BI.exists_intro
        (Ψ := fun i : ULift.{g+1, g} (ULift.{g, 0} Pos) =>
          iprop(⌜i.down.down ∈ nclose N⌝ ∧ ownI (iG := iG) i.down.down p))
        (ULift.up (ULift.up i)))⟩

@[rocq_alias fupd_red]
instance fupd_red {n : Nat} (Ew E1 E2 : CoPset) (p : GTerm.t α n) (P : iProp «Σ»)
    [SLRed (β := β) n p P] :
    SLRed (β := β) n
      (syn_fupd (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α) Ew E1 E2 p)
      (iprop(=|n,Ew|={E1,E2}=> P) : iProp «Σ») := by
  rw [uPred_fupd_unseal (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) n Ew]
  unfold syn_fupd uPred_fupd_def
  infer_instance

end reduction

end Cris

/-! ## Concrete invariant instances

This mirrors Coq's `Module inv_instances`: the concrete stratified type
family `τ`, concrete syntax family `α`, semantic family `β`, bundled CRIS
instances, and the initial world-invariant allocation lemma. -/

namespace inv_instances

/-! ### `τ` and related instances -/

@[reducible, rocq_alias inv_instances.τ]
def τ.{g} : TypG.t.{g+1} where
  __GATOM _ := (ST.t : SAT.t.{g+1})
attribute [instance] τ

@[rocq_alias inv_instances.typG]
instance typG.{g} : STτ.t.{g} τ.{g} where
  inG := ⟨0, rfl⟩

/-! ### `α` and related instances -/

@[reducible, rocq_alias inv_instances.α]
def α.{g} {Γ : HRA.{g+1}} : GAT.t.{g+1} where
  __GATOM
    | 0 => SPropBi.sat τ
    | 1 => SPropBiPlainly.sat
    | 2 => SPropBiBUpd.sat
    | 3 => SPropiProp.sat Γ
    | _ => SInv.sat

@[rocq_alias inv_instances.SPropBi_in_α]
local instance SPropBi_in_α {Γ : HRA.{g+1}} :
    GAT.inG (SPropBi.sat τ) (α (Γ := Γ)) where
  inG_id := 0
  inG_prf := rfl

@[rocq_alias inv_instances.SPropBiPlainly_in_α]
local instance SPropBiPlainly_in_α {Γ : HRA.{g+1}} :
    GAT.inG SPropBiPlainly.sat (α (Γ := Γ)) where
  inG_id := 1
  inG_prf := rfl

@[rocq_alias inv_instances.SPropBiBUpd_in_α]
local instance SPropBiBUpd_in_α {Γ : HRA.{g+1}} :
    GAT.inG SPropBiBUpd.sat (α (Γ := Γ)) where
  inG_id := 2
  inG_prf := rfl

@[rocq_alias inv_instances.SPropiProp_in_α]
local instance SPropiProp_in_α {Γ : HRA.{g+1}} :
    GAT.inG (SPropiProp.sat Γ) (α (Γ := Γ)) where
  inG_id := 3
  inG_prf := rfl

@[rocq_alias inv_instances.SInv_in_α]
local instance SInv_in_α {Γ : HRA.{g+1}} : GAT.inG SInv.sat (α (Γ := Γ)) where
  inG_id := 4
  inG_prf := rfl

/-! ### `β` and related instances -/

@[reducible, rocq_alias inv_instances.β]
noncomputable def β {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    [invGS Γ «Σ» (α (Γ := Γ))] : GATIntp.t (iProp «Σ») (α (Γ := Γ)) where
  gsem
    | 0 => SPropBi.interp (τ := τ) (α := α (Γ := Γ)) (iProp «Σ»)
    | 1 => SPropBiPlainly.interp (α := α (Γ := Γ)) (iProp «Σ»)
    | 2 => SPropBiBUpd.interp (α := α (Γ := Γ)) (iProp «Σ»)
    | 3 => SPropiProp.interp (Γ := Γ) (α := α (Γ := Γ)) («Σ» := «Σ»)
    | _ + 4 => SInv.interp (Γ := Γ) («Σ» := «Σ») (α := α (Γ := Γ))
attribute [local instance] β

@[rocq_alias inv_instances.SPropBi_in_β]
local instance SPropBi_in_β {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    [invGS Γ «Σ» (α (Γ := Γ))] :
    GATIntp.inG (iProp «Σ») (SPropBi.sat τ) (α (Γ := Γ))
      (SPropBi.interp (τ := τ) (α := α (Γ := Γ)) (iProp «Σ»))
      (β (Γ := Γ) («Σ» := «Σ»)) where
  inG_prf := rfl

@[rocq_alias inv_instances.SPropBiPlainly_in_β]
local instance SPropBiPlainly_in_β {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    [invGS Γ «Σ» (α (Γ := Γ))] :
    GATIntp.inG (iProp «Σ») SPropBiPlainly.sat (α (Γ := Γ))
      (SPropBiPlainly.interp (α := α (Γ := Γ)) (iProp «Σ»))
      (β (Γ := Γ) («Σ» := «Σ»)) where
  inG_prf := rfl

@[rocq_alias inv_instances.SPropBiBUpd_in_β]
local instance SPropBiBUpd_in_β {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    [invGS Γ «Σ» (α (Γ := Γ))] :
    GATIntp.inG (iProp «Σ») SPropBiBUpd.sat (α (Γ := Γ))
      (SPropBiBUpd.interp (α := α (Γ := Γ)) (iProp «Σ»))
      (β (Γ := Γ) («Σ» := «Σ»)) where
  inG_prf := rfl

@[rocq_alias inv_instances.SPropiProp_in_β]
local instance SPropiProp_in_β {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    [invGS Γ «Σ» (α (Γ := Γ))] :
    GATIntp.inG (iProp «Σ») (SPropiProp.sat Γ) (α (Γ := Γ))
      (SPropiProp.interp (Γ := Γ) (α := α (Γ := Γ)) («Σ» := «Σ»))
      (β (Γ := Γ) («Σ» := «Σ»)) where
  inG_prf := rfl

@[rocq_alias inv_instances.SInv_in_β]
local instance SInv_in_β {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    [invGS Γ «Σ» (α (Γ := Γ))] :
    GATIntp.inG (iProp «Σ») SInv.sat (α (Γ := Γ))
      (SInv.interp (Γ := Γ) («Σ» := «Σ») (α := α (Γ := Γ)))
      (β (Γ := Γ) («Σ» := «Σ»)) where
  inG_prf := rfl

/-! ### `cris_coreG` -/

@[rocq_alias inv_instances.Cris_synG]
local instance Cris_synG {Γ : HRA.{g+1}} : Cris.synG Γ τ (α (Γ := Γ)) where
  synG_STτ := typG
  synG_SL :=
    { synG_Bi := { synG_inG := SPropBi_in_α (Γ := Γ) }
      synG_BiPlainly := { synG_inG := SPropBiPlainly_in_α (Γ := Γ) }
      synG_BiBUpd := { synG_inG := SPropBiBUpd_in_α (Γ := Γ) }
      synG_iProp := { synG_inG := SPropiProp_in_α (Γ := Γ) } }
  synG_SInv := { synG_inG := SInv_in_α (Γ := Γ) }

@[rocq_alias inv_instances.Cris_semG]
local instance Cris_semG {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    [invGS Γ «Σ» (α (Γ := Γ))] :
    Cris.semG Γ τ (α (Γ := Γ)) «Σ» (β (Γ := Γ) («Σ» := «Σ»)) where
  semG_SL :=
    { semG_Bi := { semG_inG := SPropBi_in_β (Γ := Γ) («Σ» := «Σ») }
      semG_BiPlainly := { semG_inG := SPropBiPlainly_in_β (Γ := Γ) («Σ» := «Σ») }
      semG_BiBUpd := { semG_inG := SPropBiBUpd_in_β (Γ := Γ) («Σ» := «Σ») }
      semG_iProp := { semG_inG := SPropiProp_in_β (Γ := Γ) («Σ» := «Σ») } }
  semG_SInv := { semG_inG_field := SInv_in_β (Γ := Γ) («Σ» := «Σ») }

@[rocq_alias inv_instances.Cris_G]
local instance Cris_G {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    [Hinv : invGS Γ «Σ» (α (Γ := Γ))] :
    cris_coreG Γ «Σ» (α (Γ := Γ)) (β (Γ := Γ) («Σ» := «Σ»)) τ where
  cris_synG := inferInstance
  cris_semG := inferInstance

@[rocq_alias inv_instances.winv_alloc]
theorem winv_alloc {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}}
      [invGpreS Γ «Σ» (α (Γ := Γ))] [subHG Γ «Σ»] :
      ⊢@{iProp «Σ»} o=> ∃ (Hinv : invGS Γ «Σ» (α (Γ := Γ)))
        (τ' : TypG.t.{g+1}) (β' : GATIntp.t (iProp «Σ») (α (Γ := Γ))),
        ∃ (_ : @cris_coreG Γ «Σ» (α (Γ := Γ)) β' τ' inferInstance Hinv),
          winv (Γ := Γ) («Σ» := «Σ») (α := α (Γ := Γ)) (β := β')
            (iG := Hinv) (⊤, ⊤) := by
    let invPre : invGpreS Γ «Σ» (α (Γ := Γ)) := inferInstance
    let instOwnE : inG OwnERA.{g+1} «Σ» := by
      let _ : inG OwnERA.{g+1} Γ.toGRA := invPre.invGpreS_E
      exact in_subG_general Γ «Σ» (M := OwnERA.{g+1})
    imod (own_admin_alloc («Σ» := «Σ»)) with Hadmin
    imod (own_alloc («Σ» := «Σ»)
      (A := OwnERA.{g+1})
      (iA := instOwnE)
      (a := (OwnERA.valid (⊤ : CoPset) : OwnERA.{g+1}))
      (by
        show ✓ (DisjointLeibnizSet.valid (⊤ : CoPset))
        trivial)) as (γe) HE
    let invAuth : OwnIRA (α (Γ := Γ)) := wsatAuthR (α := α (Γ := Γ)) 0 (⊤ : CoPset)
    have hInvAuthValid : ✓ invAuth := by
      unfold invAuth
      exact wsatAuthR_valid (α := α (Γ := Γ)) 0 (⊤ : CoPset)
    imod (own_alloc («Σ» := «Σ»)
      (A := OwnIRA (α (Γ := Γ))) (iA := invPre.invGpreS_I) (a := invAuth)
      hInvAuthValid) as (γi) HI
    let Hinv : invGS Γ «Σ» (α (Γ := Γ)) :=
      { toinvGpreS := invPre
        enabled_name := γe
        invariant_name := γi }
    iapply own_bupd_intro
    iexists Hinv
    iexists τ
    let βH : GATIntp.t (iProp «Σ») (α (Γ := Γ)) := @β Γ «Σ» inferInstance Hinv
    iexists βH
    let hCore : @cris_coreG Γ «Σ» (α (Γ := Γ)) βH τ inferInstance Hinv :=
      { cris_synG := Cris_synG (Γ := Γ)
        cris_semG := @Cris_semG Γ «Σ» inferInstance Hinv }
    iexists hCore
    unfold winv
    isplitl [Hadmin]
    · iexact Hadmin
    · isplitl [HE]
      · unfold ownE
        iexact HE
      · iexists 0
        unfold wsats wsatl wsatAuth invAuth
        simp
        isplitl [HI]
        · iexact HI
        · iempintro

end inv_instances

end CRIS
