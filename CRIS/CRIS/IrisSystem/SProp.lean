/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.SAT
public import CRIS.IrisSystem.IProp
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.BaseLogic.UPred
public import CRIS.IrisSystem.BaseLogic.Bi
public import CRIS.IrisCompat.Algebra.CMRA
public import Iris.BI
public import Iris.BI.BigOp
public import Iris.BI.Updates
public import Iris.BI.Plainly
public import CRIS.IrisCompat.Std.Fin
public import CRIS.IrisCompat.Std.GMap
public import CRIS.IrisCompat.Std.Mapset
public import CRIS.IrisCompat.Std.GMultiset
public meta import Iris.Std.RocqPorting

@[expose] public section

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std

/-! # Stratified syntactic propositions (CRIS port)

Lean port of `theories/iris_system/sProp.v`.

The original Coq file builds a "level-stratified syntactic propositions"
(SProp) layer on top of the `SAT`/`GAT` infrastructure.  The basic idea
is to separate **syntactic** propositions `GTerm.t n` (at level `n`) from
their **semantic** interpretation `⟦ p ⟧ : PROP` (in some BI), so that
"impredicative-looking" invariants can be carried at level `n+1` even
though their bodies live at level `n` — providing the impredicative
self-reference ordinarily achieved by step indexing.

The contents are:

* `SLRed n f P` — the typeclass connecting a syntactic term `f : GTerm.t n`
  to its semantic value `P : PROP`.
* `ST` — types that can appear inside `∀`/`∃` quantifiers in the syntax
  (base, sProp, function, product, sum, list, gmap, qp_gmap, meta).
* `SPropBi` — syntax+semantics of the BI fragment.
* `SPropBiPlainly` — the plainly modality.
* `SPropBiBUpd` — the basic update modality.
* `SPropiProp` — `iProp Σ`-specific atoms `own` and the `o=>` (own) update.
* `HRA`/`subHG` — small RA collections used by the syntactic `own`.
* `SL` — synG/semG bundles that combine all the above.
-/

/-! ## SLRed: connecting syntax to semantics -/

/-- `SLRed n f P` says the syntactic term `f : GTerm.t α n` reduces to the
semantic proposition `P : PROP`, i.e. `⟦ f ⟧ ⊣⊢ P`. -/
@[rocq_alias SLRed]
class SLRed {α : GAT.t} {PROP : Type _} [BI PROP] [β : GATIntp.t PROP α]
    (n : level) (f : GTerm.t α n) (P : PROP) : Prop where
  sl_red : (GTermSem.t (β := β) n f : PROP) ⊣⊢ P

/-- Accessor for `SLRed.sl_red`. -/
@[rocq_alias sl_red]
theorem sl_red {α : GAT.t} {PROP : Type _} [BI PROP] [β : GATIntp.t PROP α]
    {n : level} (f : GTerm.t α n) (P : PROP) [h : SLRed n f P] :
    (GTermSem.t (β := β) n f : PROP) ⊣⊢ P :=
  h.sl_red

/-- High-cost fallback trivial instance: `SLRed n f ⟦f, n⟧`. -/
@[rocq_alias sl_red_base]
instance sl_red_base {α : GAT.t} {PROP : Type _}
    [BI PROP] [β : GATIntp.t PROP α] (n : level) (f : GTerm.t α n) :
    SLRed n f (GTermSem.t (β := β) n f) where
  sl_red := .rfl

/-- Lifting commutes with reduction. -/
@[rocq_alias lift_red]
instance lift_red {α : GAT.t} {PROP : Type _} [BI PROP] [β : GATIntp.t PROP α]
    (n : level) (p : GTerm.t α n) (P : PROP) [SLRed n p P] :
    SLRed (n + 1) (⤉ p) P where
  sl_red := by
    have h : (GTermSem.t (β := β) (n + 1) (⤉ p) : PROP) = GTermSem.t (β := β) n p :=
      SATRed.lift n p
    rw [h]
    exact sl_red p P

/-- Lifting reduces to its inner syntax's semantics. -/
@[rocq_alias lift_red_base]
theorem lift_red_base {α : GAT.t} {PROP : Type _} [BI PROP] [β : GATIntp.t PROP α]
    (n : level) (p : GTerm.t α n) :
    (GTermSem.t (β := β) (n + 1) (⤉ p) : PROP) ⊣⊢ GTermSem.t (β := β) n p := by
  have h : (GTermSem.t (β := β) (n + 1) (⤉ p) : PROP) = GTermSem.t (β := β) n p :=
    SATRed.lift n p
  rw [h]
  exact ⟨.rfl, .rfl⟩

/-! ## TypG: a placeholder for the level-0 type-of-types -/

namespace TypG
  /-- `TypG.t` is the GAT for "types appearing in quantifiers".  Universe
  polymorphic since Coq's `Type` is implicitly polymorphic; the `.{u}`
  parameter lets `TypG.t` accommodate larger types like `ST.type.{u}`
  (which lives at `Type (u+1)` because of `baseT (t : Type u)`). -/
  class t extends GAT.t
end TypG

/-! ## ST — Types for Separation Logic -/

namespace ST

/-- The type of "ST types": types that may appear inside `∀`/`∃` in the
SL syntax.  The parameter `u` is the universe of payload types carried by
`baseT`; consequently the syntax itself lives one level higher, in
`Type (u+1)`, and gives a `SAT.t.{u+1}` below. -/
@[rocq_alias ST.type]
inductive type.{u} : Type (u+1)
  | baseT (t : Type u) : type
  | sPropT : type
  | funT : type → type → type
  | prodT : type → type → type
  | sumT : type → type → type
  | listT : type → type
  | gmapT : type → type
  | qp_gmapT : type → type
  | metaT : type

/-- Interpret an ST type into a Lean type.

The signature `type.{u} → Type (u+1) → Type (u+1)` matches
`SAT.t.{u+1}.arity`.  Payload types from `baseT` are lifted from `Type u`
into the syntax universe `Type (u+1)`. -/
@[rocq_alias ST.interp]
def interp.{u} (sProp : Type (u+1)) : type.{u} → Type (u+1)
  | .baseT b      => ULift.{u+1, u} b
  | .sPropT       => sProp
  | .funT t1 t2   => interp sProp t1 → interp sProp t2
  | .prodT t1 t2  => interp sProp t1 × interp sProp t2
  | .sumT t1 t2   => interp sProp t1 ⊕ interp sProp t2
  | .listT t1     => List (interp sProp t1)
  | .gmapT t1     => Iris.Std.GMap Pos (interp sProp t1)
  | .qp_gmapT t1  => Iris.Std.GMap Pos (interp sProp t1)
  | .metaT        => Type u

/-- The SAT-instance for ST.  `ST.t.{u}` stores `Type u` payloads and lives
at `SAT.t.{u+1}`. -/
@[rocq_alias ST.t]
instance t.{u} : SAT.t.{u+1} where
  ops := type.{u}
  arity op sProp := interp sProp op

end ST

/-! ### Notations for ST types -/

/-- Notation for `ST.baseT` (a Lean type as an ST.type). -/
scoped notation "⇣ " T => ST.type.baseT T
/-- Notation for `ST.sPropT`. -/
scoped notation "𝛷" => ST.type.sPropT
/-- Function type. -/
scoped infixr:60 " ->S " => ST.type.funT
/-- Product. -/
scoped infixr:65 " *S " => ST.type.prodT
/-- Sum. -/
scoped infixr:64 " +S " => ST.type.sumT

/-! ## STτ: stratified type families -/

namespace STτ

/-- `STτ.t τ` says `ST.t` is included in the GAT `τ`.  In the Coq fork
this is `Class t (τ : TypG.t) := { #[global] inG :: @GAT.inG ST.t τ }`.
With universe-polymorphic SAT/GAT (now mirroring Coq's implicit `Type`
polymorphism), we can express this directly. -/
@[rocq_alias STτ.t]
class t.{u} (τ : TypG.t.{u+1}) : Type (u+1) where
  inG : GAT.inG ST.t.{u} τ.tot

attribute [instance] STτ.t.inG
attribute [reducible] STτ.t.inG

end STτ

/-! ## SPropBi: BI fragment of the syntactic propositions -/

namespace SPropBi

/-- The operations of the BI fragment.  Universe-polymorphic at `u`,
matching the universe of the underlying `TypG.t.{u}`. -/
inductive ops.{u} (τ : TypG.t.{u}) : Type u
  | _emp
  | _pure (P : Prop)
  | _and
  | _or
  | _impl
  | _forall (i : Nat) (ty : (τ.__GATOM i).ops)
  | _exist (i : Nat) (ty : (τ.__GATOM i).ops)
  | _sep
  | _wand
  | _persistently

/-- The arities of the BI operations.  Constants (`Fin n`) are universe-
lifted via `ULift` to fit into `Type u`. -/
def arity.{u} {τ : TypG.t.{u}} (s : ops τ) (Prev : Type u) : Type u :=
  match s with
  | ops._emp           => ULift.{u} (Fin 0)
  | ops._pure _        => ULift.{u} (Fin 0)
  | ops._and           => ULift.{u} (Fin 2)
  | ops._or            => ULift.{u} (Fin 2)
  | ops._impl          => ULift.{u} (Fin 2)
  | ops._forall i ty   => (τ.__GATOM i).arity ty Prev
  | ops._exist  i ty   => (τ.__GATOM i).arity ty Prev
  | ops._sep           => ULift.{u} (Fin 2)
  | ops._wand          => ULift.{u} (Fin 2)
  | ops._persistently  => ULift.{u} (Fin 1)

/-- The SAT for the BI fragment. -/
@[rocq_alias SPropBi.syntax]
abbrev sat.{u} (τ : TypG.t.{u}) : SAT.t.{u} where
  ops := ops τ
  arity := arity

variable {τ : TypG.t.{u}}
variable {α : GAT.t.{u}} (PROP : Type v) [BI PROP]

/-- The semantic interpretation for the BI fragment. -/
@[rocq_alias SPropBi.interp_aux]
def interpAux (n : level) (s : (sat τ).ops) :
    ((sat τ).arity s (GTerm.t_prev α n) → GTerm.t α n) →
    ((sat τ).arity s (GTerm.t_prev α n) → PROP) →
    PROP :=
  match s with
  | ops._emp           => fun _ _   => BIBase.emp
  | ops._pure P        => fun _ _   => BIBase.pure P
  | ops._and           => fun _ sem => BIBase.and (sem ⟨0⟩) (sem ⟨1⟩)
  | ops._or            => fun _ sem => BIBase.or  (sem ⟨0⟩) (sem ⟨1⟩)
  | ops._impl          => fun _ sem => BIBase.imp (sem ⟨0⟩) (sem ⟨1⟩)
  | ops._forall _ _    => fun _ sem => BIBase.forall sem
  | ops._exist  _ _    => fun _ sem => BIBase.exists sem
  | ops._sep           => fun _ sem => BIBase.sep  (sem ⟨0⟩) (sem ⟨1⟩)
  | ops._wand          => fun _ sem => BIBase.wand (sem ⟨0⟩) (sem ⟨1⟩)
  | ops._persistently  => fun _ sem => BIBase.persistently (sem ⟨0⟩)

/-- The interpretation typeclass instance. -/
@[reducible, rocq_alias SPropBi.interp]
instance interp : SATIntp.t PROP α (sat τ) where
  sem := interpAux PROP

end SPropBi

namespace SPropBi

/-- The "syntactic" ghost class for `SPropBi`. -/
@[rocq_alias SPropBi.synG]
class synG.{u} (τ : TypG.t.{u}) (α : GAT.t.{u}) : Type u where
  synG_inG : GAT.inG (sat τ) α

attribute [instance] synG.synG_inG
attribute [reducible] synG.synG_inG

/-- The "semantic" ghost class for `SPropBi`. -/
@[rocq_alias SPropBi.semG]
class semG.{u, v} (τ : TypG.t.{u}) (α : GAT.t.{u}) [synG τ α]
    (PROP : Type v) [BI PROP] (β : GATIntp.t PROP α) : Prop where
  semG_inG : GATIntp.inG PROP (sat τ) α (interp PROP) β

attribute [instance] semG.semG_inG

/-! ### Smart constructors

Each `syn_*` has explicit `{τ : TypG.t}` and `[synG τ α]` so that callers
can pass them by name (`(τ := τ)`). The `(fun (i : Fin 2) => ...)` type
ascriptions force the elaborator to use `Fin 2` directly instead of the
unfolded `(sat τ).arity ops._X _`. -/

@[rocq_alias syn_emp]
def syn_emp {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α] {n : level} : GTerm.t α n :=
  GTerm.cur (A := sat τ) ops._emp (fun e => e.down.elim0)

@[rocq_alias syn_pure]
def syn_pure {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α] {n : level} (P : Prop) :
    GTerm.t α n :=
  GTerm.cur (A := sat τ) (ops._pure P) (fun e => e.down.elim0)

@[rocq_alias syn_and]
def syn_and {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α] {n : level}
    (p₁ p₂ : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat τ) ops._and
    (fun (i : ULift (Fin 2)) => match i.down with | 0 => p₁ | 1 => p₂)

@[rocq_alias syn_or]
def syn_or {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α] {n : level}
    (p₁ p₂ : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat τ) ops._or
    (fun (i : ULift (Fin 2)) => match i.down with | 0 => p₁ | 1 => p₂)

@[rocq_alias syn_impl]
def syn_impl {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α] {n : level}
    (p₁ p₂ : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat τ) ops._impl
    (fun (i : ULift (Fin 2)) => match i.down with | 0 => p₁ | 1 => p₂)

@[rocq_alias syn_forall]
def syn_forall {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α]
    {T : SAT.t.{u}} [INT : GAT.inG T τ.tot]
    {n : level} (ty : T.ops) (p : T.arity ty (GTerm.t_prev α n) → GTerm.t α n) :
    GTerm.t α n := by
  obtain ⟨i, hi⟩ := INT
  cases hi
  exact GTerm.cur (A := sat τ) (ops._forall i ty) p

@[rocq_alias syn_exist]
def syn_exist {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α]
    {T : SAT.t.{u}} [INT : GAT.inG T τ.tot]
    {n : level} (ty : T.ops) (p : T.arity ty (GTerm.t_prev α n) → GTerm.t α n) :
    GTerm.t α n := by
  obtain ⟨i, hi⟩ := INT
  cases hi
  exact GTerm.cur (A := sat τ) (ops._exist i ty) p

@[rocq_alias syn_sep]
def syn_sep {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α] {n : level}
    (p₁ p₂ : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat τ) ops._sep
    (fun (i : ULift (Fin 2)) => match i.down with | 0 => p₁ | 1 => p₂)

@[rocq_alias syn_wand]
def syn_wand {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α] {n : level}
    (p₁ p₂ : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat τ) ops._wand
    (fun (i : ULift (Fin 2)) => match i.down with | 0 => p₁ | 1 => p₂)

@[rocq_alias syn_persistently]
def syn_persistently {τ : TypG.t.{u}} {α : GAT.t.{u}} [synG τ α] {n : level}
    (p : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat τ) ops._persistently (fun _ => p)

/-! ### Derived forms

These take explicit `{τ : TypG.t}` and `[synG τ α]` so that Lean can elaborate
the body (which uses `syn_and`/`syn_sep`/etc., all needing `[synG τ α]`).  -/

@[rocq_alias syn_affinely]
def syn_affinely {τ : TypG.t} {α : GAT.t} [synG τ α] {n : level}
    (p : GTerm.t α n) : GTerm.t α n :=
  syn_and (τ := τ) (syn_emp (τ := τ)) p

/-- Big-list separating conjunction. -/
@[rocq_alias syn_big_sepL]
def syn_big_sepL {τ : TypG.t} {α : GAT.t} [synG τ α] {n : level} {A : Type _}
    (f : Nat → A → GTerm.t α n) : List A → GTerm.t α n
  | []      => syn_emp (τ := τ)
  | x :: xs =>
    syn_sep (τ := τ) (f 0 x) (syn_big_sepL (τ := τ) (fun n a => f (n + 1) a) xs)

/-- Big-map separating conjunction (over `gmap K`). -/
@[rocq_alias syn_big_sepM]
def syn_big_sepM {τ : TypG.t} {α : GAT.t} [synG τ α] {n : level}
    {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] {A : Type _}
    (f : K → A → GTerm.t α n) (m : Iris.Std.GMap K A) : GTerm.t α n :=
  syn_big_sepL (τ := τ) (fun _ p => f p.1 p.2) (m.toList)

/-- Big-set separating conjunction. -/
@[rocq_alias syn_big_sepS]
def syn_big_sepS {τ : TypG.t} {α : GAT.t} [synG τ α] {n : level}
    {A : Type} [Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A]
    (f : A → GTerm.t α n) (X : Iris.Std.GSet A) : GTerm.t α n :=
  syn_big_sepL (τ := τ) (fun _ a => f a) (X.foldr List.cons [])

/-- Big-multiset separating conjunction. -/
@[rocq_alias syn_big_sepMS]
def syn_big_sepMS {τ : TypG.t} {α : GAT.t} [synG τ α] {n : level}
    {A : Type} [Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A]
    (f : A → GTerm.t α n) (X : Iris.Std.GMultiset A) : GTerm.t α n :=
  syn_big_sepL (τ := τ) (fun _ a => f a) (Iris.Std.GMultiset.elements X)

/-- Big-list2 separating conjunction. -/
@[rocq_alias syn_big_sepL2]
def syn_big_sepL2 {τ : TypG.t} {α : GAT.t} [synG τ α] {n : level} {A B : Type _}
    (f : Nat → A → B → GTerm.t α n) (l1 : List A) (l2 : List B) :
    GTerm.t α n :=
  match l1, l2 with
  | [],      []      => syn_emp (τ := τ)
  | x :: xs, y :: ys =>
    syn_sep (τ := τ) (f 0 x y)
      (syn_big_sepL2 (τ := τ) (fun n a b => f (n + 1) a b) xs ys)
  | _,       _       => syn_pure (τ := τ) False

/-- Big-map2 separating conjunction. -/
@[rocq_alias syn_big_sepM2]
def syn_big_sepM2 {τ : TypG.t} {α : GAT.t} [synG τ α] {n : level}
    {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] {A B : Type}
    (f : K → A → B → GTerm.t α n)
    (m1 : Iris.Std.GMap K A) (m2 : Iris.Std.GMap K B) : GTerm.t α n :=
  syn_and (τ := τ) (syn_pure (τ := τ) (PartialMap.dom m1 = PartialMap.dom m2))
    (syn_big_sepM (τ := τ) (fun k xy => f k xy.1 xy.2) (PartialMap.zip m1 m2))

-- TODO: Coq's `SPropBi.notations` and `SPropBi.notations_derived` (sProp.v
-- lines 252–271, 303–327) provide `SAT_scope` notations for the BI fragment:
-- `emp`, `⌜P⌝`, `∧`, `∨`, `→`, `∀`, `∃`, `∗`, `-∗`, `<pers>`, `<affine>`,
-- `□`, and the big-op notations `[∗ list] k↦x ∈ l, P`, `[∗ map] ...`,
-- `[∗ set] ...`, `[∗ mset] ...`, `[∗ list] k ↦ x1;x2 ∈ l1;l2 , P`, etc.
-- In the Lean port the `iprop(...)` macro (`Iris.BI.Notation`) and the
-- big-op delaborators (`Iris.BI.BigOp`) already provide all of these
-- notations for the *semantic* BI side.  For the *syntactic* `GTerm.t`
-- side, separate notations would conflict with these and with the Iris BI
-- `iprop` quotation, so a dedicated quotation/scope (the analogue of
-- Coq's `SAT_scope` / `%SAT`) would be needed before re-introducing them.
-- This is left as future work.

end SPropBi

/-! ### Reduction instances for `SPropBi` -/

namespace SPropBi

variable {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
variable [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]

@[rocq_alias empty_red]
instance empty_red (n : level) :
    SLRed n (syn_emp (α := α) (τ := τ) (n := n)) (BIBase.emp : PROP) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_emp (α := α) (τ := τ) (n := n)) : PROP) ⊣⊢
         BIBase.emp
    unfold syn_emp
    rw [SATRed.cur (β := β) (B := interp PROP) n ops._emp _]
    exact .rfl

@[rocq_alias pure_red]
instance pure_red (n : level) (P : Prop) :
    SLRed n (syn_pure (α := α) (τ := τ) (n := n) P) (BIBase.pure P : PROP) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_pure (α := α) (τ := τ) (n := n) P) : PROP) ⊣⊢
         BIBase.pure P
    unfold syn_pure
    rw [SATRed.cur (β := β) (B := interp PROP) n (ops._pure P) _]
    exact .rfl

/-- A helper that turns a `GTerm.cur op (fun ...)` whose `op` is one of
the `SPropBi.ops` into the corresponding `BIBase` operation, by combining
`SATRed.cur` with the definitional unfolding of `interp PROP`. -/
private theorem cur_red {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    (n : level) (op : (sat τ).ops)
    (args : (sat τ).arity op (GTerm.t_prev α n) → GTerm.t α n) :
    GTermSem.t (β := β) n (GTerm.cur (A := sat τ) op args) =
      interpAux PROP n op args (fun x => GTermSem.t (β := β) n (args x)) := by
  rw [SATRed.cur (β := β) (B := interp PROP) n op _]
  rfl

@[rocq_alias and_red]
instance and_red (n : level) (p q : GTerm.t α n) (P Q : PROP)
    [SLRed n p P] [SLRed n q Q] :
    SLRed n (syn_and (τ := τ) p q) (BIBase.and P Q) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_and (τ := τ) p q) : PROP) ⊣⊢ BIBase.and P Q
    unfold syn_and
    erw [cur_red PROP n ops._and _]
    show BIBase.and (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
         BIBase.and P Q
    refine ⟨?_, ?_⟩
    · exact BI.and_intro
        ((BI.and_elim_l).trans (sl_red p P).mp)
        ((BI.and_elim_r).trans (sl_red q Q).mp)
    · exact BI.and_intro
        ((BI.and_elim_l).trans (sl_red p P).mpr)
        ((BI.and_elim_r).trans (sl_red q Q).mpr)

@[rocq_alias or_red]
instance or_red (n : level) (p q : GTerm.t α n) (P Q : PROP)
    [SLRed n p P] [SLRed n q Q] :
    SLRed n (syn_or (τ := τ) p q) (BIBase.or P Q) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_or (τ := τ) p q) : PROP) ⊣⊢ BIBase.or P Q
    unfold syn_or
    erw [cur_red PROP n ops._or _]
    show BIBase.or (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
         BIBase.or P Q
    refine ⟨?_, ?_⟩
    · exact BI.or_elim
        ((sl_red p P).mp.trans BI.or_intro_l)
        ((sl_red q Q).mp.trans BI.or_intro_r)
    · exact BI.or_elim
        ((sl_red p P).mpr.trans BI.or_intro_l)
        ((sl_red q Q).mpr.trans BI.or_intro_r)

@[rocq_alias impl_red]
instance impl_red (n : level) (p q : GTerm.t α n) (P Q : PROP)
    [SLRed n p P] [SLRed n q Q] :
    SLRed n (syn_impl (τ := τ) p q) (BIBase.imp P Q) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_impl (τ := τ) p q) : PROP) ⊣⊢ BIBase.imp P Q
    unfold syn_impl
    erw [cur_red PROP n ops._impl _]
    show BIBase.imp (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
         BIBase.imp P Q
    constructor
    · apply BI.imp_intro
      exact ((BI.and_mono BIBase.Entails.rfl (sl_red p P).mpr).trans
              BI.imp_elim_left).trans (sl_red q Q).mp
    · apply BI.imp_intro
      exact ((BI.and_mono BIBase.Entails.rfl (sl_red p P).mp).trans
              BI.imp_elim_left).trans (sl_red q Q).mpr

@[rocq_alias sep_red]
instance sep_red (n : level) (p q : GTerm.t α n) (P Q : PROP)
    [SLRed n p P] [SLRed n q Q] :
    SLRed n (syn_sep (τ := τ) p q) (BIBase.sep P Q) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_sep (τ := τ) p q) : PROP) ⊣⊢ BIBase.sep P Q
    unfold syn_sep
    erw [cur_red PROP n ops._sep _]
    show BIBase.sep (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
         BIBase.sep P Q
    refine ⟨BI.sep_mono (sl_red p P).mp (sl_red q Q).mp,
            BI.sep_mono (sl_red p P).mpr (sl_red q Q).mpr⟩

@[rocq_alias wand_red]
instance wand_red (n : level) (p q : GTerm.t α n) (P Q : PROP)
    [SLRed n p P] [SLRed n q Q] :
    SLRed n (syn_wand (τ := τ) p q) (BIBase.wand P Q) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_wand (τ := τ) p q) : PROP) ⊣⊢ BIBase.wand P Q
    unfold syn_wand
    erw [cur_red PROP n ops._wand _]
    show BIBase.wand (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
         BIBase.wand P Q
    refine ⟨BI.wand_mono (sl_red p P).mpr (sl_red q Q).mp,
            BI.wand_mono (sl_red p P).mp (sl_red q Q).mpr⟩

@[rocq_alias persistently_red]
instance persistently_red (n : level) (p : GTerm.t α n) (P : PROP)
    [SLRed n p P] :
    SLRed n (syn_persistently (τ := τ) p) (BIBase.persistently P) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_persistently (τ := τ) p) : PROP) ⊣⊢
         BIBase.persistently P
    unfold syn_persistently
    rw [cur_red PROP n ops._persistently _]
    show BIBase.persistently (GTermSem.t (β := β) n p) ⊣⊢
         BIBase.persistently P
    refine ⟨BI.persistently_mono (sl_red p P).mp, BI.persistently_mono (sl_red p P).mpr⟩

@[rocq_alias affinely_red]
instance affinely_red (n : level) (p : GTerm.t α n) (P : PROP)
    [SLRed n p P] :
    SLRed n (syn_affinely (τ := τ) p) (BI.affinely P) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_affinely (τ := τ) p) : PROP) ⊣⊢ BI.affinely P
    unfold syn_affinely BI.affinely
    show (GTermSem.t (β := β) n (syn_and (τ := τ) (syn_emp (α := α) (τ := τ) (n := n)) p) :
            PROP) ⊣⊢ BIBase.and BIBase.emp P
    have hAnd : SLRed n (syn_and (τ := τ) (syn_emp (α := α) (τ := τ) (n := n)) p)
                       (BIBase.and (BIBase.emp : PROP) P) :=
      and_red (PROP := PROP) (β := β) n
        (syn_emp (α := α) (τ := τ) (n := n)) p BIBase.emp P
    exact hAnd.sl_red

@[rocq_alias forall_red]
instance forall_red {T : SAT.t} [INT : GAT.inG T τ.tot] (n : level) (ty : T.ops)
    (p : T.arity ty (GTerm.t_prev α n) → GTerm.t α n)
    (f : T.arity ty (GTerm.t_prev α n) → PROP)
    [hf : ∀ z, SLRed n (p z) (f z)] :
    SLRed n (syn_forall (τ := τ) (T := T) ty p) (BIBase.forall f) where
  sl_red := by
    obtain ⟨i, hi⟩ := INT
    cases hi
    show (GTermSem.t (β := β) n (GTerm.cur (A := sat τ) (ops._forall i ty) p) : PROP) ⊣⊢
         BIBase.forall f
    erw [SATRed.cur (β := β) (B := interp PROP) n (ops._forall i ty) _]
    show BIBase.forall (fun z => GTermSem.t (β := β) n (p z)) ⊣⊢ BIBase.forall f
    refine ⟨BI.forall_mono (fun z => (hf z).sl_red.mp),
            BI.forall_mono (fun z => (hf z).sl_red.mpr)⟩

@[rocq_alias exist_red]
instance exist_red {T : SAT.t} [INT : GAT.inG T τ.tot] (n : level) (ty : T.ops)
    (p : T.arity ty (GTerm.t_prev α n) → GTerm.t α n)
    (f : T.arity ty (GTerm.t_prev α n) → PROP)
    [hf : ∀ z, SLRed n (p z) (f z)] :
    SLRed n (syn_exist (τ := τ) (T := T) ty p) (BIBase.exists f) where
  sl_red := by
    obtain ⟨i, hi⟩ := INT
    cases hi
    show (GTermSem.t (β := β) n (GTerm.cur (A := sat τ) (ops._exist i ty) p) : PROP) ⊣⊢
         BIBase.exists f
    erw [SATRed.cur (β := β) (B := interp PROP) n (ops._exist i ty) _]
    show BIBase.exists (fun z => GTermSem.t (β := β) n (p z)) ⊣⊢ BIBase.exists f
    refine ⟨BI.exists_mono (fun z => (hf z).sl_red.mp),
            BI.exists_mono (fun z => (hf z).sl_red.mpr)⟩

/-! ### `forall_red_ST` / `exist_red_ST` — ST-specialized reductions

These are convenience instances for the case where the quantifier ranges
over an `ST.type`.  They forward to `forall_red` / `exist_red` with
`T := ST.t` and `INT := STτ.t.inG` provided by the `STτ.t τ` premise
(which now carries a real `GAT.inG ST.t τ` since the universe-polymorphic
SAT layer admits ST as a SAT.{1} instance).  Mirrors Coq sProp.v
lines 396–404. -/

@[rocq_alias forall_red_ST]
instance forall_red_ST {τ' : TypG.t.{u+1}} {α' : GAT.t.{u+1}}
    [synG τ' α'] [STτ.t.{u} τ']
    {PROP' : Type v} [BI PROP'] [β' : GATIntp.t PROP' α'] [semG τ' α' PROP' β']
    (n : level) {A : ST.type.{u}}
    (p : (ST.t : SAT.t.{u+1}).arity A (GTerm.t_prev α' n) → GTerm.t α' n)
    (f : (ST.t : SAT.t.{u+1}).arity A (GTerm.t_prev α' n) → PROP')
    [hf : ∀ z, SLRed n (p z) (f z)] :
    SLRed n (syn_forall (τ := τ') (T := (ST.t : SAT.t.{u+1})) A p)
      (BIBase.forall f) :=
  forall_red (τ := τ') (PROP := PROP') (β := β') (T := (ST.t : SAT.t.{u+1}))
    n A p f

@[rocq_alias exist_red_ST]
instance exist_red_ST {τ' : TypG.t.{u+1}} {α' : GAT.t.{u+1}}
    [synG τ' α'] [STτ.t.{u} τ']
    {PROP' : Type v} [BI PROP'] [β' : GATIntp.t PROP' α'] [semG τ' α' PROP' β']
    (n : level) {A : ST.type.{u}}
    (p : (ST.t : SAT.t.{u+1}).arity A (GTerm.t_prev α' n) → GTerm.t α' n)
    (f : (ST.t : SAT.t.{u+1}).arity A (GTerm.t_prev α' n) → PROP')
    [hf : ∀ z, SLRed n (p z) (f z)] :
    SLRed n (syn_exist (τ := τ') (T := (ST.t : SAT.t.{u+1})) A p)
      (BIBase.exists f) :=
  exist_red (τ := τ') (PROP := PROP') (β := β') (T := (ST.t : SAT.t.{u+1}))
    n A p f

/-- `□ p` reduces to `□ P` whenever `p` reduces to `P`.  Since `□ P =
<affine> <pers> P` definitionally, this follows from `affinely_red` and
`persistently_red`. -/
@[rocq_alias intuitionistically_red]
instance intuitionistically_red (n : level) (p : GTerm.t α n) (P : PROP)
    [SLRed n p P] :
    SLRed n (syn_affinely (τ := τ) (syn_persistently (τ := τ) p))
           (BI.intuitionistically P) where
  sl_red := by
    show (GTermSem.t (β := β) n
            (syn_affinely (τ := τ) (syn_persistently (τ := τ) p)) : PROP) ⊣⊢
         BI.intuitionistically P
    unfold BI.intuitionistically
    have hPers : SLRed n (syn_persistently (τ := τ) p) (BIBase.persistently P) :=
      persistently_red (PROP := PROP) (β := β) n p P
    exact (affinely_red (PROP := PROP) (β := β) n
              (syn_persistently (τ := τ) p) (BIBase.persistently P)).sl_red

/-- `[∗ list] k↦x ∈ l, f k x` reduces to `[∗ list] k↦x ∈ l, P k x`
whenever each `f k x` reduces to `P k x`.  Proved by induction on `l`. -/
@[rocq_alias sepL_red]
instance sepL_red {A : Type _} (n : level) (l : List A)
    (f : Nat → A → GTerm.t α n) (P : Nat → A → PROP)
    [hf : ∀ k x, SLRed n (f k x) (P k x)] :
    SLRed n (syn_big_sepL (τ := τ) f l)
           (Iris.BI.bigSepL P l) := by
  induction l generalizing f P with
  | nil =>
    refine ⟨?_⟩
    show (GTermSem.t (β := β) n (syn_big_sepL (τ := τ) f []) : PROP) ⊣⊢
         Iris.BI.bigSepL P []
    unfold syn_big_sepL Iris.BI.bigSepL Iris.Algebra.bigOpL
    exact (empty_red (PROP := PROP) (β := β) n).sl_red
  | cons x xs ih =>
    refine ⟨?_⟩
    show (GTermSem.t (β := β) n (syn_big_sepL (τ := τ) f (x :: xs)) : PROP) ⊣⊢
         Iris.BI.bigSepL P (x :: xs)
    unfold syn_big_sepL Iris.BI.bigSepL Iris.Algebra.bigOpL
    have hHfShift : ∀ k x, SLRed n (f (k + 1) x) (P (k + 1) x) := fun k x => hf (k + 1) x
    have hTail : SLRed n (syn_big_sepL (τ := τ) (fun n a => f (n + 1) a) xs)
                        (Iris.BI.bigSepL (fun n a => P (n + 1) a) xs) :=
      @ih (fun n a => f (n + 1) a) (fun n a => P (n + 1) a) hHfShift
    have hHead : SLRed n (f 0 x) (P 0 x) := hf 0 x
    -- Now use sep_red on `f 0 x` and the recursive part.
    exact (sep_red (PROP := PROP) (β := β) n
              (f 0 x)
              (syn_big_sepL (τ := τ) (fun n a => f (n + 1) a) xs)
              (P 0 x)
              (Iris.BI.bigSepL (fun n a => P (n + 1) a) xs)).sl_red

/-- `[∗ map] k↦x ∈ m, f k x` reduces to `[∗ map] k↦x ∈ m, P k x`
whenever each `f k x` reduces to `P k x`.  Reduces to `sepL_red` over the
underlying `toList` of the map. -/
@[rocq_alias sepM_red]
instance sepM_red {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] {A : Type _}
    (n : level) (m : Iris.Std.GMap K A)
    (f : K → A → GTerm.t α n) (P : K → A → PROP)
    [hf : ∀ k x, SLRed n (f k x) (P k x)] :
    SLRed n (syn_big_sepM (τ := τ) f m)
           (Iris.BI.bigSepM P m) := by
  -- syn_big_sepM unfolds to syn_big_sepL over m.toList; same for bigSepM.
  show SLRed n (syn_big_sepL (τ := τ) (fun _ p => f p.1 p.2) (m.toList))
              (Iris.BI.bigSepL (fun _ p => P p.1 p.2) (m.toList))
  haveI hShift : ∀ (k : Nat) (p : K × A), SLRed n (f p.1 p.2) (P p.1 p.2) :=
    fun _ p => hf p.1 p.2
  exact sepL_red (PROP := PROP) (β := β) n (m.toList)
    (fun _ p => f p.1 p.2) (fun _ p => P p.1 p.2)

/-- `[∗ set] x ∈ X, f x` reduces to `[∗ set] x ∈ X, P x` whenever each
`f x` reduces to `P x`.  Reduces to `sepL_red` over the underlying foldr
list of the set. -/
@[rocq_alias sepS_red]
instance sepS_red {A : Type} [Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A]
    (n : level) (X : Iris.Std.GSet A)
    (f : A → GTerm.t α n) (P : A → PROP)
    [hf : ∀ a, SLRed n (f a) (P a)] :
    SLRed n (syn_big_sepS (τ := τ) f X)
           (Iris.BI.bigSepL (fun _ a => P a) (X.foldr List.cons [])) := by
  -- syn_big_sepS unfolds to syn_big_sepL over X.foldr List.cons [].
  show SLRed n (syn_big_sepL (τ := τ) (fun _ a => f a) (X.foldr List.cons []))
              (Iris.BI.bigSepL (fun _ a => P a) (X.foldr List.cons []))
  exact sepL_red (PROP := PROP) (β := β) n (X.foldr List.cons [])
    (fun _ a => f a) (fun _ a => P a)

/-- `[∗ mset] x ∈ X, f x` reduces to `[∗ mset] x ∈ X, P x` whenever each
`f x` reduces to `P x`.  Reduces to `sepL_red` over the multiplicity-expanded
list of the multiset. -/
@[rocq_alias sepMS_red]
instance sepMS_red {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (n : level) (X : Iris.Std.GMultiset K)
    (f : K → GTerm.t α n) (P : K → PROP)
    [hf : ∀ a, SLRed n (f a) (P a)] :
    SLRed n (syn_big_sepMS (τ := τ) f X)
           (Iris.BI.bigSepMS P X) := by
  constructor
  exact (sepL_red (PROP := PROP) (β := β) n (Iris.Std.GMultiset.elements X)
    (fun _ a => f a) (fun _ a => P a)).sl_red

/-- `[∗ list] k ↦ x;y ∈ l1;l2, f k x y` reduces to
`[∗ list] k ↦ x;y ∈ l1;l2, P k x y` whenever each `f k x y` reduces to
`P k x y`.  Proved by induction on `l1` and `l2`. -/
@[rocq_alias sepL2_red]
instance sepL2_red {A B : Type _} (n : level) (l1 : List A) (l2 : List B)
    (f : Nat → A → B → GTerm.t α n) (P : Nat → A → B → PROP)
    [hf : ∀ k a b, SLRed n (f k a b) (P k a b)] :
    SLRed n (syn_big_sepL2 (τ := τ) f l1 l2)
           (Iris.BI.bigSepL2 P l1 l2) := by
  induction l1 generalizing f P l2 with
  | nil =>
    cases l2 with
    | nil =>
      refine ⟨?_⟩
      show (GTermSem.t (β := β) n (syn_big_sepL2 (τ := τ) f [] []) : PROP) ⊣⊢
           Iris.BI.bigSepL2 P [] []
      unfold syn_big_sepL2 Iris.BI.bigSepL2
      exact (empty_red (PROP := PROP) (β := β) n).sl_red
    | cons y ys =>
      refine ⟨?_⟩
      show (GTermSem.t (β := β) n (syn_big_sepL2 (τ := τ) f [] (y :: ys)) : PROP) ⊣⊢
           Iris.BI.bigSepL2 P [] (y :: ys)
      unfold syn_big_sepL2 Iris.BI.bigSepL2
      have h : SLRed n (syn_pure (τ := τ) (n := n) False) (BIBase.pure False : PROP) :=
        pure_red (PROP := PROP) (β := β) n False
      exact h.sl_red
  | cons x xs ih =>
    cases l2 with
    | nil =>
      refine ⟨?_⟩
      show (GTermSem.t (β := β) n (syn_big_sepL2 (τ := τ) f (x :: xs) []) : PROP) ⊣⊢
           Iris.BI.bigSepL2 P (x :: xs) []
      unfold syn_big_sepL2 Iris.BI.bigSepL2
      have h : SLRed n (syn_pure (τ := τ) (n := n) False) (BIBase.pure False : PROP) :=
        pure_red (PROP := PROP) (β := β) n False
      exact h.sl_red
    | cons y ys =>
      refine ⟨?_⟩
      show (GTermSem.t (β := β) n (syn_big_sepL2 (τ := τ) f (x :: xs) (y :: ys)) : PROP) ⊣⊢
           Iris.BI.bigSepL2 P (x :: xs) (y :: ys)
      unfold syn_big_sepL2 Iris.BI.bigSepL2
      haveI hHfShift : ∀ k a b, SLRed n (f (k + 1) a b) (P (k + 1) a b) :=
        fun k a b => hf (k + 1) a b
      have hTail : SLRed n
        (syn_big_sepL2 (τ := τ) (fun n a b => f (n + 1) a b) xs ys)
        (Iris.BI.bigSepL2 (fun n a b => P (n + 1) a b) xs ys) :=
        ih (l2 := ys) (f := fun n a b => f (n + 1) a b)
           (P := fun n a b => P (n + 1) a b)
      have hHead : SLRed n (f 0 x y) (P 0 x y) := hf 0 x y
      exact (sep_red (PROP := PROP) (β := β) n
                (f 0 x y)
                (syn_big_sepL2 (τ := τ) (fun n a b => f (n + 1) a b) xs ys)
                (P 0 x y)
                (Iris.BI.bigSepL2 (fun n a b => P (n + 1) a b) xs ys)).sl_red

/-- Binary map separating conjunction reduces pointwise.  This follows the
Rocq proof by unsealing `big_sepM2` and reducing its pure domain equality and
zipped map separator componentwise. -/
@[rocq_alias sepM2_red]
instance sepM2_red {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A B : Type} (n : level)
    (f : K → A → B → GTerm.t α n) (P : K → A → B → PROP)
    (m1 : Iris.Std.GMap K A) (m2 : Iris.Std.GMap K B)
    [hf : ∀ k a b, SLRed n (f k a b) (P k a b)] :
    SLRed n (syn_big_sepM2 (τ := τ) f m1 m2)
      (Iris.BI.bigSepM2 P m1 m2) := by
  unfold Iris.BI.bigSepM2 syn_big_sepM2
  haveI hZip : ∀ (k : K) (xy : A × B),
      SLRed n (f k xy.1 xy.2) (P k xy.1 xy.2) :=
    fun k xy => hf k xy.1 xy.2
  exact and_red (τ := τ) (α := α) (PROP := PROP) (β := β) n
    (syn_pure (τ := τ) (PartialMap.dom m1 = PartialMap.dom m2))
    (syn_big_sepM (τ := τ) (fun k xy => f k xy.1 xy.2) (PartialMap.zip m1 m2))
    (BIBase.pure (PartialMap.dom m1 = PartialMap.dom m2))
    (Iris.BI.bigSepM (fun k xy => P k xy.1 xy.2) (PartialMap.zip m1 m2))

end SPropBi

/-! ### Base-form reduction lemmas (non-instances) for `SPropBi`

These mirror Coq's `*_red_base` lemmas (each saying `⟦ syn_X args, n ⟧ ⊣⊢
BIBase.X (⟦arg₁⟧, ...)`).  We prove them by unfolding the smart constructor
and applying `SATRed.cur`. -/

namespace SPropBi

set_option linter.unusedVariables false in
@[rocq_alias and_red_base]
theorem and_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    (n : level) (p q : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_and (τ := τ) p q) : PROP) ⊣⊢
    BIBase.and (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) := by
  show (GTermSem.t (β := β) n (syn_and (τ := τ) p q) : PROP) ⊣⊢ _
  unfold syn_and
  erw [SATRed.cur (β := β) (B := interp PROP) n ops._and _]
  show BIBase.and (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
       BIBase.and (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q)
  exact ⟨.rfl, .rfl⟩

@[rocq_alias or_red_base]
theorem or_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    (n : level) (p q : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_or (τ := τ) p q) : PROP) ⊣⊢
    BIBase.or (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) := by
  show (GTermSem.t (β := β) n (syn_or (τ := τ) p q) : PROP) ⊣⊢ _
  unfold syn_or
  erw [SATRed.cur (β := β) (B := interp PROP) n ops._or _]
  show BIBase.or (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
       BIBase.or (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q)
  exact ⟨.rfl, .rfl⟩

@[rocq_alias impl_red_base]
theorem impl_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    (n : level) (p q : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_impl (τ := τ) p q) : PROP) ⊣⊢
    BIBase.imp (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) := by
  show (GTermSem.t (β := β) n (syn_impl (τ := τ) p q) : PROP) ⊣⊢ _
  unfold syn_impl
  erw [SATRed.cur (β := β) (B := interp PROP) n ops._impl _]
  show BIBase.imp (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
       BIBase.imp (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q)
  exact ⟨.rfl, .rfl⟩

@[rocq_alias sep_red_base]
theorem sep_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    (n : level) (p q : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_sep (τ := τ) p q) : PROP) ⊣⊢
    BIBase.sep (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) := by
  show (GTermSem.t (β := β) n (syn_sep (τ := τ) p q) : PROP) ⊣⊢ _
  unfold syn_sep
  erw [SATRed.cur (β := β) (B := interp PROP) n ops._sep _]
  show BIBase.sep (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
       BIBase.sep (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q)
  exact ⟨.rfl, .rfl⟩

@[rocq_alias wand_red_base]
theorem wand_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    (n : level) (p q : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_wand (τ := τ) p q) : PROP) ⊣⊢
    BIBase.wand (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) := by
  show (GTermSem.t (β := β) n (syn_wand (τ := τ) p q) : PROP) ⊣⊢ _
  unfold syn_wand
  erw [SATRed.cur (β := β) (B := interp PROP) n ops._wand _]
  show BIBase.wand (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q) ⊣⊢
       BIBase.wand (GTermSem.t (β := β) n p) (GTermSem.t (β := β) n q)
  exact ⟨.rfl, .rfl⟩

@[rocq_alias persistently_red_base]
theorem persistently_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    (n : level) (p : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_persistently (τ := τ) p) : PROP) ⊣⊢
    BIBase.persistently (GTermSem.t (β := β) n p) := by
  show (GTermSem.t (β := β) n (syn_persistently (τ := τ) p) : PROP) ⊣⊢ _
  unfold syn_persistently
  rw [SATRed.cur (β := β) (B := interp PROP) n ops._persistently _]
  show BIBase.persistently (GTermSem.t (β := β) n p) ⊣⊢
       BIBase.persistently (GTermSem.t (β := β) n p)
  exact ⟨.rfl, .rfl⟩

@[rocq_alias affinely_red_base]
theorem affinely_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    (n : level) (p : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_affinely (τ := τ) p) : PROP) ⊣⊢
    BI.affinely (GTermSem.t (β := β) n p) :=
  (affinely_red (PROP := PROP) (β := β) n p
      (GTermSem.t (β := β) n p)).sl_red

@[rocq_alias intuitionistically_red_base]
theorem intuitionistically_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    (n : level) (p : GTerm.t α n) :
    (GTermSem.t (β := β) n
        (syn_affinely (τ := τ) (syn_persistently (τ := τ) p)) : PROP) ⊣⊢
    BI.intuitionistically (GTermSem.t (β := β) n p) :=
  (intuitionistically_red (PROP := PROP) (β := β) n p
      (GTermSem.t (β := β) n p)).sl_red

@[rocq_alias forall_red_base]
theorem forall_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    {T : SAT.t} [INT : GAT.inG T τ.tot]
    (n : level) (ty : T.ops) (p : T.arity ty (GTerm.t_prev α n) → GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_forall (τ := τ) (T := T) ty p) : PROP) ⊣⊢
    BIBase.forall (fun z => GTermSem.t (β := β) n (p z)) := by
  obtain ⟨i, hi⟩ := INT
  cases hi
  show (GTermSem.t (β := β) n (GTerm.cur (A := sat τ) (ops._forall i ty) p) : PROP) ⊣⊢ _
  erw [SATRed.cur (β := β) (B := interp PROP) n (ops._forall i ty) _]
  exact ⟨.rfl, .rfl⟩

@[rocq_alias exist_red_base]
theorem exist_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    {T : SAT.t} [INT : GAT.inG T τ.tot]
    (n : level) (ty : T.ops) (p : T.arity ty (GTerm.t_prev α n) → GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_exist (τ := τ) (T := T) ty p) : PROP) ⊣⊢
    BIBase.exists (fun z => GTermSem.t (β := β) n (p z)) := by
  obtain ⟨i, hi⟩ := INT
  cases hi
  show (GTermSem.t (β := β) n (GTerm.cur (A := sat τ) (ops._exist i ty) p) : PROP) ⊣⊢ _
  erw [SATRed.cur (β := β) (B := interp PROP) n (ops._exist i ty) _]
  exact ⟨.rfl, .rfl⟩

@[rocq_alias sepL_red_base]
theorem sepL_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    {A : Type _} (n : level) (l : List A) (f : Nat → A → GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_big_sepL (τ := τ) f l) : PROP) ⊣⊢
    Iris.BI.bigSepL (fun k x => GTermSem.t (β := β) n (f k x)) l := by
  induction l generalizing f with
  | nil =>
    show (GTermSem.t (β := β) n (syn_big_sepL (τ := τ) f []) : PROP) ⊣⊢ _
    unfold syn_big_sepL Iris.BI.bigSepL Iris.Algebra.bigOpL
    exact (empty_red (PROP := PROP) (β := β) n).sl_red
  | cons x xs ih =>
    show (GTermSem.t (β := β) n (syn_big_sepL (τ := τ) f (x :: xs)) : PROP) ⊣⊢ _
    unfold syn_big_sepL Iris.BI.bigSepL Iris.Algebra.bigOpL
    have ihTail := ih (fun n a => f (n + 1) a)
    -- Reduce the head separator and combine with the IH on the tail.
    have hSep : (GTermSem.t (β := β) n
                  (syn_sep (τ := τ) (f 0 x)
                    (syn_big_sepL (τ := τ) (fun n a => f (n + 1) a) xs)) : PROP) ⊣⊢
                BIBase.sep (GTermSem.t (β := β) n (f 0 x))
                  (GTermSem.t (β := β) n
                    (syn_big_sepL (τ := τ) (fun n a => f (n + 1) a) xs)) :=
      sep_red_base (τ := τ) (α := α) PROP n
        (f 0 x) (syn_big_sepL (τ := τ) (fun n a => f (n + 1) a) xs)
    refine hSep.trans ?_
    refine ⟨?_, ?_⟩
    · exact BI.sep_mono BIBase.Entails.rfl ihTail.mp
    · exact BI.sep_mono BIBase.Entails.rfl ihTail.mpr

@[rocq_alias sepM_red_base]
theorem sepM_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type _} (n : level) (m : Iris.Std.GMap K A)
    (f : K → A → GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_big_sepM (τ := τ) f m) : PROP) ⊣⊢
    Iris.BI.bigSepM (fun k v => GTermSem.t (β := β) n (f k v)) m := by
  show (GTermSem.t (β := β) n
          (syn_big_sepL (τ := τ) (fun _ p => f p.1 p.2) (m.toList)) : PROP) ⊣⊢ _
  exact sepL_red_base (τ := τ) (α := α) PROP n (m.toList)
    (fun _ p => f p.1 p.2)

@[rocq_alias sepS_red_base]
theorem sepS_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    {A : Type} [Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A]
    (n : level) (X : Iris.Std.GSet A) (f : A → GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_big_sepS (τ := τ) f X) : PROP) ⊣⊢
    Iris.BI.bigSepL (fun _ a => GTermSem.t (β := β) n (f a)) (X.foldr List.cons []) := by
  show (GTermSem.t (β := β) n
          (syn_big_sepL (τ := τ) (fun _ a => f a) (X.foldr List.cons [])) : PROP) ⊣⊢ _
  exact sepL_red_base (τ := τ) (α := α) PROP n (X.foldr List.cons [])
    (fun _ a => f a)

@[rocq_alias sepMS_red_base]
theorem sepMS_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (n : level) (X : Iris.Std.GMultiset K) (f : K → GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_big_sepMS (τ := τ) f X) : PROP) ⊣⊢
    Iris.BI.bigSepMS (fun a => GTermSem.t (β := β) n (f a)) X := by
  exact sepL_red_base (τ := τ) (α := α) PROP n (Iris.Std.GMultiset.elements X)
    (fun _ a => f a)

@[rocq_alias sepL2_red_base]
theorem sepL2_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    {A B : Type _} (n : level) (l1 : List A) (l2 : List B)
    (f : Nat → A → B → GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_big_sepL2 (τ := τ) f l1 l2) : PROP) ⊣⊢
    Iris.BI.bigSepL2 (fun k a b => GTermSem.t (β := β) n (f k a b)) l1 l2 := by
  induction l1 generalizing f l2 with
  | nil =>
    cases l2 with
    | nil =>
      show (GTermSem.t (β := β) n (syn_big_sepL2 (τ := τ) f [] []) : PROP) ⊣⊢ _
      unfold syn_big_sepL2 Iris.BI.bigSepL2
      exact (empty_red (PROP := PROP) (β := β) n).sl_red
    | cons y ys =>
      show (GTermSem.t (β := β) n (syn_big_sepL2 (τ := τ) f [] (y :: ys)) : PROP) ⊣⊢ _
      unfold syn_big_sepL2 Iris.BI.bigSepL2
      have h : SLRed n (syn_pure (τ := τ) (n := n) False) (BIBase.pure False : PROP) :=
        pure_red (PROP := PROP) (β := β) n False
      exact h.sl_red
  | cons x xs ih =>
    cases l2 with
    | nil =>
      show (GTermSem.t (β := β) n (syn_big_sepL2 (τ := τ) f (x :: xs) []) : PROP) ⊣⊢ _
      unfold syn_big_sepL2 Iris.BI.bigSepL2
      have h : SLRed n (syn_pure (τ := τ) (n := n) False) (BIBase.pure False : PROP) :=
        pure_red (PROP := PROP) (β := β) n False
      exact h.sl_red
    | cons y ys =>
      show (GTermSem.t (β := β) n (syn_big_sepL2 (τ := τ) f (x :: xs) (y :: ys)) : PROP) ⊣⊢ _
      unfold syn_big_sepL2 Iris.BI.bigSepL2
      have ihTail := ih (l2 := ys) (fun n a b => f (n + 1) a b)
      have hSep : (GTermSem.t (β := β) n
                    (syn_sep (τ := τ) (f 0 x y)
                      (syn_big_sepL2 (τ := τ) (fun n a b => f (n + 1) a b) xs ys)) : PROP) ⊣⊢
                  BIBase.sep (GTermSem.t (β := β) n (f 0 x y))
                    (GTermSem.t (β := β) n
                      (syn_big_sepL2 (τ := τ) (fun n a b => f (n + 1) a b) xs ys)) :=
        sep_red_base (τ := τ) (α := α) PROP n
          (f 0 x y) (syn_big_sepL2 (τ := τ) (fun n a b => f (n + 1) a b) xs ys)
      refine hSep.trans ?_
      refine ⟨?_, ?_⟩
      · exact BI.sep_mono BIBase.Entails.rfl ihTail.mp
      · exact BI.sep_mono BIBase.Entails.rfl ihTail.mpr

@[rocq_alias sepM2_red_base]
theorem sepM2_red_base {τ : TypG.t} {α : GAT.t} (PROP : Type _) [BI PROP]
    [synG τ α] [β : GATIntp.t PROP α] [semG τ α PROP β]
    {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A B : Type} (n : level) (f : K → A → B → GTerm.t α n)
    (m1 : Iris.Std.GMap K A) (m2 : Iris.Std.GMap K B) :
    (GTermSem.t (β := β) n (syn_big_sepM2 (τ := τ) f m1 m2) : PROP) ⊣⊢
      Iris.BI.bigSepM2
        (fun k a b => GTermSem.t (β := β) n (f k a b)) m1 m2 :=
  (sepM2_red (PROP := PROP) (β := β) n f
    (fun k a b => GTermSem.t (β := β) n (f k a b)) m1 m2).sl_red

-- `Global Opaque` declarations at the end of Rocq's `SPropBi` module.
attribute [irreducible] syn_emp syn_pure syn_and syn_or syn_impl
  syn_forall syn_exist syn_sep syn_wand syn_persistently syn_affinely
  syn_big_sepL syn_big_sepM syn_big_sepS syn_big_sepMS syn_big_sepL2
  syn_big_sepM2

end SPropBi

/-! ## SPropBiPlainly: the plainly modality -/

namespace SPropBiPlainly

inductive ops.{u} : Type u
  | _plainly

def arity.{u} : ops.{u} → Type u → Type u
  | ops._plainly, _ => ULift.{u} (Fin 1)

@[rocq_alias SPropBiPlainly.syntax]
instance sat.{u} : SAT.t.{u} where
  ops := ops
  arity := arity

universe u v

variable {α : GAT.t.{u}} (PROP : Type v) [BI PROP] [BIPlainly PROP]

@[rocq_alias SPropBiPlainly.interp_aux]
def interpAux (n : level) (s : (sat.{u}).ops) :
    ((sat.{u}).arity s (GTerm.t_prev α n) → GTerm.t α n) →
    ((sat.{u}).arity s (GTerm.t_prev α n) → PROP) →
    PROP :=
  match s with
  | ops._plainly => fun _ sem => BIBase.Plainly.plainly (sem ⟨0⟩)

@[reducible, rocq_alias SPropBiPlainly.interp]
instance interp : SATIntp.t PROP α sat where
  sem := interpAux PROP

@[rocq_alias SPropBiPlainly.synG]
class synG (α : GAT.t.{u}) : Type u where
  synG_inG : GAT.inG sat α

attribute [instance] synG.synG_inG
attribute [reducible] synG.synG_inG

@[rocq_alias SPropBiPlainly.semG]
class semG (α : GAT.t.{u}) [synG α]
    (PROP : Type v) [BI PROP] [BIPlainly PROP] (β : GATIntp.t PROP α) : Prop where
  semG_inG : GATIntp.inG PROP sat α (interp PROP) β

attribute [instance] semG.semG_inG

variable [synG α]

@[rocq_alias syn_plainly]
def syn_plainly {n : level} (p : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat) ops._plainly (fun _ => p)

variable [β : GATIntp.t PROP α] [semG α PROP β]

@[rocq_alias plainly_red]
instance plainly_red (n : level) (p : GTerm.t α n) (P : PROP)
    [SLRed n p P] :
    SLRed n (syn_plainly p) (BIBase.Plainly.plainly P) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_plainly p) : PROP) ⊣⊢
         BIBase.Plainly.plainly P
    unfold syn_plainly
    rw [SATRed.cur (β := β) (B := interp PROP) n ops._plainly _]
    show BIBase.Plainly.plainly (GTermSem.t (β := β) n p) ⊣⊢
         BIBase.Plainly.plainly P
    refine ⟨BIPlainly.mono (sl_red p P).mp, BIPlainly.mono (sl_red p P).mpr⟩

@[rocq_alias plainly_red_base]
theorem plainly_red_base (n : level) (p : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_plainly p) : PROP) ⊣⊢
    BIBase.Plainly.plainly (GTermSem.t (β := β) n p) := by
  unfold syn_plainly
  rw [SATRed.cur (β := β) (B := interp PROP) n ops._plainly _]
  exact .rfl

-- `Global Opaque syn_plainly` in the Rocq module.
attribute [irreducible] syn_plainly

-- TODO: Coq's `SPropBiPlainly.notations` (sProp.v line 626) provides
-- `■ P` for `syn_plainly P` in `SAT_scope`.  In the Lean port the `■`
-- notation is already declared in `Iris.BI.BIBase` and bound to
-- `Plainly.plainly` via the `iprop(...)` macro.  Adding a syntactic
-- counterpart would conflict; a dedicated quotation scope is needed.

end SPropBiPlainly

/-! ## SPropBiBUpd: the basic-update modality -/

namespace SPropBiBUpd

inductive ops.{u} : Type u
  | _bupd

def arity.{u} : ops.{u} → Type u → Type u
  | ops._bupd, _ => ULift.{u} (Fin 1)

@[rocq_alias SPropBiBUpd.syntax]
instance sat.{u} : SAT.t.{u} where
  ops := ops
  arity := arity

universe u v

variable {α : GAT.t.{u}} (PROP : Type v) [BI PROP] [BIUpdate PROP]

@[rocq_alias SPropBiBUpd.interp_aux]
def interpAux (n : level) (s : (sat.{u}).ops) :
    ((sat.{u}).arity s (GTerm.t_prev α n) → GTerm.t α n) →
    ((sat.{u}).arity s (GTerm.t_prev α n) → PROP) →
    PROP :=
  match s with
  | ops._bupd => fun _ sem => BUpd.bupd (sem ⟨0⟩)

@[reducible, rocq_alias SPropBiBUpd.interp]
instance interp : SATIntp.t PROP α sat where
  sem := interpAux PROP

@[rocq_alias SPropBiBUpd.synG]
class synG (α : GAT.t.{u}) : Type u where
  synG_inG : GAT.inG sat α

attribute [instance] synG.synG_inG
attribute [reducible] synG.synG_inG

@[rocq_alias SPropBiBUpd.semG]
class semG (α : GAT.t.{u}) [synG α]
    (PROP : Type v) [BI PROP] [BIUpdate PROP] (β : GATIntp.t PROP α) : Prop where
  semG_inG : GATIntp.inG PROP sat α (interp PROP) β

attribute [instance] semG.semG_inG

variable [synG α]

@[rocq_alias syn_bupd]
def syn_bupd {n : level} (p : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat) ops._bupd (fun _ => p)

variable [β : GATIntp.t PROP α] [semG α PROP β]

@[rocq_alias bupd_red]
instance bupd_red (n : level) (p : GTerm.t α n) (P : PROP)
    [SLRed n p P] :
    SLRed n (syn_bupd p) (BUpd.bupd P) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_bupd p) : PROP) ⊣⊢ BUpd.bupd P
    unfold syn_bupd
    rw [SATRed.cur (β := β) (B := interp PROP) n ops._bupd _]
    show BUpd.bupd (GTermSem.t (β := β) n p) ⊣⊢ BUpd.bupd P
    refine ⟨BIUpdate.mono (sl_red p P).mp, BIUpdate.mono (sl_red p P).mpr⟩

@[rocq_alias bupd_red_base]
theorem bupd_red_base (n : level) (p : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_bupd p) : PROP) ⊣⊢
    BUpd.bupd (GTermSem.t (β := β) n p) := by
  unfold syn_bupd
  rw [SATRed.cur (β := β) (B := interp PROP) n ops._bupd _]
  exact .rfl

-- `Global Opaque syn_bupd` in the Rocq module.
attribute [irreducible] syn_bupd

-- TODO: Coq's `SPropBiBUpd.notations` (sProp.v lines 703–704) provides
-- `|==> P` for `syn_bupd P` and `P ==∗ Q` for `P -∗ |==> Q` in
-- `SAT_scope`.  In the Lean port `|==>` and `==∗` are already declared
-- in `Iris.BI.Updates` and bound to `BUpd.bupd` / `BIBase.wand ∘ BUpd.bupd`
-- via the `iprop(...)` macro.  Adding a syntactic counterpart would
-- conflict; a dedicated quotation scope is needed.

end SPropBiBUpd

/-! ## HRA: small RA collections used by syntactic `own`

The Coq fork has:
```coq
Class HRA : Type := HRA_mk : GRA.
Class subHG (Γ : HRA) (Σ : GRA) := subHG_mk : subG Γ Σ.
```

We model `HRA` as a class extending `GRA` (via Lean's `extends`), so a
`Γ : HRA` automatically supplies a `GRA` instance (via the parent
projection `Γ.toGRA`). -/

@[rocq_alias HRA]
class HRA extends GRA

@[rocq_alias subHG]
class subHG (Γ : HRA) («Σ» : GRA) where
  subHG_mk : subG Γ.toGRA «Σ»

attribute [instance] subHG.subHG_mk

/-! ### `subG` instances using `HRA` as either side -/

@[rocq_alias subG_reflHH]
instance subG_reflHH (Γ : HRA) : subG Γ.toGRA Γ.toGRA :=
  subG.subG_refl Γ.toGRA

@[rocq_alias subG_reflHG]
instance subG_reflHG (Γ : HRA) : subG Γ.toGRA Γ.toGRA :=
  subG.subG_refl Γ.toGRA

/-! ### `subG_app_l*` / `subG_app_r*` instances forwarding through `HRA`

These ten instances mirror the Coq `subG_app_l{GGH,HGG,HGH,HHG,HHH}` and
`subG_app_r{GHG,HGG,HGH,HHG,HHH}` from `theories/iris_system/sProp.v`.
Each is a direct forward from `subG_app_l` / `subG_app_r` (in
`CRIS/IrisSystem/IProp.lean`) lifted to admit `HRA` arguments by using
their `.toGRA` projection. -/

@[rocq_alias subG_app_lGGH]
instance subG_app_lGGH («Σ» : GRA) («Σ₁» : GRA) («Σ₂» : HRA)
    [subG «Σ» «Σ₁»] : subG «Σ» (GRAs.app «Σ₁» «Σ₂».toGRA) :=
  subG.subG_app_l «Σ» «Σ₁» «Σ₂».toGRA

@[rocq_alias subG_app_lHGG]
instance subG_app_lHGG («Σ» : HRA) («Σ₁» : GRA) («Σ₂» : GRA)
    [subG «Σ».toGRA «Σ₁»] : subG «Σ».toGRA (GRAs.app «Σ₁» «Σ₂») :=
  subG.subG_app_l «Σ».toGRA «Σ₁» «Σ₂»

@[rocq_alias subG_app_lHGH]
instance subG_app_lHGH («Σ» : HRA) («Σ₁» : GRA) («Σ₂» : HRA)
    [subG «Σ».toGRA «Σ₁»] : subG «Σ».toGRA (GRAs.app «Σ₁» «Σ₂».toGRA) :=
  subG.subG_app_l «Σ».toGRA «Σ₁» «Σ₂».toGRA

@[rocq_alias subG_app_lHHG]
instance subG_app_lHHG («Σ» : HRA) («Σ₁» : HRA) («Σ₂» : GRA)
    [subG «Σ».toGRA «Σ₁».toGRA] : subG «Σ».toGRA (GRAs.app «Σ₁».toGRA «Σ₂») :=
  subG.subG_app_l «Σ».toGRA «Σ₁».toGRA «Σ₂»

@[rocq_alias subG_app_lHHH]
instance subG_app_lHHH («Σ» : HRA) («Σ₁» : HRA) («Σ₂» : HRA)
    [subG «Σ».toGRA «Σ₁».toGRA] :
    subG «Σ».toGRA (GRAs.app «Σ₁».toGRA «Σ₂».toGRA) :=
  subG.subG_app_l «Σ».toGRA «Σ₁».toGRA «Σ₂».toGRA

@[rocq_alias subG_app_rGHG]
instance subG_app_rGHG («Σ» : GRA) («Σ₁» : HRA) («Σ₂» : GRA)
    [subG «Σ» «Σ₂»] : subG «Σ» (GRAs.app «Σ₁».toGRA «Σ₂») :=
  subG.subG_app_r «Σ» «Σ₁».toGRA «Σ₂»

@[rocq_alias subG_app_rHGG]
instance subG_app_rHGG («Σ» : HRA) («Σ₁» : GRA) («Σ₂» : GRA)
    [subG «Σ».toGRA «Σ₂»] : subG «Σ».toGRA (GRAs.app «Σ₁» «Σ₂») :=
  subG.subG_app_r «Σ».toGRA «Σ₁» «Σ₂»

@[rocq_alias subG_app_rHGH]
instance subG_app_rHGH («Σ» : HRA) («Σ₁» : GRA) («Σ₂» : HRA)
    [subG «Σ».toGRA «Σ₂».toGRA] :
    subG «Σ».toGRA (GRAs.app «Σ₁» «Σ₂».toGRA) :=
  subG.subG_app_r «Σ».toGRA «Σ₁» «Σ₂».toGRA

@[rocq_alias subG_app_rHHG]
instance subG_app_rHHG («Σ» : HRA) («Σ₁» : HRA) («Σ₂» : GRA)
    [subG «Σ».toGRA «Σ₂»] : subG «Σ».toGRA (GRAs.app «Σ₁».toGRA «Σ₂») :=
  subG.subG_app_r «Σ».toGRA «Σ₁».toGRA «Σ₂»

@[rocq_alias subG_app_rHHH]
instance subG_app_rHHH («Σ» : HRA) («Σ₁» : HRA) («Σ₂» : HRA)
    [subG «Σ».toGRA «Σ₂».toGRA] :
    subG «Σ».toGRA (GRAs.app «Σ₁».toGRA «Σ₂».toGRA) :=
  subG.subG_app_r «Σ».toGRA «Σ₁».toGRA «Σ₂».toGRA

/-- Build a `subHG` from a `subG`. -/
@[rocq_alias subG_subHG]
instance (priority := low) subG_subHG (Γ : HRA) («Σ» : GRA) [h : subG Γ.toGRA «Σ»] :
    subHG Γ «Σ» where
  subHG_mk := h

/-- Index-in-subG: any index of `Γ` provides an `inG` into `Γ`. -/
@[reducible, rocq_alias index_in_subG]
def index_in_subG (Γ : HRA) (i : gid Γ.toGRA) : inG (GRA.RA Γ.toGRA i) Γ.toGRA where
  inG_id := i
  inG_prf := rfl
  inG_heq := HEq.rfl

/-- Build an `inG (GRA.RA Γ.toGRA i) Σ` from `subHG Γ Σ` and an index `i`. -/
@[reducible, rocq_alias in_subG]
def in_subG_atIndex (Γ : HRA) («Σ» : GRA) [hsub : subHG Γ «Σ»]
    (i : gid Γ.toGRA) : inG (GRA.RA Γ.toGRA i) «Σ» := by
  obtain ⟨j, hd⟩ := hsub.subHG_mk.subG_in i
  refine ⟨j, ?_, ?_⟩
  · -- inG_prf : GRA.RA Σ j = GRA.RA Γ.toGRA i
    exact (congrArg DRA.RA hd).symm
  · -- HEq (GRA.instCMRA Σ j) (GRA.instCMRA Γ.toGRA i)
    have hcmra : ∀ {d d' : DRA}, d = d' → HEq d.cmra d'.cmra := by
      intros d d' h; cases h; rfl
    exact (hcmra hd).symm

/-- Convenience: from `subHG Γ Σ` and an arbitrary `inG M Γ.toGRA`, derive
`inG M Σ`.  Lifts `index_in_subG` through `in_subG_atIndex`. -/
@[reducible, rocq_alias in_subG_general]
def in_subG_general (Γ : HRA) («Σ» : GRA) [subHG Γ «Σ»]
    {M : Type _} [iA : CMRA M] [hMΓ : inG M Γ.toGRA] :
    inG M «Σ» := by
  -- inG (GRA.RA Γ.toGRA hMΓ.inG_id) Σ via in_subG_atIndex.
  have hSig : inG (GRA.RA Γ.toGRA hMΓ.inG_id) «Σ» := in_subG_atIndex Γ «Σ» hMΓ.inG_id
  refine ⟨hSig.inG_id, ?_, ?_⟩
  · exact hSig.inG_prf.trans hMΓ.inG_prf
  · -- HEq (GRA.instCMRA Σ hSig.inG_id) iA
    -- We have hSig.inG_heq : HEq (GRA.instCMRA Σ hSig.inG_id) (GRA.instCMRA Γ.toGRA hMΓ.inG_id)
    -- And hMΓ.inG_heq : HEq (GRA.instCMRA Γ.toGRA hMΓ.inG_id) iA
    exact hSig.inG_heq.trans hMΓ.inG_heq

/-! ## SPropiProp: iProp-specific atoms

The Coq Module has two operators:
* `_own γ r` for resource ownership
* `_own_bupd` for the "own-bupd" modality `o=>`

The `_own_bupd` semantics use `own_bupd` (the CRIS-specific modality with
`own_admin` baked in), matching the Coq port. -/

namespace SPropiProp

/-- Operations: parameterized by `Γ`, the source HRA in which the resource
lives.  Universe-polymorphic at `u`; constructor data (the resource `r`)
is at `Type 0`, which fits any `Type u`. -/
inductive ops.{u} (Γ : HRA) : Type u
  | _own {i : gid Γ.toGRA} (γ : GName) (r : GRA.RA Γ.toGRA i)
  | _own_bupd

variable (Γ : HRA)

def arity.{u} : ops.{u} Γ → Type u → Type u
  | ops._own _ _,  _ => ULift.{u} (Fin 0)
  | ops._own_bupd, _ => ULift.{u} (Fin 1)

@[rocq_alias SPropiProp.syntax]
abbrev sat.{u} (Γ : HRA) : SAT.t.{u} where
  ops := ops Γ
  arity := arity Γ

universe u

variable {α : GAT.t.{u}} {Γ : HRA} {«Σ» : GRA} [hsub : subHG Γ «Σ»]

/-- Semantics of `SPropiProp.ops` into `iProp Σ`. -/
@[rocq_alias SPropiProp.interp_aux]
def interpAux : (n : level) → (s : (sat.{u} Γ).ops) →
    ((sat.{u} Γ).arity s (GTerm.t_prev α n) → GTerm.t α n) →
    ((sat.{u} Γ).arity s (GTerm.t_prev α n) → iProp «Σ») →
    iProp «Σ»
  | _, ops._own (i := i) γ r, _, _ =>
      let _ : inG (GRA.RA Γ.toGRA i) «Σ» := in_subG_atIndex Γ «Σ» i
      own (A := GRA.RA Γ.toGRA i) γ r
  | _, ops._own_bupd, _, sem => own_bupd («Σ» := «Σ») (sem ⟨0⟩)

@[reducible, rocq_alias SPropiProp.interp]
instance interp : SATIntp.t (iProp «Σ») α (sat Γ) where
  sem := interpAux

@[rocq_alias SPropiProp.synG]
class synG (Γ : HRA) (α : GAT.t.{u}) : Type u where
  synG_inG : GAT.inG (sat Γ) α

attribute [instance] synG.synG_inG
attribute [reducible] synG.synG_inG

@[rocq_alias SPropiProp.semG]
class semG (Γ : HRA) (α : GAT.t.{u}) [synG Γ α]
    («Σ» : GRA) [subHG Γ «Σ»] (β : GATIntp.t (iProp «Σ») α) : Prop where
  semG_inG : GATIntp.inG (iProp «Σ») (sat Γ) α (interp (Γ := Γ) («Σ» := «Σ»)) β

attribute [instance] semG.semG_inG

variable [synG Γ α]

/-- Syntactic resource-ownership predicate. -/
@[rocq_alias syn_own]
def syn_own {M : Type _} [CMRA M] [INM : inG M Γ.toGRA] {n : level}
    (γ : GName) (r : M) : GTerm.t α n := by
  obtain ⟨i, hi, _⟩ := INM
  cases hi
  exact GTerm.cur (A := sat Γ) (ops._own (i := i) γ r) (fun e => e.down.elim0)

/-- Syntactic own-bupd. -/
@[rocq_alias syn_own_bupd]
def syn_own_bupd {n : level} (p : GTerm.t α n) : GTerm.t α n :=
  GTerm.cur (A := sat Γ) ops._own_bupd (fun _ => p)

end SPropiProp

namespace SPropiProp

variable {α : GAT.t} {Γ : HRA} {«Σ» : GRA} [hsub : subHG Γ «Σ»]
variable [synG Γ α] [β : GATIntp.t (iProp «Σ») α] [semG Γ α «Σ» β]

/-- Reduction for syntactic `own`. -/
@[rocq_alias own_red]
instance own_red {M : Type _} [CMRA M] [INM : inG M Γ.toGRA] (n : level)
    (γ : GName) (r : M) :
    SLRed n (syn_own (Γ := Γ) (α := α) (n := n) γ r)
      (let _ : inG M «Σ» := in_subG_general Γ «Σ»
       (own γ r : iProp «Σ»)) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_own (Γ := Γ) γ r) : iProp «Σ») ⊣⊢ _
    -- syn_own destructs INM, so the form depends on inG_id
    -- The key fact: after destructuring, the syntactic and semantic own coincide.
    obtain ⟨i, hi, hheq⟩ := INM
    cases hi
    cases hheq
    show (GTermSem.t (β := β) n
            (GTerm.cur (A := sat Γ) (ops._own (i := i) γ r) (fun e => e.down.elim0)) :
            iProp «Σ») ⊣⊢ _
    rw [SATRed.cur (β := β) (B := interp (Γ := Γ) («Σ» := «Σ»)) n
          (ops._own (i := i) γ r) _]
    -- After the rewrite, both sides reduce to `own γ r` (with definitionally
    -- equal inG instances).  Unfolding `own` on both sides yields the same
    -- `UPred.ownM (iRes_singleton γ r)`.
    show (interpAux (α := α) («Σ» := «Σ») n (ops._own (i := i) γ r) _ _ :
            iProp «Σ») ⊣⊢ _
    unfold interpAux own
    refine ⟨?_, ?_⟩ <;> exact .rfl

/-- Reduction for syntactic `own_bupd`. -/
@[rocq_alias own_bupd_red]
instance own_bupd_red (n : level) (p : GTerm.t α n) (P : iProp «Σ»)
    [SLRed n p P] :
    SLRed n (syn_own_bupd (Γ := Γ) p) (own_bupd P) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_own_bupd (Γ := Γ) p) : iProp «Σ») ⊣⊢ own_bupd P
    unfold syn_own_bupd
    rw [SATRed.cur (β := β) (B := interp (Γ := Γ) («Σ» := «Σ»)) n ops._own_bupd _]
    show own_bupd (GTermSem.t (β := β) n p) ⊣⊢ own_bupd P
    refine ⟨own_bupd_mono (sl_red p P).mp, own_bupd_mono (sl_red p P).mpr⟩

/-- Base form: `⟦syn_own_bupd p⟧ ⊣⊢ own_bupd ⟦p⟧`. -/
@[rocq_alias own_bupd_red_base]
theorem own_bupd_red_base (n : level) (p : GTerm.t α n) :
    (GTermSem.t (β := β) n (syn_own_bupd (Γ := Γ) p) : iProp «Σ») ⊣⊢
    own_bupd (GTermSem.t (β := β) n p) := by
  unfold syn_own_bupd
  rw [SATRed.cur (β := β) (B := interp (Γ := Γ) («Σ» := «Σ»)) n ops._own_bupd _]
  exact .rfl

-- Rocq deliberately seals `syn_own` but leaves `syn_own_bupd` transparent.
attribute [irreducible] syn_own

-- TODO: Coq's `SPropiProp.notations` (sProp.v lines 851–855) provides
-- `sown` for `syn_own`, `o=> P` for `syn_own_bupd P`, and `P o==∗ Q`
-- for `P -∗ o=> Q` in `SAT_scope`.  In the Lean port `o=>` and `o==∗`
-- are already declared in `CRIS.IrisSystem.Own` and bound to the
-- semantic `own_bupd` modality.  Adding a syntactic counterpart that
-- maps to `syn_own_bupd` would conflict with the semantic one in the
-- same scope (both live under namespace `CRIS`).  A dedicated quotation
-- (the analogue of Coq's `%SAT`) would let the syntactic version coexist;
-- this is left as future work.

end SPropiProp

/-! ## SL: bundle everything together -/

namespace SL

@[rocq_alias SL.synG]
class synG.{u} (Γ : HRA) (τ : TypG.t.{u}) (α : GAT.t.{u}) : Type u where
  synG_Bi        : SPropBi.synG τ α
  synG_BiPlainly : SPropBiPlainly.synG α
  synG_BiBUpd    : SPropBiBUpd.synG α
  synG_iProp     : SPropiProp.synG Γ α

attribute [instance] synG.synG_Bi synG.synG_BiPlainly synG.synG_BiBUpd synG.synG_iProp

@[rocq_alias SL.semG]
class semG.{u} (Γ : HRA) (τ : TypG.t.{u}) (α : GAT.t.{u}) [synG Γ τ α]
    («Σ» : GRA) [subHG Γ «Σ»]
    (β : GATIntp.t (iProp «Σ») α) : Prop where
  semG_Bi        : SPropBi.semG τ α (iProp «Σ») β
  semG_BiPlainly : SPropBiPlainly.semG α (iProp «Σ») β
  semG_BiBUpd    : SPropBiBUpd.semG α (iProp «Σ») β
  semG_iProp     : SPropiProp.semG Γ α «Σ» β

attribute [instance] semG.semG_Bi semG.semG_BiPlainly semG.semG_BiBUpd semG.semG_iProp

end SL

end CRIS
