/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.GEnv
public import CRIS.Common.Events
public import CRIS.IrisCompat.Std.Countable
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # IMP prelude for sequential examples

Lean port of `sequential/imp_system/imp/ImpPrelude.v`.
-/

set_option linter.unusedVariables false

namespace CRIS

@[rocq_alias mblock]
abbrev mblock := Nat

@[rocq_alias ptrofs]
abbrev ptrofs := Int

/-- Coq `Z` values when they are carried through `Any.t`/CRIS signatures. -/
abbrev Z.{u} : Type u := ULift.{u,0} Int

@[rocq_alias zOfInt]
def zOfInt.{u} (n : Int) : Z.{u} :=
  ULift.up n

/-- Universe-polymorphic `unit` payload used by IMP example IO events. -/
@[rocq_alias ImpUnit]
abbrev ImpUnit.{u} : Type u := ULift.{u,0} Unit

/-- Universe-polymorphic empty payload used by IMP example IO events. -/
@[rocq_alias ImpVoid]
abbrev ImpVoid.{u} : Type u := ULift.{u,0} Empty

@[rocq_alias gdef]
inductive gdef.{u} : Type u where
  | Gfun
  | Gvar (gv : Z.{u})
  deriving DecidableEq, Inhabited, Repr

export gdef (Gfun Gvar)

@[rocq_alias val]
inductive val.{u} : Type u where
  | Vint (n : Int)
  | Vptr (blkofs : mblock × ptrofs)
  | Vundef
  deriving DecidableEq, Inhabited, Repr

export val (Vint Vptr Vundef)

@[rocq_alias val_dec]
instance val_dec : DecidableEq val.{u} :=
  inferInstance

@[rocq_alias val_deq_eq]
opaque val_deq_eq : DecidableEq val.{u} :=
  inferInstance

attribute [instance] val_deq_eq

@[rocq_alias val_inhabited]
instance val_inhabited : Inhabited val.{u} :=
  inferInstance

def intToSum (z : Int) : Nat ⊕ Nat :=
  match z with
  | Int.ofNat n => Sum.inl n
  | Int.negSucc n => Sum.inr n

def sumToInt : Nat ⊕ Nat → Int
  | Sum.inl n => Int.ofNat n
  | Sum.inr n => Int.negSucc n

theorem sumToInt_intToSum (z : Int) : sumToInt (intToSum z) = z := by
  cases z <;> rfl

instance instCountableInt : Iris.Std.Countable Int :=
  Iris.Std.inj_countable' intToSum sumToInt sumToInt_intToSum

def prodNatIntToList (p : Nat × Int) : List (Nat ⊕ Int) :=
  [Sum.inl p.1, Sum.inr p.2]

def listToProdNatInt : List (Nat ⊕ Int) → Nat × Int
  | [Sum.inl n, Sum.inr z] => (n, z)
  | _ => (0, 0)

theorem listToProdNatInt_prodNatIntToList (p : Nat × Int) :
    listToProdNatInt (prodNatIntToList p) = p := by
  cases p
  rfl

instance instCountableNatIntProd : Iris.Std.Countable (Nat × Int) :=
  Iris.Std.inj_countable' prodNatIntToList listToProdNatInt
    listToProdNatInt_prodNatIntToList

@[rocq_alias val_countable]
instance val_countable : Iris.Std.Countable val.{0} :=
  Iris.Std.inj_countable'
    (fun v : val.{0} =>
      match v with
      | Vint n => some (Sum.inl n)
      | Vptr blkofs => some (Sum.inr blkofs)
      | Vundef => none)
    (fun v : Option (Int ⊕ (Nat × Int)) =>
      match v with
      | some (Sum.inl n) => (Vint n : val.{0})
      | some (Sum.inr blkofs) => Vptr blkofs
      | none => Vundef)
    (by intro v; cases v <;> rfl)

@[rocq_alias wordsize_64]
def wordsize_64 : Nat := 64

@[rocq_alias two_power_nat]
def two_power_nat (n : Nat) : Int :=
  (2 : Int) ^ n

@[rocq_alias modulus_64]
def modulus_64 : Int :=
  two_power_nat wordsize_64

@[rocq_alias modulus_64_half]
def modulus_64_half : Int :=
  modulus_64 / 2

@[rocq_alias max_64]
def max_64 : Int :=
  modulus_64_half - 1

@[rocq_alias min_64]
def min_64 : Int :=
  -modulus_64_half

@[rocq_alias intrange_64]
def intrange_64 (z : Int) : Bool :=
  decide (min_64 ≤ z) && decide (z ≤ max_64)

@[rocq_alias modrange_64]
def modrange_64 (z : Int) : Bool :=
  decide ((0 : Int) ≤ z) && decide (z < modulus_64)

@[rocq_alias scale_ofs]
def scale_ofs (ofs : Int) : Int :=
  8 * ofs

@[rocq_alias wf_val]
def wf_val : val.{u} → Bool
  | Vint z => intrange_64 z
  | Vptr (_, z) => modrange_64 (scale_ofs z)
  | Vundef => false

@[rocq_alias Vnullptr]
def Vnullptr.{u} : val.{u} :=
  Vint 0

@[rocq_alias scale_int]
def scale_int (n : Int) : Option Int :=
  if (8 : Int) ∣ n then some (n / 8) else none

@[rocq_alias vadd]
def vadd : val.{u} → val.{u} → Option val.{u}
  | Vint n, Vint m => some (Vint (n + m))
  | Vptr (blk, ofs), Vint n =>
      match scale_int n with
      | some scaled_n => some (Vptr (blk, ofs + scaled_n))
      | none => none
  | Vint n, Vptr (blk, ofs) =>
      match scale_int n with
      | some scaled_n => some (Vptr (blk, scaled_n + ofs))
      | none => none
  | _, _ => none

@[rocq_alias vsub]
def vsub : val.{u} → val.{u} → Option val.{u}
  | Vint n, Vint m => some (Vint (n - m))
  | Vptr (blk, ofs), Vint n =>
      match scale_int n with
      | some scaled_n => some (Vptr (blk, ofs - scaled_n))
      | none => none
  | Vptr (blk1, ofs1), Vptr (blk2, ofs2) =>
      if blk1 == blk2 then some (Vint (scale_ofs (ofs1 - ofs2))) else none
  | _, _ => none

@[rocq_alias vmul]
def vmul : val.{u} → val.{u} → Option val.{u}
  | Vint n, Vint m => some (Vint (n * m))
  | _, _ => none

@[rocq_alias unptr]
def unptr : val.{u} → Option (ULift.{u,0} (mblock × ptrofs))
  | Vptr bofs => some (ULift.up bofs)
  | _ => none

@[rocq_alias unint]
def unint : val.{u} → Option Z.{u}
  | Vint x => some (zOfInt x)
  | _ => none

@[rocq_alias unbool]
def unbool : val.{u} → Option (ULift.{u,0} Bool)
  | Vint x => some (ULift.up (if x = 0 then false else true))
  | _ => none

@[rocq_alias unblk]
def unblk : val.{u} → Option (ULift.{u,0} mblock)
  | Vptr (b, ofs) => if ofs = 0 then some (ULift.up b) else none
  | _ => none

@[rocq_alias val_type]
inductive val_type : Type where
  | Tint
  | Tbool
  | Tptr
  | Tblk
  | Tuntyped
  deriving DecidableEq, Repr

export val_type (Tint Tbool Tptr Tblk Tuntyped)

@[rocq_alias val_type_sem]
def val_type_sem.{u} : val_type → Type u
  | Tint => Z.{u}
  | Tbool => ULift.{u,0} Bool
  | Tptr => ULift.{u,0} (mblock × ptrofs)
  | Tblk => ULift.{u,0} mblock
  | Tuntyped => val.{u}

@[rocq_alias val_types_sem]
def val_types_sem.{u} : List val_type → Type u
  | [] => ULift.{u,0} Unit
  | hd :: tl =>
      match tl with
      | [] => val_type_sem hd
      | _ :: _ => val_type_sem hd × val_types_sem tl

@[rocq_alias parg]
def parg.{u} (t : val_type) (v : val.{u}) : Option (val_type_sem.{u} t) :=
  match t with
  | Tint => unint v
  | Tbool => unbool v
  | Tptr => unptr v
  | Tblk => unblk v
  | Tuntyped => some v

@[rocq_alias pargs]
def pargs.{u} : (ts : List val_type) → List val.{u} → Option (val_types_sem.{u} ts)
  | [], [] => some (ULift.up ())
  | [], _ :: _ => none
  | [thd], [vhd] => parg thd vhd
  | [_], [] => none
  | [_], _ :: _ :: _ => none
  | _ :: _ :: _, [] => none
  | thd :: thd2 :: ttl, vhd :: vtl =>
      match parg thd vhd, pargs (thd2 :: ttl) vtl with
      | some vhd', some vtl' => some (vhd', vtl')
      | _, _ => none

@[rocq_alias imp_fun_t]
abbrev imp_fun_t.{u} : fntyp_t (List val.{u}) val.{u} :=
  fntyp (List val.{u}) val.{u}

end CRIS
