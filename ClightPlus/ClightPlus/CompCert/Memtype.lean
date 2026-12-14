/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Memdata
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert memory-model interface data

Concrete declarations preceding the abstract `MEM` module type in
`CompCert-intptr/common/Memtype.v`. The module-type parameters and axioms are
realized by the concrete `Memory.v` port instead of becoming Lean axioms.
-/

namespace ClightPlus

@[rocq_alias permission]
inductive permission : Type where
  | Freeable
  | Writable
  | Readable
  | Nonempty
  deriving DecidableEq, Repr

export permission (Freeable Writable Readable Nonempty)

@[rocq_alias perm_order]
inductive perm_order : permission → permission → Prop where
  | perm_refl (p : permission) : perm_order p p
  | perm_F_any (p : permission) : perm_order Freeable p
  | perm_W_R : perm_order Writable Readable
  | perm_any_N (p : permission) : perm_order p Nonempty

export perm_order (perm_refl perm_F_any perm_W_R perm_any_N)

@[rocq_alias perm_order_trans]
theorem perm_order_trans (p1 p2 p3 : permission) :
    perm_order p1 p2 → perm_order p2 p3 → perm_order p1 p3 := by
  intro H12 H23
  cases H12 <;> cases H23 <;> constructor

@[rocq_alias perm_kind]
inductive perm_kind : Type where
  | Max
  | Cur
  deriving DecidableEq, Repr

export perm_kind (Max Cur)

end ClightPlus
