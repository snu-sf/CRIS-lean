/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.ImpPrelude
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Cannon function signatures

Lean port of `sequential/cannon/CannonHeader.v`.
-/

namespace CRIS

namespace CannonHdr

@[rocq_alias CannonHdr.fire]
def fire.{g} : fnsig_t (List val.{g+1}) Z.{g+1} :=
  fnsig "Cannon.fire" (fntyp (List val.{g+1}) Z.{g+1})

end CannonHdr

end CRIS
