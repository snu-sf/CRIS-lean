/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.ImpPrelude
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Map function signatures

Lean port of `sequential/map/MapHeader.v`.
-/

namespace CRIS

noncomputable section

namespace MapHdr

@[rocq_alias MapHdr.init]
def init.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "Map.init" imp_fun_t

@[rocq_alias MapHdr.get]
def get.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "Map.get" imp_fun_t

@[rocq_alias MapHdr.set]
def set.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "Map.set" imp_fun_t

@[rocq_alias MapHdr.set_by_user]
def set_by_user.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "Map.set_by_user" imp_fun_t

end MapHdr

end

end CRIS
