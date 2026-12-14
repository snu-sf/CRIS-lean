/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Examples.XorList.CSource.Main
public import ClightPlus.Mem.ClightPlusMemHeader
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Xor-list main-module header

Lean port of `examples/xorlist/MainHeader.v`.
-/

namespace ClightPlus.XorList

open CRIS

namespace MainName

@[rocq_alias MainName.main]
def main := fnsig "main" cl_fun_t

end MainName

namespace MainGE

@[rocq_alias MainGE.t]
def t : GEnv.t.{0} :=
  [(MainName.main.1,
    (((Gfun (F := Clight.fundef) (V := Ctypes.type)
      (Ctypes.fundef.Internal main.f_main))↑) : Any.t.{0}))]

end MainGE

end ClightPlus.XorList
