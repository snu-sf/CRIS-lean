/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Examples.XorList.CSource.XorList
public import ClightPlus.Mem.ClightPlusMemHeader
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Xor-list implementation header

Lean port of `examples/xorlist/XorHeader.v`.
-/

namespace ClightPlus.XorList

open CRIS

namespace XorName

@[rocq_alias XorName.add_hd]
def add_hd := fnsig "add_hd" cl_fun_t

@[rocq_alias XorName.add_tl]
def add_tl := fnsig "add_tl" cl_fun_t

@[rocq_alias XorName.delete_hd]
def delete_hd := fnsig "delete_hd" cl_fun_t

@[rocq_alias XorName.delete_tl]
def delete_tl := fnsig "delete_tl" cl_fun_t

@[rocq_alias XorName.search_hd]
def search_hd := fnsig "search_hd" cl_fun_t

@[rocq_alias XorName.insert_hd]
def insert_hd := fnsig "insert_hd" cl_fun_t

@[rocq_alias XorName.remove_hd]
def remove_hd := fnsig "remove_hd" cl_fun_t

end XorName

namespace XorGE

@[rocq_alias XorGE.t]
def t : GEnv.t.{0} :=
  [(XorName.add_hd.1,
    (((Gfun (F := Clight.fundef) (V := Ctypes.type)
      (Ctypes.fundef.Internal xorlist.f_add_hd))↑) : Any.t.{0})),
   (XorName.add_tl.1,
    (((Gfun (F := Clight.fundef) (V := Ctypes.type)
      (Ctypes.fundef.Internal xorlist.f_add_tl))↑) : Any.t.{0})),
   (XorName.delete_hd.1,
    (((Gfun (F := Clight.fundef) (V := Ctypes.type)
      (Ctypes.fundef.Internal xorlist.f_delete_hd))↑) : Any.t.{0})),
   (XorName.delete_tl.1,
    (((Gfun (F := Clight.fundef) (V := Ctypes.type)
      (Ctypes.fundef.Internal xorlist.f_delete_tl))↑) : Any.t.{0}))]

end XorGE

end ClightPlus.XorList
