/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Events
public import CRIS.Examples.Sequential.ImpSystem.Imp.GEnv
public import ClightPlus.CompCert.Memdata
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus memory function signatures

Lean port of `mem/ClightPlusMemHeader.v`.
-/

namespace ClightPlus

open CRIS

@[rocq_alias cl_fun_t]
def cl_fun_t : fntyp_t (List val) val := fntyp (List val) val

namespace MemName

@[rocq_alias MemName.init_mem]
def init_mem : fnsig_t (List String) Unit :=
  fnsig "Mem.init_mem" (fntyp (List String) Unit)

@[rocq_alias MemName.salloc]
def salloc : fnsig_t _root_.Int block := fnsig "Mem.salloc" (fntyp _root_.Int block)

@[rocq_alias MemName.sfree]
def sfree : fnsig_t (Option block × _root_.Int) Unit :=
  fnsig "Mem.sfree" (fntyp (Option block × _root_.Int) Unit)

@[rocq_alias MemName.load]
def load : fnsig_t (memory_chunk × val) val :=
  fnsig "Mem.load" (fntyp (memory_chunk × val) val)

@[rocq_alias MemName.store]
def store : fnsig_t (memory_chunk × val × val) Unit :=
  fnsig "Mem.store" (fntyp (memory_chunk × val × val) Unit)

@[rocq_alias MemName.sub_ptr]
def sub_ptr : fnsig_t (_root_.Int × val × val) val :=
  fnsig "Mem.sub_ptr" (fntyp (_root_.Int × val × val) val)

@[rocq_alias MemName.cmp_ptr]
def cmp_ptr : fnsig_t (comparison × val × val) Bool :=
  fnsig "Mem.cmp_ptr" (fntyp (comparison × val × val) Bool)

@[rocq_alias MemName.non_null]
def non_null : fnsig_t val Bool := fnsig "Mem.non_null?" (fntyp val Bool)

@[rocq_alias MemName.get_valid_ptr]
def get_valid_ptr : fnsig_t val (block × ptrofs) :=
  fnsig "Mem.get_valid_ptr" (fntyp val (block × ptrofs))

@[rocq_alias MemName.malloc]
def malloc : fnsig_t (List val) val := fnsig "Mem.malloc" cl_fun_t

@[rocq_alias MemName.free]
def free : fnsig_t (List val) val := fnsig "Mem.free" cl_fun_t

@[rocq_alias MemName.memcpy]
def memcpy : fnsig_t (_root_.Int × _root_.Int × List val) val :=
  fnsig "Mem.memcpy" (fntyp (_root_.Int × _root_.Int × List val) val)

@[rocq_alias MemName.capture]
def capture : fnsig_t (List val) val := fnsig "Mem.capture" cl_fun_t

@[rocq_alias MemName.loadbytes]
def loadbytes : fnsig_t (val × _root_.Int) (List memval) :=
  fnsig "Mem.loadbytes" (fntyp (val × _root_.Int) (List memval))

@[rocq_alias MemName.storebytes]
def storebytes : fnsig_t (val × List memval) Unit :=
  fnsig "Mem.storebytes" (fntyp (val × List memval) Unit)

@[rocq_alias MemName.realloc]
def realloc : fnsig_t (List val) val := fnsig "Mem.realloc" cl_fun_t

end MemName

end ClightPlus
