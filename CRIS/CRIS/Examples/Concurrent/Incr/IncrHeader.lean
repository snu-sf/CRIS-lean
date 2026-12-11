/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.ImpPrelude
public import CRIS.Library.Scheduler.SchHeader
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Increment example headers

Lean port of `concurrent/incr/IncrHeader.v`.
-/

namespace CRIS

open Iris.Std

namespace IncrHdr

@[rocq_alias IncrHdr.incr]
def incr.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "incr" imp_fun_t

end IncrHdr

namespace ClientHdr

@[rocq_alias ClientHdr.thread]
def thread.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "thread" imp_fun_t

/-- Lean-only bridge for scheduler payloads. -/
def val_shrink.{g} : val.{g+1} → val.{g}
  | Vint z => Vint z
  | Vptr bofs => Vptr bofs
  | Vundef => Vundef

/-- Inverse direction of `val_shrink` for spawned thread bodies. -/
def val_lift.{g} : val.{g} → val.{g+1}
  | Vint z => Vint z
  | Vptr bofs => Vptr bofs
  | Vundef => Vundef

def arg_sany.{g} (v : val.{g+1}) : SAny.t.{g} :=
  SAny.upcast (T := List val.{g}) [val_shrink v]

def ptr_arg_sany.{g} (bofs : mblock × ptrofs) : SAny.t.{g} :=
  SAny.upcast (T := List val.{g}) [Vptr bofs]

def ret_sany.{g} (v : val.{g}) : SAny.t.{g} :=
  SAny.upcast (T := val.{g}) v

end ClientHdr

end CRIS
