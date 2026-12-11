/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.ImpPrelude
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Spinlock headers

Lean port of `concurrent/spinlock/LockHeader.v`.
-/

namespace CRIS

open Iris.Std

namespace SpinLockHdr

@[rocq_alias SpinLockHdr.newlock]
def newlock.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "newlock" imp_fun_t

@[rocq_alias SpinLockHdr.acquire]
def acquire.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "acquire" imp_fun_t

@[rocq_alias SpinLockHdr.release]
def release.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "release" imp_fun_t

end SpinLockHdr

namespace SpinLockMainHdr

@[rocq_alias SpinLockMainHdr.incr]
def incr.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "incr" imp_fun_t

/-- Lean-only bridge for scheduler payloads: Coq's `val` is monomorphic,
while the Lean scheduler stores spawned arguments one universe below the
`crisE` program values. -/
def val_shrink.{g} : val.{g+1} → val.{g}
  | Vint z => Vint z
  | Vptr bofs => Vptr bofs
  | Vundef => Vundef

/-- Inverse direction of `val_shrink` for concrete spawned thread bodies. -/
def val_lift.{g} : val.{g} → val.{g+1}
  | Vint z => Vint z
  | Vptr bofs => Vptr bofs
  | Vundef => Vundef

def arg_sany.{g} (l v : val.{g+1}) : SAny.t.{g} :=
  SAny.upcast (T := List val.{g}) [val_shrink l, val_shrink v]

def ptr_arg_sany.{g} (l v : mblock × ptrofs) : SAny.t.{g} :=
  SAny.upcast (T := List val.{g}) [Vptr l, Vptr v]

def ret_sany.{g} (v : val.{g}) : SAny.t.{g} :=
  SAny.upcast (T := val.{g}) v

end SpinLockMainHdr

end CRIS
