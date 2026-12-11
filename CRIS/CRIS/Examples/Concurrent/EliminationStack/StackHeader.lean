/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.ImpPrelude
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Elimination stack headers

Lean port of `concurrent/elimination_stack/StackHeader.v`.
-/

namespace CRIS

open Iris.Std

namespace StackHdr

@[rocq_alias StackHdr.new_stack]
def new_stack.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "Stack.new_stack" imp_fun_t

@[rocq_alias StackHdr.push]
def push.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "Stack.push" imp_fun_t

@[rocq_alias StackHdr.pop]
def pop.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "Stack.pop" imp_fun_t

/-- Lean-only bridge for smaller helping payloads. -/
def val_shrink.{g} : val.{g+1} → val.{g}
  | Vint z => Vint z
  | Vptr bofs => Vptr bofs
  | Vundef => Vundef

/-- Inverse direction of `val_shrink` for helping job bodies. -/
def val_lift.{g} : val.{g} → val.{g+1}
  | Vint z => Vint z
  | Vptr bofs => Vptr bofs
  | Vundef => Vundef

theorem val_lift_shrink.{g} (v : val.{g+1}) : val_lift (val_shrink v) = v := by
  cases v <;> rfl

theorem list_val_lift_shrink.{g} (l : List val.{g+1}) :
    (l.map val_shrink).map val_lift = l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
      simp [ih, val_lift_shrink]

end StackHdr

end CRIS
