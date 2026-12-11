/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Lib.AList
public import CRIS.Lib.Any
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Global environments for sequential IMP examples

Lean port of `sequential/imp_system/imp/GEnv.v`.
-/

namespace CRIS

namespace GEnv

@[rocq_alias GEnv.t]
abbrev t.{g} := alist String Any.t.{g}

@[rocq_alias GEnv.wf]
def wf (genv : t.{g}) : Prop :=
  (genv.map Prod.fst).Nodup

@[rocq_alias GEnv.unit]
def unit : t.{g} := []

@[rocq_alias GEnv.add]
def add (genv1 genv2 : t.{g}) : t.{g} :=
  genv1 ++ genv2

@[rocq_alias GEnv.equiv]
def equiv (genv1 genv2 : t.{g}) : Prop :=
  genv1.Perm genv2

@[rocq_alias GEnv.equiv_wf]
theorem equiv_wf (genv1 genv2 : t.{g}) (EQV : equiv genv1 genv2)
    (WF : wf genv1) : wf genv2 := by
  have hmap : (genv1.map Prod.fst).Perm (genv2.map Prod.fst) := EQV.map Prod.fst
  exact hmap.nodup_iff.mp WF

@[rocq_alias GEnv.equiv_incl]
theorem equiv_incl (genv1 genv2 : t.{g}) (EQV : equiv genv1 genv2) :
    ∀ x, x ∈ genv1 → x ∈ genv2 := by
  intro x hx
  exact EQV.mem_iff.mp hx

@[rocq_alias GEnv.equiv_ctx]
theorem equiv_ctx (genv0 genv1 ctx : t.{g}) (EQV : equiv genv0 genv1) :
    equiv (add genv0 ctx) (add genv1 ctx) := by
  exact EQV.append_right ctx

end GEnv

end CRIS
