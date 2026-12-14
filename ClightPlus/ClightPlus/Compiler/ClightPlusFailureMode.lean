/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Events

@[expose] public section

/-! # Failure-mode wrappers

Clight execution decodes partial values, dynamic call arguments/results, and state reads.
These wrappers select U or N at each failed check while preserving successful values.
Port of `compiler/ClightPlusFailureMode.v`; the existing CRIS U/N APIs remain available.
-/

namespace ClightPlus.FailureMode

open CRIS itreeS

@[rocq_alias FailureMode.t]
inductive t where
  | U
  | N
  deriving DecidableEq

variable {E : CRIS.iEvent.{g}} [coreE.{g} -< E]

@[rocq_alias FailureMode.fail]
def fail (mode : t) {A : Type r} : itree E A :=
  match mode with
  | .U => triggerUB
  | .N => triggerNB

@[rocq_alias FailureMode.unwrap]
def unwrap (mode : t) {A : Type r} (value : Option A) : itree E A :=
  match value with
  | some value => Ret value
  | none => fail mode

@[rocq_alias FailureMode.ccall]
noncomputable def ccall [callE.{g} -< E] (mode : t) {A R : Type g}
    (fs : fnsig_t A R) (varg : A) : itree E R :=
  ITree.bind
    (trigger (E := callE.{g}) (F := E) Any.t.{g}
      (callE.Call (fn_name fs) (Any.upcast varg)))
    (fun vret => unwrap mode (Any.downcast (T := R) vret))

@[rocq_alias FailureMode.cfun]
noncomputable def cfun (mode : t) {A R : Type g} (_ft : fntyp_t A R)
    (body : A → itree E R) : Any.t.{g} → itree E Any.t.{g} :=
  fun varg =>
    ITree.bind (unwrap mode (Any.downcast (T := A) varg)) (fun arg =>
      ITree.bind (body arg) (fun ret => Ret (Any.upcast ret)))

@[rocq_alias FailureMode.cget]
noncomputable def cget [pgE.{g} -< E] (mode : t) {A : Type g} (k : key) : itree E A :=
  ITree.bind (trigger (E := pgE.{g}) (F := E) Any.t.{g} (pgE.SGet k))
    (fun value => unwrap mode (Any.downcast (T := A) value))

@[rocq_alias FailureMode.guard]
def guard (mode : t) (P : Prop) : itree E Unit :=
  match mode with
  | .U => assume P
  | .N => guarantee P

/-! Compatibility equations preserve the existing typed operations in both modes. -/

@[simp] theorem fail_U {A : Type r} : fail (E := E) .U (A := A) = triggerUB := rfl

@[simp] theorem fail_N {A : Type r} : fail (E := E) .N (A := A) = triggerNB := rfl

theorem unwrap_some {A : Type r} (mode : t) (value : A) :
    unwrap (E := E) mode (some value) = Ret value := rfl

theorem unwrap_none {A : Type r} (mode : t) :
    unwrap (E := E) mode (none : Option A) = fail mode := rfl

@[simp] theorem unwrap_U {A : Type r} (value : Option A) :
    unwrap (E := E) .U value = unwrapU value := by
  cases value <;> rfl

@[simp] theorem unwrap_N {A : Type r} (value : Option A) :
    unwrap (E := E) .N value = unwrapN value := by
  cases value <;> rfl

@[simp] theorem ccall_U [callE.{g} -< E] {A R : Type g} (fs : fnsig_t A R) (arg : A) :
    ccall (E := E) .U fs arg = ccallU fs arg := by
  simp only [ccall, ccallU, unwrap_U]

@[simp] theorem ccall_N [callE.{g} -< E] {A R : Type g} (fs : fnsig_t A R) (arg : A) :
    ccall (E := E) .N fs arg = ccallN fs arg := by
  simp only [ccall, ccallN, unwrap_N]

@[simp] theorem cfun_U {A R : Type g} (ft : fntyp_t A R) (body : A → itree E R) :
    cfun .U ft body = cfunU ft body := by
  funext arg
  simp only [cfun, cfunU, unwrap_U]

@[simp] theorem cfun_N {A R : Type g} (ft : fntyp_t A R) (body : A → itree E R) :
    cfun .N ft body = cfunN ft body := by
  funext arg
  simp only [cfun, cfunN, unwrap_N]

@[simp] theorem cget_U [pgE.{g} -< E] {A : Type g} (k : key) :
    cget (E := E) .U (A := A) k = cgetU k := by
  simp only [cget, cgetU, unwrap_U]

@[simp] theorem cget_N [pgE.{g} -< E] {A : Type g} (k : key) :
    cget (E := E) .N (A := A) k = cgetN k := by
  simp only [cget, cgetN, unwrap_N]

@[simp] theorem guard_U (P : Prop) : guard (E := E) .U P = assume P := rfl

@[simp] theorem guard_N (P : Prop) : guard (E := E) .N P = guarantee P := rfl

end ClightPlus.FailureMode
