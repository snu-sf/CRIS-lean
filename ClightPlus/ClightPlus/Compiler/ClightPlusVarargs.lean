/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusExprgen

@[expose] public section

namespace ClightPlus

open CRIS itreeS

/-- Retain the declared parameter types and supply default argument conversions
for expressions beyond that prefix. An incomplete prefix retains its remaining
types, so the existing argument evaluator still rejects insufficient arguments.
-/
def variadic_argtypes : List Clight.expr → Ctypes.typelist → Ctypes.typelist
  | [], fixed => fixed
  | _arg :: args, Ctypes.Tcons ty fixed =>
      Ctypes.Tcons ty (variadic_argtypes args fixed)
  | arg :: args, Ctypes.Tnil =>
      Ctypes.Tcons (Ctypes.default_argument_conversion (Clight.typeof arg))
        (variadic_argtypes args Ctypes.Tnil)

/-- Only a variadic calling convention permits an argument tail. The declared
Clight type list determines the fixed prefix. Existing nonvariadic calls retain
their exact type list and argument evaluation behavior.
-/
def call_argtypes (args : List Clight.expr) (fixed : Ctypes.typelist)
    (cc : calling_convention) : Ctypes.typelist :=
  match cc.cc_vararg with
  | none => fixed
  | some _ => variadic_argtypes args fixed

theorem call_argtypes_nonvariadic (args : List Clight.expr) (fixed : Ctypes.typelist)
    (cc : calling_convention) (h : cc.cc_vararg = none) :
    call_argtypes args fixed cc = fixed := by
  simp only [call_argtypes, h]

noncomputable section

variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

/-- Evaluate fixed arguments with their declared casts and surplus variadic
arguments with C's default promotions, using the existing evaluator's order.
-/
def eval_call_args_c_mode (genv : GEnv.t.{0}) (ce : cp_cenv) (e : cp_env) (le : cp_tenv)
    (mode : FailureMode.t) (args : List Clight.expr) (fixed : Ctypes.typelist)
    (cc : calling_convention) : itree eff (List val) :=
  eval_exprlist_c_mode genv ce e le mode args (call_argtypes args fixed cc)

theorem eval_call_args_c_mode_nonvariadic
    (genv : GEnv.t.{0}) (ce : cp_cenv) (e : cp_env) (le : cp_tenv)
    (mode : FailureMode.t) (args : List Clight.expr) (fixed : Ctypes.typelist)
    (cc : calling_convention) (h : cc.cc_vararg = none) :
    eval_call_args_c_mode (eff := eff) genv ce e le mode args fixed cc =
      eval_exprlist_c_mode genv ce e le mode args fixed := by
  rw [eval_call_args_c_mode, call_argtypes_nonvariadic args fixed cc h]

end
end ClightPlus
