/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusFungen
public import ClightPlus.Compiler.ClightPlusVarargs
public import ClightPlus.Compiler.ClightPlusVarargsRuntime

@[expose] public section

namespace ClightPlus.Variadic

open CRIS itreeS Ctypes Clight
open scoped itreeS.ITreeNotations

noncomputable section

variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

/-- Intrinsic signatures use the ABI fixed by the imported frontend. -/
def cursorSignature (result : rettype) : signature :=
  ⟨[Tptr], result, cc_default⟩

/-- Variadic runtime operations use ordinary checked memory calls. The frame is
needed only by va_start; a forwarded va_list carries its own cursor in memory.
-/
def extcall (genv : GEnv.t.{0}) (publics : List String) (mode : FailureMode.t)
    (frame : Option VarargsRuntime.Frame) (ef : external_function)
    (args : List val) : itree eff val :=
  match ef with
  | EF_builtin "__builtin_va_start" sig =>
      if sig = cursorSignature .Tvoid then
        match frame, args with
        | some active, [ap] => VarargsRuntime.initialize mode active ap ;;; Ret Vundef
        | _, _ => FailureMode.fail mode
      else FailureMode.fail mode
  | EF_builtin "__builtin_va_end" sig =>
      if sig = cursorSignature .Tvoid then
        match args with
        | [_] => Ret Vundef
        | _ => FailureMode.fail mode
      else FailureMode.fail mode
  | EF_builtin "__builtin_va_copy" sig =>
      if sig = signature.mk [Tptr, Tptr] .Tvoid cc_default then
        match args with
        | [dst, src] => FailureMode.ccall mode MemName.memcpy (4, 24, [dst, src])
        | _ => FailureMode.fail mode
      else FailureMode.fail mode
  | EF_external "__compcert_va_int32" sig =>
      if sig = cursorSignature (.Tret .Tint) then
        match args with
        | [ap] => VarargsRuntime.extract mode Mint32 false ap
        | _ => FailureMode.fail mode
      else FailureMode.fail mode
  | EF_external "__compcert_va_int64" sig =>
      if sig = cursorSignature (.Tret .Tlong) then
        match args with
        | [ap] => VarargsRuntime.extract mode Mint64 false ap
        | _ => FailureMode.fail mode
      else FailureMode.fail mode
  | EF_external "__compcert_va_float64" sig =>
      if sig = cursorSignature (.Tret .Tfloat) then
        match args with
        | [ap] => VarargsRuntime.extract mode Mfloat64 true ap
        | _ => FailureMode.fail mode
      else FailureMode.fail mode
  | EF_external "__compcert_va_composite" sig =>
      if sig = signature.mk [Tptr, Tptr] (.Tret Tptr) cc_default then
        match args with
        | [ap, _size] => VarargsRuntime.extract mode Mint64 false ap
        | _ => FailureMode.fail mode
      else FailureMode.fail mode
  | _ => volatile_extcall genv publics mode ef args

def call_body (genv : GEnv.t.{0}) (publics : List String) (mode : FailureMode.t)
    (frame : Option VarargsRuntime.Frame) (tys : typelist) (ret : Ctypes.type)
    (cc : calling_convention) (args : List val) (name : String) (definition : Any.t.{0}) :
    itree eff val :=
  gd <- FailureMode.unwrap mode
    (Any.downcast (T := globdef Clight.fundef Ctypes.type) definition) ;;
  fd <- FailureMode.unwrap mode (match gd with | Gfun fd => some fd | _ => none) ;;
  if Clight.type_of_fundef fd = Tfunction tys ret cc then
    match fd with
    | Ctypes.fundef.Internal _ =>
        FailureMode.ccall mode (fnsig name (fntyp (List val) val)) args
    | Ctypes.fundef.External ef _ _ _ => extcall genv publics mode frame ef args
  else FailureMode.fail mode

def scall (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
    (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame)
    (e : cp_env) (le : cp_tenv) (callee : expr) (args : List expr) : itree eff val :=
  match Cop.classify_fun (typeof callee) with
  | Cop.fun_case_f tys ret cc =>
      vf <- eval_expr_c_mode genv ce e le mode callee ;;
      values <- eval_call_args_c_mode genv ce e le mode args tys cc ;;
      match vf with
      | Vptr b ofs =>
          if Ptrofs.eq ofs Ptrofs.zero then
            pair <- FailureMode.unwrap mode (genv[Nat.pred (Pos.toNat b)]?) ;;
            call_body genv publics mode frame tys ret cc values pair.1 pair.2
          else FailureMode.fail mode
      | _ => FailureMode.fail mode
  | Cop.fun_default => FailureMode.fail mode

/-- All non-call statement steps retain the existing interpreter equations. -/
def step (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
    (f : Clight.function) (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame)
    (state : runtime_env) : itree eff (runtime_env ⊕ (Option ct_typ × cp_tenv × val)) :=
  let (stmt, k, e, le) := state
  match stmt with
  | Scall target callee args =>
      result <- scall genv ce publics mode frame e le callee args ;;
      Ret (.inl (Sskip, k, e, set_opttemp_alist target result le))
  | Sbuiltin target ef tys args =>
      values <- eval_exprlist_c_mode genv ce e le mode args tys ;;
      result <- extcall genv publics mode frame ef values ;;
      Ret (.inl (Sskip, k, e, set_opttemp_alist target result le))
  | _ => handle_runtime_env_mode genv ce publics f mode state

def run (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
    (f : Clight.function) (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame)
    (state : runtime_env) : itree eff val :=
  result <- ITree.iter (step genv ce publics f mode frame) state ;;
  let (ct, _le, value) := result
  interp_runtime_free_mode ce mode state.2.2.1 ct value

/-- Bind only the named prefix for a variadic definition. Validate the convention
against that prefix before allocating locals; fixed-arity entry stays unchanged.
-/
def function_entry (mode : FailureMode.t) (ce : cp_cenv) (f : Clight.function)
    (args : List val) : itree eff (cp_env × cp_tenv) :=
  match f.fn_callconv.cc_vararg with
  | none => function_entry_c_mode mode ce f args
  | some count =>
      if count = f.fn_params.length ∧ f.fn_params.length ≤ args.length then
        function_entry_c_mode mode ce f (args.take f.fn_params.length)
      else FailureMode.fail mode

def interp_function (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
    (f : Clight.function) (mode : FailureMode.t) (args : List val) : itree eff val :=
  entry <- function_entry mode ce f args ;;
  match f.fn_callconv.cc_vararg with
  | none => run genv ce publics f mode none (f.fn_body, Kstop, entry.1, entry.2)
  | some _ =>
      frame <- VarargsRuntime.setup mode f.fn_params args ;;
      result <- run genv ce publics f mode (some frame) (f.fn_body, Kstop, entry.1, entry.2) ;;
      VarargsRuntime.release mode frame ;;;
      Ret result

theorem function_entry_nonvariadic (mode : FailureMode.t) (ce : cp_cenv)
    (f : Clight.function) (args : List val) (FIXED : f.fn_callconv.cc_vararg = none) :
    function_entry (eff := eff) mode ce f args = function_entry_c_mode mode ce f args := by
  simp only [function_entry, FIXED]

theorem call_body_internal (genv : GEnv.t.{0}) (publics : List String)
    (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame) (f : Clight.function)
    (tys : typelist) (ret : Ctypes.type) (cc : calling_convention)
    (args : List val) (name : String)
    (TYPE : type_of_function f = Tfunction tys ret cc) :
    call_body (eff := eff) genv publics mode frame tys ret cc args name
      (Any.upcast (Gfun (Ctypes.fundef.Internal f) : globdef Clight.fundef Ctypes.type)) =
      FailureMode.ccall mode (fnsig name (fntyp (List val) val)) args := by
  simp only [call_body, Any.upcast_downcast, FailureMode.unwrap, bind_ret_l,
    type_of_fundef, TYPE, if_true]

theorem scall_known (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
    (mode : FailureMode.t) (frame : Option VarargsRuntime.Frame)
    (e : cp_env) (le : cp_tenv) (callee : expr) (args : List expr)
    (b : block) (name : String) (gd : Any.t.{0}) (tys : typelist)
    (ret : Ctypes.type) (cc : calling_convention)
    (CLASS : Cop.classify_fun (typeof callee) = Cop.fun_case_f tys ret cc)
    (CALLEE : eval_expr_c_mode (eff := eff) genv ce e le mode callee =
      Ret (Vptr b Ptrofs.zero))
    (LOOKUP : genv[Nat.pred (Pos.toNat b)]? = some (name, gd)) :
    scall (eff := eff) genv ce publics mode frame e le callee args =
      (values <- eval_call_args_c_mode genv ce e le mode args tys cc ;;
       call_body genv publics mode frame tys ret cc values name gd) := by
  simp only [scall, CLASS, CALLEE, bind_ret_l, LOOKUP, FailureMode.unwrap,
    Ptrofs.eq, wordEq, decide_true, if_true]

end
end ClightPlus.Variadic
