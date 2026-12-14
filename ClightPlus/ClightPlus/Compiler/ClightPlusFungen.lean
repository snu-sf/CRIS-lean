/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.Tactics
public import ClightPlus.Compiler.ClightPlusExprgen
public import ClightPlus.CompCert.Builtins
public meta import ClightPlus.Compiler.ClightPlusCompat
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Clight function interpreter

Lean port of `compiler/ClightPlusFungen.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Std
open Ctypes Clight Cop
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace ExtCallName

@[rocq_alias ExtCallName.external_call]
def external_call : fnsig_t (String × signature × List val) val :=
  fnsig "ExtMod.external_call" (fntyp (String × signature × List val) val)

@[rocq_alias ExtCallName.inline_asm]
def inline_asm : fnsig_t (String × signature × List val) val :=
  fnsig "ExtMod.inline_asm" (fntyp (String × signature × List val) val)

end ExtCallName

namespace ExtI

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

def mask : emask.{0} «Σ» :=
  msk_real (msk_scp [] msk_true)

def fnsems_mode (mode : FailureMode.t)
    (itr_extcall : String × signature × List val → itree (crisE.{0} «Σ») val)
    (itr_inline : String × signature × List val → itree (crisE.{0} «Σ») val) :
    fnsemmap.{0} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name ExtCallName.external_call),
        some (mask, (none,
          FailureMode.cfun mode (E := crisE.{0} «Σ») ExtCallName.external_call itr_extcall))),
     (fname.funid (fn_name ExtCallName.inline_asm),
        some (mask, (none,
          FailureMode.cfun mode (E := crisE.{0} «Σ») ExtCallName.inline_asm itr_inline)))]

/-- Legacy U interface. -/
@[rocq_alias ExtI.fnsems]
def fnsems := legacy_eta% (fnsems_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations fnsems via fnsems_mode

private theorem fnsems_lookup_mask_mode (mode : FailureMode.t)
    (itr_extcall : String × signature × List val → itree (crisE.{0} «Σ») val)
    (itr_inline : String × signature × List val → itree (crisE.{0} «Σ») val)
    {fno : fname} {x : fnsem_type.{0} «Σ»} :
    PartialMap.get? ((fnsems_mode (mode := mode)) itr_extcall itr_inline) fno = some (some x) →
      x.1 = mask («Σ» := «Σ») := by
  intro hx
  unfold fnsems_mode at hx
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  change PartialMap.get? (∅ : fnsemmap.{0} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

def Mod_mode (mode : FailureMode.t)
    (itr_extcall : String × signature × List val → itree (crisE.{0} «Σ») val)
    (itr_inline : String × signature × List val → itree (crisE.{0} «Σ») val) :
    SMod.t.{0} «Σ» :=
  { scopes := []
    fnsems := (fnsems_mode (mode := mode)) itr_extcall itr_inline
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? ((fnsems_mode (mode := mode)) itr_extcall itr_inline) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := (fnsems_lookup_mask_mode (mode := mode)) itr_extcall itr_inline hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [mask, msk_real, msk_scp] at hmaskEvent
                exact (of_decide_eq_true hmaskEvent).elim
              · intro k hmaskEvent
                simp [mask, msk_real, msk_scp] at hmaskEvent
                exact (of_decide_eq_true hmaskEvent).elim
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{0}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _ k v hv
      rw [Iris.Std.lookup_empty] at hv
      cases hv }

/-- Legacy U interface. -/
@[rocq_alias ExtI.Mod]
def Mod := legacy_eta% (Mod_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations Mod via Mod_mode

def t_mode (mode : FailureMode.t)
    (itr_extcall : String × signature × List val → itree (crisE.{0} «Σ») val)
    (itr_inline : String × signature × List val → itree (crisE.{0} «Σ») val) :
    CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{0} «Σ»)
    ((Mod_mode (mode := mode)) itr_extcall itr_inline)

/-- Legacy U interface. -/
@[rocq_alias ExtI.t]
def t := legacy_eta% (t_mode (Γ := Γ) (α := α) (β := β) (τ := τ) (mode := .U) («Σ» := «Σ»))

legacy_u_equations t via t_mode

def Default_mode (mode : FailureMode.t) : CRIS.Mod.t.{0} «Σ» :=
  (t_mode (mode := mode) (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))
    (fun _ => triggerUB) (fun _ => triggerUB)

/-- Legacy U interface. -/
@[rocq_alias ExtI.Default]
def Default := legacy_eta% (Default_mode (Γ := Γ) (α := α) (β := β) (τ := τ) (mode := .U) («Σ» := «Σ»))

legacy_u_equations Default via Default_mode
end ExtI

@[rocq_alias type_eq_comp]
def type_eq_comp (ty1 ty2 : Ctypes.type) : Decidable (ty1 = ty2) := inferInstance

@[rocq_alias typelist_eq_comp]
def typelist_eq_comp (tyl1 tyl2 : Ctypes.typelist) : Decidable (tyl1 = tyl2) := inferInstance

section Interp

variable {eff : CRIS.iEvent.{0}}
variable [callE.{0} -< eff] [coreE.{0} -< eff]

variable (genv : CRIS.GEnv.t.{0})
variable (ce : cp_cenv)
variable (publics : List String)

@[rocq_alias runtime_env]
abbrev runtime_env := Clight.statement × Clight.cont × cp_env × cp_tenv

variable (f : Clight.function)

def ChooseORStuck_mode (mode : FailureMode.t) {A : Type} (P : A → Prop) : itree eff A :=
  FailureMode.guard mode (E := eff) (∃ x, P x) ;;;
  chosen <- trigger (E := coreE.{0}) (F := eff)
    (ULift.{1,0} {x : A // P x})
    (coreE.Choose (ULift.{1,0} {x : A // P x})) ;;
  Ret chosen.down.val

/-- Legacy U interface. -/
@[rocq_alias ChooseORStuck]
def ChooseORStuck {A : Type} := legacy_eta% (ChooseORStuck_mode (A := A) (mode := .U) (eff := eff))

legacy_u_equations ChooseORStuck via ChooseORStuck_mode

@[rocq_alias eventval_match_plus]
inductive eventval_match_plus : eventval → typ → val → Prop where
  | ev_matchp_int (i : int) : eventval_match_plus (EVint i) ClightPlus.typ.Tint (Vint i)
  | ev_matchp_long (i : int64) : eventval_match_plus (EVlong i) ClightPlus.typ.Tlong (Vlong i)
  | ev_matchp_float (fv : float) : eventval_match_plus (EVfloat fv) ClightPlus.typ.Tfloat (Vfloat fv)
  | ev_matchp_single (fv : float32) : eventval_match_plus (EVsingle fv) Tsingle (Vsingle fv)
  | ev_matchp_ptr (id : String) (b : block) (ofs : ptrofs) :
      (CEnv.load_genvenv genv).blk2id (Nat.pred (Pos.toNat b)) = some id →
      id ∈ publics →
      eventval_match_plus (EVptr_global (Clightdefs.ident_of_string id) ofs) Tptr (Vptr b ofs)

@[rocq_alias eventval_list_match_plus]
abbrev eventval_list_match_plus := Forall3 (eventval_match_plus genv publics)

def _triggerIO_c {O : Type} (fn : String) (args : O) : itree eff Unit :=
  trigger (E := coreE.{0}) (F := eff) (CRIS.EventUnit.{0})
    (coreE.IO (O := ULift.{1,0} O) (I := CRIS.EventUnit.{0}) fn (ULift.up args)) ;;;
  Ret ()

def _extcall_c_mode (mode : FailureMode.t) (ef : external_function) (vargs : List val) : itree eff val :=
  match ef with
  | EF_external fn sig => FailureMode.ccall mode ExtCallName.external_call (fn, sig, vargs)
  | EF_builtin fn sig =>
      match lookup_builtin_function fn sig with
      | some bf => (FailureMode.unwrap mode (builtin_function_sem bf vargs))
      | none => FailureMode.ccall mode ExtCallName.external_call (fn, sig, vargs)
  | EF_runtime fn sig =>
      match lookup_builtin_function fn sig with
      | some bf => (FailureMode.unwrap mode (builtin_function_sem bf vargs))
      | none => FailureMode.ccall mode ExtCallName.external_call (fn, sig, vargs)
  | EF_vload chunk =>
      match vargs with
      | [addr] =>
          ptr <- FailureMode.ccall mode MemName.get_valid_ptr addr ;;
          let (b', ofs') := ptr
          pair <- (FailureMode.unwrap mode (genv[Nat.pred (Pos.toNat b')]?)) ;;
          let (_gsym, gdAny) := pair
          gd <- (FailureMode.unwrap mode (Any.downcast (T := globdef Clight.fundef Ctypes.type) gdAny)) ;;
          if match gd with | Gfun _ => false | Gvar v => v.gvar_volatile then
            id <- (FailureMode.unwrap mode ((CEnv.load_genvenv genv).blk2id (Nat.pred (Pos.toNat b')))) ;;
            evv <- (ChooseORStuck_mode (mode := mode))
              (fun evv : eventval × val =>
                eventval_match_plus genv publics evv.1 (type_of_chunk chunk) evv.2) ;;
            let (ev, v) := evv
            _triggerIO_c (eff := eff) "compcert::vload"
              (chunk, Clightdefs.ident_of_string id, ofs', ev) ;;;
            Ret (Val.load_result chunk v)
          else
            FailureMode.ccall mode MemName.load (chunk, Vptr b' ofs')
      | _ => FailureMode.fail mode
  | EF_vstore chunk =>
      match vargs with
      | [addr, v] =>
          ptr <- FailureMode.ccall mode MemName.get_valid_ptr addr ;;
          let (b', ofs') := ptr
          pair <- (FailureMode.unwrap mode (genv[Nat.pred (Pos.toNat b')]?)) ;;
          let (_gsym, gdAny) := pair
          gd <- (FailureMode.unwrap mode (Any.downcast (T := globdef Clight.fundef Ctypes.type) gdAny)) ;;
          if match gd with | Gfun _ => false | Gvar gv => gv.gvar_volatile then
            id <- (FailureMode.unwrap mode ((CEnv.load_genvenv genv).blk2id (Nat.pred (Pos.toNat b')))) ;;
            ev <- (ChooseORStuck_mode (mode := mode))
              (fun ev => eventval_match_plus genv publics ev (type_of_chunk chunk)
                (Val.load_result chunk v)) ;;
            _triggerIO_c (eff := eff) "compcert::vstore"
              (chunk, Clightdefs.ident_of_string id, ofs', ev) ;;;
            Ret Vundef
          else
            FailureMode.ccall mode MemName.store (chunk, Vptr b' ofs', v) ;;;
            Ret Vundef
      | _ => FailureMode.fail mode
  | EF_malloc => FailureMode.ccall mode MemName.malloc vargs
  | EF_free => FailureMode.ccall mode MemName.free vargs
  | EF_memcpy sz al => FailureMode.ccall mode MemName.memcpy (al, sz, vargs)
  | EF_annot _kind txt targs =>
      args <- (ChooseORStuck_mode (mode := mode))
        (fun args => eventval_list_match_plus genv publics args targs vargs) ;;
      _triggerIO_c (eff := eff) "compcert::annot" (txt, args) ;;;
      Ret Vundef
  | EF_annot_val _kind txt targ =>
      match vargs with
      | [varg] =>
          arg <- (ChooseORStuck_mode (mode := mode))
            (fun arg => eventval_match_plus genv publics arg targ varg) ;;
          _triggerIO_c (eff := eff) "compcert::annot" (txt, [arg]) ;;;
          Ret varg
      | _ => FailureMode.fail mode
  | EF_inline_asm txt sig _clb => FailureMode.ccall mode ExtCallName.inline_asm (txt, sig, vargs)
  | EF_debug _kind _txt _targs => Ret Vundef
  | EF_capture => FailureMode.ccall mode MemName.capture vargs

/-! Volatile accesses to invocation-local stack blocks.  CompCert's ordinary
    volatile path first looks up a global-table entry, which is unavailable for
    fresh stack allocations used by constant-time barriers.  Keep the checked
    pointer validation and memory contracts, and use the event path only when
    the resolved block is an actual volatile global. -/

def volatileDefinition : globdef Clight.fundef Ctypes.type → Bool
  | Gfun _ => false
  | Gvar gv => gv.gvar_volatile

def classifyVolatile (genv : GEnv.t.{0}) (mode : FailureMode.t) (b : block) : itree eff Bool :=
  match genv[Nat.pred (Pos.toNat b)]? with
  | none => Ret false
  | some (_,gdAny) =>
      gd <- FailureMode.unwrap mode (Any.downcast (T := globdef Clight.fundef Ctypes.type) gdAny) ;;
      Ret (volatileDefinition gd)

def loadVolatile (genv : GEnv.t.{0}) (publics : List String) (mode : FailureMode.t)
    (chunk : memory_chunk) (b : block) (ofs : ptrofs) : itree eff val :=
  volatile <- classifyVolatile genv mode b ;;
  if volatile then
    id <- FailureMode.unwrap mode ((CEnv.load_genvenv genv).blk2id (Nat.pred (Pos.toNat b))) ;;
    evv <- ChooseORStuck_mode (mode := mode)
      (fun evv : eventval × val => eventval_match_plus genv publics evv.1 (type_of_chunk chunk) evv.2) ;;
    _triggerIO_c "compcert::vload" (chunk,Clightdefs.ident_of_string id,ofs,evv.1) ;;;
    Ret (Val.load_result chunk evv.2)
  else FailureMode.ccall mode MemName.load (chunk,Vptr b ofs)

def storeVolatile (genv : GEnv.t.{0}) (publics : List String) (mode : FailureMode.t)
    (chunk : memory_chunk) (b : block) (ofs : ptrofs) (v : val) : itree eff val :=
  volatile <- classifyVolatile genv mode b ;;
  if volatile then
    id <- FailureMode.unwrap mode ((CEnv.load_genvenv genv).blk2id (Nat.pred (Pos.toNat b))) ;;
    ev <- ChooseORStuck_mode (mode := mode)
      (fun ev => eventval_match_plus genv publics ev (type_of_chunk chunk)
        (Val.load_result chunk v)) ;;
    _triggerIO_c "compcert::vstore" (chunk,Clightdefs.ident_of_string id,ofs,ev) ;;;
    Ret Vundef
  else FailureMode.ccall mode MemName.store (chunk,Vptr b ofs,v) ;;; Ret Vundef

def volatile_extcall (genv : GEnv.t.{0}) (publics : List String) (mode : FailureMode.t)
    (ef : external_function) (args : List val) : itree eff val :=
  match ef,args with
  | EF_vload chunk,[addr] =>
      p <- FailureMode.ccall mode MemName.get_valid_ptr addr ;;
      loadVolatile genv publics mode chunk p.1 p.2
  | EF_vstore chunk,[addr,v] =>
      p <- FailureMode.ccall mode MemName.get_valid_ptr addr ;;
      storeVolatile genv publics mode chunk p.1 p.2 v
  | _,_ => _extcall_c_mode genv publics mode ef args

/-- Legacy U interface. -/
@[rocq_alias _extcall_c]
def _extcall_c := legacy_eta% (_extcall_c_mode (mode := .U) (eff := eff))

legacy_u_equations _extcall_c via _extcall_c_mode

def scall_c_body_main_mode (mode : FailureMode.t) (tyargs : Ctypes.typelist) (tyres : Ctypes.type)
    (cconv : calling_convention) (vargs : List val) (gsym : String) (gdAny : Any.t.{0}) :
    itree eff val :=
  gd <- (FailureMode.unwrap mode (Any.downcast (T := globdef Clight.fundef Ctypes.type) gdAny)) ;;
  fd <- (FailureMode.unwrap mode (match gd with | Gfun fd => some fd | _ => none)) ;;
  if Clight.type_of_fundef fd = Ctypes.Tfunction tyargs tyres cconv then
    match fd with
    | Ctypes.fundef.Internal _ =>
        FailureMode.ccall mode (fnsig gsym (fntyp (List val) val)) vargs
    | Ctypes.fundef.External ef _ _ _ => (_extcall_c_mode (mode := mode)) genv publics ef vargs
  else FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias scall_c_body_main]
def scall_c_body_main := legacy_eta% (scall_c_body_main_mode (mode := .U) (eff := eff))

legacy_u_equations scall_c_body_main via scall_c_body_main_mode

def scall_c_body_mode (mode : FailureMode.t) (e : cp_env) (le : cp_tenv) (a : Clight.expr) (al : List Clight.expr)
    (cls : Cop.classify_fun_cases) : itree eff val :=
  match cls with
  | Cop.fun_case_f tyargs tyres cconv =>
      vf <- (eval_expr_c_mode (mode := mode)) genv ce e le a ;;
      vargs <- (eval_exprlist_c_mode (mode := mode)) genv ce e le al tyargs ;;
      match vf with
      | Vptr b ofs =>
          if Ptrofs.eq ofs Ptrofs.zero then
            pair <- (FailureMode.unwrap mode (genv[Nat.pred (Pos.toNat b)]?)) ;;
            (scall_c_body_main_mode (mode := mode)) genv publics tyargs tyres cconv vargs pair.1 pair.2
          else FailureMode.fail mode
      | _ => FailureMode.fail mode
  | Cop.fun_default => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias scall_c_body]
def scall_c_body := legacy_eta% (scall_c_body_mode (mode := .U) (eff := eff))

legacy_u_equations scall_c_body via scall_c_body_mode

def scall_c_mode (mode : FailureMode.t) (e : cp_env) (le : cp_tenv) (a : Clight.expr) (al : List Clight.expr) :
    itree eff val :=
  (scall_c_body_mode (mode := mode)) genv ce publics e le a al (Cop.classify_fun (Clight.typeof a))

/-- Legacy U interface. -/
@[rocq_alias scall_c]
def scall_c := legacy_eta% (scall_c_mode (mode := .U) (eff := eff))

legacy_u_equations scall_c via scall_c_mode

def free_list_aux_mode (mode : FailureMode.t) : List (block × _root_.Int) → itree eff Unit
  | [] => Ret ()
  | (b, sz) :: l' =>
      FailureMode.ccall mode MemName.sfree (some b, sz) ;;;
      (free_list_aux_mode (mode := mode)) l'

/-- Legacy U interface. -/
@[rocq_alias free_list_aux]
def free_list_aux := legacy_eta% (free_list_aux_mode (mode := .U) (eff := eff))

legacy_u_equations free_list_aux via free_list_aux_mode

@[rocq_alias ct_typ]
inductive ct_typ : Type where
  | ct_proceed
  | ct_break
  | ct_continue
  deriving DecidableEq, Repr

export ct_typ (ct_proceed ct_break ct_continue)

def handle_runtime_env_mode (mode : FailureMode.t) (re : runtime_env) :
    itree eff (runtime_env ⊕ (Option ct_typ × cp_tenv × val)) :=
  let (s, k, e, le) := re
  match s with
  | Sassign a1 a2 =>
      vp <- (eval_lvalue_c_mode (mode := mode)) genv ce e le a1 ;;
      v <- (eval_expr_c_mode (mode := mode)) genv ce e le a2 ;;
      v' <- (sem_cast_c_mode (mode := mode)) v (Clight.typeof a2) (Clight.typeof a1) ;;
      (assign_loc_c_mode (mode := mode)) ce (Clight.typeof a1) vp v' ;;;
      Ret (Sum.inl (Sskip, k, e, le))
  | Sset id a =>
      v <- (eval_expr_c_mode (mode := mode)) genv ce e le a ;;
      Ret (Sum.inl (Sskip, k, e, alist_add id v le))
  | Ssequence s1 s2 => Ret (Sum.inl (s1, Kseq s2 k, e, le))
  | Sifthenelse a s1 s2 =>
      v <- (eval_expr_c_mode (mode := mode)) genv ce e le a ;;
      b <- (bool_val_c_mode (mode := mode)) v (Clight.typeof a) ;;
      Ret (Sum.inl (if b then s1 else s2, k, e, le))
  | Sloop s1 s2 => Ret (Sum.inl (s1, Kloop1 s1 s2 k, e, le))
  | Sswitch a sl =>
      v <- (eval_expr_c_mode (mode := mode)) genv ce e le a ;;
      n <- (FailureMode.unwrap mode (Cop.sem_switch_arg v (Clight.typeof a))) ;;
      Ret (Sum.inl
        (Clight.seq_of_labeled_statement (Clight.select_switch n sl), Kswitch k, e, le))
  | Slabel _ s => Ret (Sum.inl (s, k, e, le))
  | Sgoto lbl =>
      sk <- (FailureMode.unwrap mode (Clight.find_label lbl f.fn_body Kstop)) ;;
      Ret (Sum.inl (sk.1, sk.2, e, le))
  | Sskip =>
      match k with
      | Kseq s' k' => Ret (Sum.inl (s', k', e, le))
      | Kloop1 s1 s2 k' => Ret (Sum.inl (s2, Kloop2 s1 s2 k', e, le))
      | Kloop2 s1 s2 k' => Ret (Sum.inl (Sloop s1 s2, k', e, le))
      | Kswitch k' => Ret (Sum.inl (Sskip, k', e, le))
      | Kstop => Ret (Sum.inr (none, le, Vundef))
      | Kcall _ _ _ _ _ => Ret (Sum.inr (some ct_proceed, le, Vundef))
  | Scontinue =>
      match k with
      | Kseq _ k' => Ret (Sum.inl (Scontinue, k', e, le))
      | Kloop1 s1 s2 k' => Ret (Sum.inl (s2, Kloop2 s1 s2 k', e, le))
      | Kloop2 _ _ _ => FailureMode.fail mode
      | Kswitch k' => Ret (Sum.inl (Scontinue, k', e, le))
      | Kstop => FailureMode.fail mode
      | Kcall _ _ _ _ _ => Ret (Sum.inr (some ct_continue, le, Vundef))
  | Sbreak =>
      match k with
      | Kseq _ k' => Ret (Sum.inl (Sbreak, k', e, le))
      | Kloop1 _ _ k' => Ret (Sum.inl (Sskip, k', e, le))
      | Kloop2 _ _ k' => Ret (Sum.inl (Sskip, k', e, le))
      | Kswitch k' => Ret (Sum.inl (Sskip, k', e, le))
      | Kstop => FailureMode.fail mode
      | Kcall _ _ _ _ _ => Ret (Sum.inr (some ct_break, le, Vundef))
  | Sreturn opta =>
      match opta with
      | some a =>
          v <- (eval_expr_c_mode (mode := mode)) genv ce e le a ;;
          v' <- (sem_cast_c_mode (mode := mode)) v (Clight.typeof a) f.fn_return ;;
          Ret (Sum.inr (none, le, v'))
      | none => Ret (Sum.inr (none, le, Vundef))
  | Scall optid a al =>
      v <- (scall_c_mode (mode := mode)) genv ce publics e le a al ;;
      Ret (Sum.inl (Sskip, k, e, set_opttemp_alist optid v le))
  | Sbuiltin optid ef tyargs al =>
      vargs <- (eval_exprlist_c_mode (mode := mode)) genv ce e le al tyargs ;;
      v <- (_extcall_c_mode (mode := mode)) genv publics ef vargs ;;
      Ret (Sum.inl (Sskip, k, e, set_opttemp_alist optid v le))

/-- Legacy U interface. -/
@[rocq_alias handle_runtime_env]
def handle_runtime_env := legacy_eta% (handle_runtime_env_mode (mode := .U) (eff := eff))

legacy_u_equations handle_runtime_env via handle_runtime_env_mode

def interp_runtime_free_mode (mode : FailureMode.t) (e : cp_env) (ct : Option ct_typ) (v : val) : itree eff val :=
  match ct with
  | none =>
      (free_list_aux_mode (mode := mode))
        (blocks_of_env ce
          (PTree.elements (PTree_Properties.of_list e))) ;;;
      Ret v
  | some _ => triggerNB

/-- Legacy U interface. -/
@[rocq_alias interp_runtime_free]
def interp_runtime_free := legacy_eta% (interp_runtime_free_mode (mode := .U) (eff := eff))

legacy_u_equations interp_runtime_free via interp_runtime_free_mode

def interp_runtime_env_mode (mode : FailureMode.t) (re : runtime_env) : itree eff val :=
  result <- ITree.iter ((handle_runtime_env_mode (mode := mode)) genv ce publics f) re ;;
  let (ct, _le, v) := result
  (interp_runtime_free_mode (mode := mode)) ce re.2.2.1 ct v

/-- Legacy U interface. -/
@[rocq_alias interp_runtime_env]
def interp_runtime_env := legacy_eta% (interp_runtime_env_mode (mode := .U) (eff := eff))

legacy_u_equations interp_runtime_env via interp_runtime_env_mode

variable (function_entry_c : cp_cenv → Clight.function → List val →
  itree eff (cp_env × cp_tenv))

def interp_function_mode (mode : FailureMode.t) (vargs : List val) : itree eff val :=
  entry <- function_entry_c ce f vargs ;;
  (interp_runtime_env_mode (mode := mode)) genv ce publics f (f.fn_body, Kstop, entry.1, entry.2)

/-- Legacy U interface. -/
@[rocq_alias interp_function]
def interp_function := legacy_eta% (interp_function_mode (mode := .U) (eff := eff))

legacy_u_equations interp_function via interp_function_mode

end Interp

section Initialization

variable {eff : CRIS.iEvent.{0}}
variable [callE.{0} -< eff] [coreE.{0} -< eff]

@[rocq_alias id_list_norepet_c]
def id_list_norepet_c (ids : List ident) : Bool := decide ids.Nodup

@[rocq_alias id_list_disjoint_c]
def id_list_disjoint_c (ids1 ids2 : List ident) : Bool :=
  ids1.all (fun id => !(ids2.contains id))

def alloc_variables_c_mode (mode : FailureMode.t) (ce : cp_cenv) (e : cp_env) :
    List (ident × Ctypes.type) → itree eff cp_env
  | [] => Ret e
  | (id, ty) :: vars' =>
      b <- FailureMode.ccall mode MemName.salloc (sizeof ce ty) ;;
      (alloc_variables_c_mode (mode := mode)) ce (alist_add id (b, ty) e) vars'

/-- Legacy U interface. -/
@[rocq_alias alloc_variables_c]
def alloc_variables_c := legacy_eta% (alloc_variables_c_mode (mode := .U) (eff := eff))

legacy_u_equations alloc_variables_c via alloc_variables_c_mode

def bind_parameters_c_mode (mode : FailureMode.t) (ce : cp_cenv) (e : cp_env) :
    List (ident × Ctypes.type) → List val → itree eff Unit
  | [], [] => Ret ()
  | (id, ty) :: xl, v :: vl =>
      binding <- (FailureMode.unwrap mode (alist_find id e)) ;;
      let (b, ty1) := binding
      (if ty = ty1 then Ret () else FailureMode.fail mode) ;;;
      (assign_loc_c_mode (mode := mode)) ce ty (Vptr b Ptrofs.zero) v ;;;
      (bind_parameters_c_mode (mode := mode)) ce e xl vl
  | _, _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias bind_parameters_c]
def bind_parameters_c := legacy_eta% (bind_parameters_c_mode (mode := .U) (eff := eff))

legacy_u_equations bind_parameters_c via bind_parameters_c_mode

def function_entry_c_mode (mode : FailureMode.t) (ce : cp_cenv) (f : Clight.function) (vargs : List val) :
    itree eff (cp_env × cp_tenv) :=
  if id_list_norepet_c (Clight.var_names f.fn_vars) &&
      id_list_norepet_c (Clight.var_names f.fn_params) &&
      id_list_disjoint_c (Clight.var_names f.fn_params) (Clight.var_names f.fn_temps) then
    e <- (alloc_variables_c_mode (mode := mode)) ce [] f.fn_vars ;;
    le <- (FailureMode.unwrap mode (bind_parameter_temps f.fn_params vargs (create_undef_temps f.fn_temps))) ;;
    Ret (e, le)
  else FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias function_entry_c]
def function_entry_c := legacy_eta% (function_entry_c_mode (mode := .U) (eff := eff))

legacy_u_equations function_entry_c via function_entry_c_mode

end Initialization

end

end ClightPlus
