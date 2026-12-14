/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusFungen
public import ClightPlus.Compiler.ClightPlusVariadicFungen
public import ClightPlus.CompCert.Linking
public meta import ClightPlus.Compiler.ClightPlusCompat
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus compilation

Lean port of `compiler/ClightPlusgen.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Std
open Ctypes Clight
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

section Compile

variable {«Σ» : GRA.{1}}

@[rocq_alias get_ce]
def get_ce (prog : Clight.program) : cp_cenv :=
  PTree.elements prog.prog_comp_env

@[rocq_alias def_filter]
def def_filter (gdef : ident × globdef Clight.fundef Ctypes.type) : Bool :=
  match gdef with
  | (_, Gfun fd) =>
      match fd with
      | @Ctypes.fundef.Internal _ _ => true
      | @Ctypes.fundef.External _ .. => false
  | (_, Gvar v) =>
      match classify_init v.gvar_init with
      | Init_definitive _ => true
      | _ => false

@[rocq_alias get_genv]
def get_genv (prog : Clight.program) : GEnv.t.{0} :=
  prog.prog_defs.map fun (id, x) => (Clightdefs.string_of_ident id, x↑)

@[rocq_alias get_module_genv]
def get_module_genv (prog : Clight.program) : GEnv.t.{0} :=
  let defs := prog.prog_defs.filter def_filter
  defs.map fun (id, x) => (Clightdefs.string_of_ident id, x↑)

@[rocq_alias get_public]
def get_public (prog : Clight.program) : List String :=
  prog.prog_public.map Clightdefs.string_of_ident

def get_fnsems_mode (mode : FailureMode.t) (ce : cp_cenv) (genv : GEnv.t.{0}) («public» : List String) :
    List (ident × globdef Clight.fundef Ctypes.type) → fnsemmap.{0} «Σ»
  | [] => ∅
  | (gn, Gfun fd) :: defs' =>
      match fd with
      | @Ctypes.fundef.Internal _ f =>
          PartialMap.insert ((get_fnsems_mode (mode := mode)) ce genv «public» defs')
            (fname.funid (Clightdefs.string_of_ident gn))
            (some
              (msk_real (msk_scp [] msk_true),
                (none,
                  FailureMode.cfun mode (E := crisE.{0} «Σ») (fntyp (List val) val)
                    (Variadic.interp_function genv ce «public» f mode))))
      | @Ctypes.fundef.External _ .. => (get_fnsems_mode (mode := mode)) ce genv «public» defs'
  | _ :: defs' => (get_fnsems_mode (mode := mode)) ce genv «public» defs'

/-- Legacy U interface. -/
@[rocq_alias get_fnsems]
def get_fnsems := legacy_eta% (get_fnsems_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations get_fnsems via get_fnsems_mode

private theorem get_fnsems_lookup_mask_mode (mode : FailureMode.t) (ce : cp_cenv) (genv : GEnv.t.{0})
    («public» : List String)
    (defs : List (ident × globdef Clight.fundef Ctypes.type))
    {fno : fname} {x : fnsem_type.{0} «Σ»} :
    PartialMap.get? ((get_fnsems_mode (mode := mode) («Σ» := «Σ»)) ce genv «public» defs) fno =
        some (some x) →
      x.1 = msk_real (msk_scp [] msk_true) := by
  intro hx
  induction defs with
  | nil =>
      change PartialMap.get? (∅ : fnsemmap.{0} «Σ») fno = some (some x) at hx
      rw [Iris.Std.lookup_empty] at hx
      cases hx
  | cons hd defs ih =>
      rcases hd with ⟨gn, gd⟩
      cases gd with
      | Gvar v =>
          apply ih
          simpa [get_fnsems_mode] using hx
      | Gfun fd =>
          cases fd with
          | Internal f =>
              simp only [get_fnsems_mode] at hx
              rw [Iris.Std.lookup_insert_Some] at hx
              rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
              · injection hx with hx
                subst x
                rfl
              · exact ih hx
          | External ef args res cc =>
              apply ih
              simpa [get_fnsems_mode] using hx

def compile_mode (mode : FailureMode.t) (prog : Clight.program) (genv : GEnv.t.{0}) (ce : cp_cenv)
    («public» : List String) : SMod.t.{0} «Σ» :=
  { scopes := []
    fnsems := (get_fnsems_mode (mode := mode)) ce genv «public» prog.prog_defs
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          ((get_fnsems_mode (mode := mode) («Σ» := «Σ»)) ce genv «public» prog.prog_defs) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := (get_fnsems_lookup_mask_mode (mode := mode)) ce genv «public»
                prog.prog_defs hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [msk_real, msk_scp] at hmaskEvent
                exact (of_decide_eq_true hmaskEvent).elim
              · intro k hmaskEvent
                simp [msk_real, msk_scp] at hmaskEvent
                exact (of_decide_eq_true hmaskEvent).elim
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{0}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

/-- Legacy U interface. -/
@[rocq_alias compile]
def compile := legacy_eta% (compile_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations compile via compile_mode
end Compile

namespace InitI

section Mod

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

def is_int_mode (mode : FailureMode.t) (v : val) : itree (crisE.{0} «Σ») Any.t.{0} :=
  match v with
  | Vint _ => Ret (v↑ : Any.t.{0})
  | _ => FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias InitI.is_int]
def is_int := legacy_eta% (is_int_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations is_int via is_int_mode

def Init_fun_mode (mode : FailureMode.t) (prog : Clight.program) :
    GEnv.t.{0} → Any.t.{0} → itree (crisE.{0} «Σ») Any.t.{0} :=
  fun genv _ =>
    i <- (FailureMode.unwrap mode ((CEnv.load_genvenv genv).id2blk
      (Clightdefs.string_of_ident prog.prog_main))) ;;
    pair <- (FailureMode.unwrap mode (genv[i]?)) ;;
    let (_, gdAny) := pair
    gd <- (FailureMode.unwrap mode (Any.downcast (T := globdef Clight.fundef Ctypes.type) gdAny)) ;;
    fd <- (FailureMode.unwrap mode (match gd with | Gfun fd => some fd | _ => none)) ;;
    if Clight.type_of_fundef fd =
        Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default then
      FailureMode.ccall mode MemName.init_mem (get_public prog) ;;;
      v <- (match fd with
        | Ctypes.fundef.Internal _ =>
            FailureMode.ccall mode
              (fnsig (Clightdefs.string_of_ident prog.prog_main)
                (fntyp (List val) val)) ([] : List val)
        | Ctypes.fundef.External ef _ _ _ =>
            (_extcall_c_mode (mode := mode)) genv (get_public prog) ef ([] : List val)) ;;
      (is_int_mode (mode := mode)) v
    else FailureMode.fail mode

/-- Legacy U interface. -/
@[rocq_alias InitI.Init_fun]
def Init_fun := legacy_eta% (Init_fun_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations Init_fun via Init_fun_mode

def Mod_mode (mode : FailureMode.t) (prog : Clight.program) (genv : GEnv.t.{0}) : SMod.t.{0} «Σ» :=
  { scopes := []
    fnsems := PartialMap.singleton fname.entry
      (some
        (msk_real (msk_scp [] msk_true),
          (none, (Init_fun_mode (mode := mode)) prog genv)))
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          (PartialMap.singleton fname.entry
            (some
              (msk_real (msk_scp [] msk_true),
                (none, (Init_fun_mode (mode := mode) («Σ» := «Σ»)) prog genv))) :
            fnsemmap.{0} «Σ») fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              rw [Iris.Std.lookup_singleton_Some] at hlookup
              rcases hlookup with ⟨_, hy⟩
              injection hy with hy
              subst y
              constructor
              · intro k v hmaskEvent
                simp [msk_real, msk_scp] at hmaskEvent
                exact (of_decide_eq_true hmaskEvent).elim
              · intro k hmaskEvent
                simp [msk_real, msk_scp] at hmaskEvent
                exact (of_decide_eq_true hmaskEvent).elim
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{0}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

/-- Legacy U interface. -/
@[rocq_alias InitI.Mod]
def Mod := legacy_eta% (Mod_mode (mode := .U) («Σ» := «Σ»))

legacy_u_equations Mod via Mod_mode

def t_mode (mode : FailureMode.t) (prog : Clight.program) (genv : GEnv.t.{0}) : CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{0} «Σ»)
    ((Mod_mode (mode := mode)) prog genv)

/-- Legacy U interface. -/
@[rocq_alias InitI.t]
def t := legacy_eta% (t_mode (Γ := Γ) (α := α) (β := β) (τ := τ) (mode := .U) («Σ» := «Σ»))

legacy_u_equations t via t_mode

end Mod

end InitI

end

end ClightPlus
