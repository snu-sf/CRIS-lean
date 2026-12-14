module
public import ClightPlus.Compiler.ClightPlusgen
public import ClightPlus.Compiler.ClightPlusStartup
@[expose] public section
namespace ClightPlus.InitI
open CRIS itreeS Iris BI Iris.Std
open Ctypes Clight
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

def argv_type : Ctypes.type :=
  Tfunction (Tcons Clightdefs.tint
    (Tcons (Clightdefs.tptr (Clightdefs.tptr Clightdefs.tschar)) Tnil))
    Clightdefs.tint cc_default

def Init_fun_input (mode : FailureMode.t) (prog : Clight.program) (input : Startup.input) :
    GEnv.t.{0} → Any.t.{0} → itree (crisE.{0} «Σ») Any.t.{0} :=
  match input with
  | .Legacy => Init_fun_mode mode prog
  | .Argv args => fun genv _ =>
      i <- FailureMode.unwrap mode ((CEnv.load_genvenv genv).id2blk
        (Clightdefs.string_of_ident prog.prog_main)) ;;
      pair <- FailureMode.unwrap mode (genv[i]?) ;;
      let (_, gdAny) := pair
      gd <- FailureMode.unwrap mode (Any.downcast (T := globdef Clight.fundef Ctypes.type) gdAny) ;;
      fd <- FailureMode.unwrap mode (match gd with
        | Gfun (Ctypes.fundef.Internal fd) => some fd | _ => none) ;;
      if Clight.type_of_function fd = argv_type then
        FailureMode.ccall mode MemName.init_mem (get_public prog) ;;;
        argv <- Startup.construct mode args ;;
        v <- FailureMode.ccall mode
          (fnsig (Clightdefs.string_of_ident prog.prog_main) (fntyp (List val) val)) argv ;;
        is_int_mode mode v
      else FailureMode.fail mode

/-- Pure dispatch follows the actual internal main signature. -/
def main_input (prog : Clight.program) (args : Startup.arguments)
    (genv : GEnv.t.{0}) : Option Startup.input :=
  match (CEnv.load_genvenv genv).id2blk (Clightdefs.string_of_ident prog.prog_main) with
  | none => none
  | some idx => match genv[idx]? with
    | none => none
    | some (_, gdAny) => match Any.downcast (T := globdef Clight.fundef Ctypes.type) gdAny with
      | some (Gfun (Ctypes.fundef.Internal fd)) =>
          if Clight.type_of_function fd = Tfunction Tnil type_int32s cc_default then
            some .Legacy
          else if Clight.type_of_function fd = argv_type then some (.Argv args) else none
      | _ => none

def Init_fun_args (mode : FailureMode.t) (prog : Clight.program)
    (args : Startup.arguments) (genv : GEnv.t.{0}) :
    Any.t.{0} → itree (crisE.{0} «Σ») Any.t.{0} :=
  match main_input prog args genv with
  | some input => Init_fun_input mode prog input genv
  | none => fun _ => FailureMode.fail mode

def entry_module (body : Any.t.{0} → itree (crisE.{0} «Σ») Any.t.{0}) : SMod.t.{0} «Σ» :=
  { scopes := []
    fnsems := PartialMap.singleton fname.entry
      (some
        (msk_real (msk_scp [] msk_true),
          (none, body)))
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          (PartialMap.singleton fname.entry
            (some
              (msk_real (msk_scp [] msk_true),
                (none, body))) :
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

def Mod_input (mode : FailureMode.t) (prog : Clight.program) (input : Startup.input)
    (genv : GEnv.t.{0}) : SMod.t.{0} «Σ» :=
  entry_module (Init_fun_input mode prog input genv)

def t_input (mode : FailureMode.t) (prog : Clight.program) (input : Startup.input)
    (genv : GEnv.t.{0}) : CRIS.Mod.t.{0} «Σ» :=
  match input with
  | .Legacy => t_mode (Γ := Γ) (β := β) (τ := τ) mode prog genv
  | .Argv _ => SMod.to_mod (Γ := Γ) (β := β) ∅ (Mod_input mode prog input genv)

def Mod_args (mode : FailureMode.t) (prog : Clight.program) (args : Startup.arguments)
    (genv : GEnv.t.{0}) : SMod.t.{0} «Σ» :=
  entry_module (Init_fun_args mode prog args genv)

def t_args (mode : FailureMode.t) (prog : Clight.program) (args : Startup.arguments)
    (genv : GEnv.t.{0}) : CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (β := β) ∅ (Mod_args mode prog args genv)

theorem legacy_compatible (mode : FailureMode.t) (prog : Clight.program) (genv : GEnv.t.{0}) :
    t_input (Γ := Γ) (β := β) (τ := τ) mode prog .Legacy genv =
      t_mode (Γ := Γ) (β := β) (τ := τ) mode prog genv := rfl

theorem main_input_legacy (prog : Clight.program) (args : Startup.arguments)
    (genv : GEnv.t.{0}) (idx : Nat) (fd : Clight.function)
    (ID : (CEnv.load_genvenv genv).id2blk (Clightdefs.string_of_ident prog.prog_main) = some idx)
    (DEF : genv[idx]? = some (Clightdefs.string_of_ident prog.prog_main,
      ((Gfun (F := Clight.fundef) (V := Ctypes.type) (Ctypes.fundef.Internal fd))↑ : Any.t.{0})))
    (TYP : Clight.type_of_function fd = Tfunction Tnil type_int32s cc_default) :
    main_input prog args genv = some .Legacy := by
  simp [main_input, ID, DEF, Any.upcast_downcast, TYP]

theorem main_input_argv (prog : Clight.program) (args : Startup.arguments)
    (genv : GEnv.t.{0}) (idx : Nat) (fd : Clight.function)
    (ID : (CEnv.load_genvenv genv).id2blk (Clightdefs.string_of_ident prog.prog_main) = some idx)
    (DEF : genv[idx]? = some (Clightdefs.string_of_ident prog.prog_main,
      ((Gfun (F := Clight.fundef) (V := Ctypes.type) (Ctypes.fundef.Internal fd))↑ : Any.t.{0})))
    (TYP : Clight.type_of_function fd = argv_type) :
    main_input prog args genv = some (.Argv args) := by
  simp [main_input, ID, DEF, Any.upcast_downcast, TYP, argv_type]

theorem args_selected (mode : FailureMode.t) (prog : Clight.program)
    (args : Startup.arguments) (genv : GEnv.t.{0}) (input : Startup.input)
    (SELECT : main_input prog args genv = some input) :
    t_args (Γ := Γ) (β := β) (τ := τ) mode prog args genv =
      t_input (Γ := Γ) (β := β) (τ := τ) mode prog input genv := by
  cases input <;> simp only [t_args, Mod_args, Init_fun_args, SELECT, t_input]
  all_goals rfl
end
end ClightPlus.InitI
