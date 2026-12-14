module
public import ClightPlus.Verification.ClightPlusCallEval
@[expose] public section
namespace ClightPlus.ClightBuiltinCall
open CRIS itreeS Clight Ctypes Clightdefs
open scoped itreeS.ITreeNotations
noncomputable section
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

theorem body genv publics mode tys ty cc values symbol ef tys' ty' cc'
    (TYPE : Tfunction tys' ty' cc' = Tfunction tys ty cc) :
    scall_c_body_main_mode (eff := eff) genv publics mode tys ty cc values symbol
      (Any.upcast (Gfun (Ctypes.fundef.External (F := function) ef tys' ty' cc') :
        globdef Clight.fundef Ctypes.type)) =
      _extcall_c_mode genv publics mode ef values := by
  simp only [scall_c_body_main_mode, Any.upcast_downcast, FailureMode.unwrap,
    bind_ret_l, type_of_fundef, TYPE, if_true]

theorem known_effectful genv ce publics mode le id idx symbol ef tys ty cc tys' ty' cc' args
    (VALID : valid_ident id = true)
    (ID : (CEnv.load_genvenv genv).id2blk (string_of_ident id) = some idx)
    (GD : genv[idx]? = some (symbol, Any.upcast
      (Gfun (Ctypes.fundef.External (F := function) ef tys' ty' cc') : globdef Clight.fundef Ctypes.type)))
    (TYPE : Tfunction tys' ty' cc' = Tfunction tys ty cc) :
    scall_c_mode (eff := eff) genv ce publics mode [] le (Evar id (Tfunction tys ty cc)) args =
      (vs <- eval_exprlist_c_mode genv ce [] le mode args tys ;;
       _extcall_c_mode genv publics mode ef vs) := by
  rw [ClightCallEval.scall_global genv ce publics mode le id idx symbol _ tys ty cc args VALID ID GD]
  simp only [body genv publics mode tys ty cc _ symbol ef tys' ty' cc' TYPE]

theorem known genv ce publics mode le id idx symbol ef tys ty cc tys' ty' cc' args values
    (VALID : valid_ident id = true)
    (ID : (CEnv.load_genvenv genv).id2blk (string_of_ident id) = some idx)
    (GD : genv[idx]? = some (symbol, Any.upcast
      (Gfun (Ctypes.fundef.External (F := function) ef tys' ty' cc') : globdef Clight.fundef Ctypes.type)))
    (TYPE : Tfunction tys' ty' cc' = Tfunction tys ty cc)
    (ARGS : eval_exprlist_c_mode (eff := eff) genv ce [] le mode args tys = Ret values) :
    scall_c_mode (eff := eff) genv ce publics mode [] le (Evar id (Tfunction tys ty cc)) args =
      _extcall_c_mode genv publics mode ef values := by
  rw [known_effectful genv ce publics mode le id idx symbol ef tys ty cc tys' ty' cc' args
    VALID ID GD TYPE, ARGS, bind_ret_l]
/-- Resolve both builtin heads using the caller's exact lookup certificates. -/
macro "clBuiltinHead " id:term:max gd:term:max : tactic => `(tactic|
  (rw [ClightBuiltinCall.known_effectful (ID := $id) (GD := $gd)
      (mode := FailureMode.t.N) (VALID := by rfl) (TYPE := by rfl),
    ClightBuiltinCall.known_effectful (ID := $id) (GD := $gd)
      (mode := FailureMode.t.U) (VALID := by rfl) (TYPE := by rfl)]))

macro "clBuiltinCall " id:term:max gd:term:max values:term:max : tactic => `(tactic|
  (rw [ClightBuiltinCall.known (ID := $id) (GD := $gd) (values := $values)
      (mode := FailureMode.t.N) (VALID := by rfl) (TYPE := by rfl) (ARGS := by rfl),
    ClightBuiltinCall.known (ID := $id) (GD := $gd) (values := $values)
      (mode := FailureMode.t.U) (VALID := by rfl) (TYPE := by rfl) (ARGS := by rfl)]))

end
end ClightPlus.ClightBuiltinCall
