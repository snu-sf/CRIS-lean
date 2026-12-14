module
public import ClightPlus.ProgramProof.ClightPlusModuleInterface
@[expose] public section
namespace ClightPlus.ModuleTemplate
open CRIS Iris.Std

/-- A binding records a symbol's signature while leaving the implementation abstract. -/
def FunctionBinding (env : Environment) (name : String) (ty : Ctypes.type) : Prop :=
  ∃ (n : Nat) (fd : Clight.fundef),
    (CEnv.load_genvenv env.genv).id2blk name = some n ∧
    env.genv[n]? = some (name, ((Gfun fd : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∧
    Clight.type_of_fundef fd = ty

/-- Variable imports specify their C type without fixing the defining translation unit. -/
def VariableBinding (env : Environment) (name : String) (ty : Ctypes.type) : Prop :=
  ∃ (n : Nat) (v : globvar Ctypes.type),
    (CEnv.load_genvenv env.genv).id2blk name = some n ∧
    env.genv[n]? = some (name, ((Gvar v : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∧
    v.gvar_info = ty

/-- Contract calls resolve to a C body, whose implementation remains abstract. -/
def InternalBinding (env : Environment) (name : String) (ty : Ctypes.type) : Prop :=
  ∃ (n : Nat) (f : Clight.function),
    (CEnv.load_genvenv env.genv).id2blk name = some n ∧
    env.genv[n]? = some (name,
      ((Gfun (Ctypes.fundef.Internal f) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∧
    Clight.type_of_function f = ty

theorem FunctionBinding.internal (env : Environment) (name : String) (ty : Ctypes.type)
    (n : Nat) (f : Clight.function)
    (ID : (CEnv.load_genvenv env.genv).id2blk name = some n)
    (DEF : env.genv[n]? = some (name,
      ((Gfun (Ctypes.fundef.Internal f) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})))
    (TYP : Clight.type_of_function f = ty) : FunctionBinding env name ty :=
  ⟨n, .Internal f, ID, DEF, TYP⟩
end ClightPlus.ModuleTemplate
