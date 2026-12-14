module
public import ClightPlus.Examples.Modular.AST
public import ClightPlus.ProgramProof.ClightPlusModuleResources
@[expose] public section
namespace ClightPlus.ModularExample
open CRIS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]

def pre (env : Environment) (_ arg : Any.t.{0}) : iProp «Σ» :=
  iprop(⌜arg = (([] : List val)↑ : Any.t.{0})⌝ ∗ GlobalResource env "shared" (Gvar AST.v_shared))
def post (_ : Environment) (_ ret : Any.t.{0}) : iProp «Σ» :=
  iprop(∃ n : int, ⌜ret = ((Vint n)↑ : Any.t.{0})⌝)
def contract (env : Environment) : fspec.{0} «Σ» :=
  fspec_simple (fun x : Any.t.{0} => (pre env x, post env x))

def calleeInterface : Interface «Σ» where
  prog := AST.callee
  requirements env := GEnv.wf env.genv
  pre env _ _ := pre env
  post env _ _ := post env
  imports _ _ := ∅

/-- Imported function code stays abstract; only its calling signature is required. -/
def callerRequirements (env : Environment) : Prop :=
  GEnv.wf env.genv ∧ ∃ (n : Nat) (f : Clight.function),
    (CEnv.load_genvenv env.genv).id2blk "read_shared" = some n ∧
    env.genv[n]? = some ("read_shared",
      ((Gfun (Ctypes.fundef.Internal f) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∧
    Clight.type_of_function f = Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default

def callerInterface : Interface «Σ» where
  prog := AST.caller
  requirements := callerRequirements
  pre env _ _ := pre env
  post env _ _ := post env
  imports env _ := (PartialMap.singleton (fname.funid "read_shared")
    (fspec_to_rel (contract env)), false)
end
end ClightPlus.ModularExample
