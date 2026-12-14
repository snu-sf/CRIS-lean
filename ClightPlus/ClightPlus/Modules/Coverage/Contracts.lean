module
public import ClightPlus.Modules.Coverage.Facts
public import ClightPlus.ProgramProof.ClightPlusModuleResources
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Modules.Coverage
open CRIS Iris BI Iris.Std ModuleTemplate AST Ctypes Clightdefs
noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]
namespace Contracts
/-- Runtime calls retain their external interpretation in the surrounding environment. -/
def runtime (env : Environment) : Prop :=
  (∃ n : Nat, env.genv[n]? = some ("malloc",
    ((Gfun (Ctypes.fundef.External EF_malloc (Tcons tulong Tnil) (tptr tvoid) cc_default) :
      globdef Clight.fundef Ctypes.type)↑ : Any.t.{0}))) ∧
  (∃ n : Nat, env.genv[n]? = some ("free",
    ((Gfun (Ctypes.fundef.External EF_free (Tcons (tptr tvoid) Tnil) tvoid cc_default) :
      globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})))
def pre (env : Environment) (_args : Startup.arguments) : Conditions («Σ» := «Σ») AST.prog env :=
  fun _ _ arg => iprop(⌜arg = (([] : List val)↑ : Any.t.{0})⌝ ∗
    ⌜runtime env⌝ ∗ GlobalResource env "seed" (Gvar v_seed))
def post (env : Environment) (_args : Startup.arguments) : Conditions («Σ» := «Σ») AST.prog env :=
  fun _ _ ret => iprop(⌜ret = ((Vint (Int.repr 5))↑ : Any.t.{0})⌝)
def imports (_env : Environment) (_args : Startup.arguments) : specmap.{0} «Σ» := ∅
def interface : Interface «Σ» where
  prog := AST.prog
  requirements := Facts.Requirements
  pre := pre
  post := post
  imports := imports
end Contracts
end
end ClightPlus.Modules.Coverage
