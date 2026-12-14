module
public import ClightPlus.Modules.Argv.Facts
public import ClightPlus.ProgramProof.ClightPlusStartupSpec
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Modules.Argv
open CRIS Iris BI Iris.Std ModuleTemplate StartupSpec
noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]
namespace Contracts
def result (args : Startup.arguments) : _root_.Int :=
  match args with
  | _ :: bytes :: _ => Byte.unsigned (bytes.headD Byte.zero)
  | _ => Startup.argc args

variable (env : Environment) (args : Startup.arguments)
def pre (_ : ModuleTemplate.Function («Σ» := «Σ») AST.prog env) (_ arg : Any.t.{0}) : iProp «Σ» :=
  iprop(∃ argv : val, ⌜arg = ([Vint (Int.repr (Startup.argc args)), argv]↑ : Any.t.{0})⌝ ∗
    ArgvStorage args argv)
def post (_ : ModuleTemplate.Function («Σ» := «Σ») AST.prog env) (_ ret : Any.t.{0}) : iProp «Σ» :=
  iprop(⌜ret = ((Vint (Int.repr (result args)))↑ : Any.t.{0})⌝)

def imports (_env : Environment) (_args : Startup.arguments) : specmap.{0} «Σ» := ∅
def interface : Interface «Σ» where
  prog := AST.prog
  requirements := Facts.Requirements
  pre := pre
  post := post
  imports := imports
end Contracts
end
end ClightPlus.Modules.Argv
