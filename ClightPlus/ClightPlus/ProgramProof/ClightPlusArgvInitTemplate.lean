module
public import ClightPlus.ProgramProof.ClightPlusInitTemplate
public import ClightPlus.Compiler.ClightPlusInitInput
public import ClightPlus.ProgramProof.ClightPlusStartupSpec
@[expose] public section
namespace ClightPlus.ArgvInitTemplate
open CRIS itreeS Iris BI Iris.Std
noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]
variable (prog : Clight.program) (args : Startup.arguments)
variable (pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog)
variable (main : ProgramTemplate.Function («Σ» := «Σ») prog)

def entry_pre : iProp «Σ» :=
  iprop(uninit ((1 : Iris.Std.Qp) / 2) ∗
    (∀ argv, genv_permissions (get_public prog) (get_genv prog) (get_genv prog) Pos.P1 ∗
      equiv_prov Vnullptr Vnullptr m_null ∗ StartupSpec.ArgvStorage args argv ==∗
      ∃ meta_arg : Any.t.{0}, pre main meta_arg ([Vint (Int.repr (Startup.argc args)), argv]↑) ∗
        (∀ ret, post main meta_arg ret ==∗ ⌜∃ i : int, ret = ((Vint i)↑ : Any.t.{0})⌝)))

def spec : fspec.{0} «Σ» :=
  fspec_simple (fun _ : Unit =>
    ((fun _ => entry_pre prog args pre post main),
      (fun ret => iprop(⌜∃ i : int, ret = ((Vint i)↑ : Any.t.{0})⌝))))

def N : SMod.t.{0} «Σ» :=
  ProgramTemplate.singleton fname.entry (spec prog args pre post main)
    (InitI.Init_fun_input («Σ» := «Σ») .N prog (.Argv args) (get_genv prog))

theorem init_cancellable : SMod.cancellable (N («Σ» := «Σ») prog args pre post main) :=
  ProgramTemplate.singleton_cancellable _ _ _
end
end ClightPlus.ArgvInitTemplate
