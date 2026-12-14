module
public import ClightPlus.Modules.ModularConsumer.Layout
public import ClightPlus.ProofMode.ClightPlusMemTactics
public import ClightPlus.ProofMode.ClightPlusExecution
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Modules.ModularConsumer.Proofs.Function
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode ModuleTemplate
open Ctypes Clight AST
open ClightPlus.ModularExample
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]
variable (env : Environment)

def compiled (mode : FailureMode.t) : fbody.{0} «Σ» :=
  FailureMode.cfun mode (fntyp (List val) val)
    (Variadic.interp_function env.genv env.ce env.publics f_consume_shared mode)

theorem raw_functions (mode : FailureMode.t) :
    (ModuleTemplate.raw («Σ» := «Σ») AST.prog env mode).fnsems =
    PartialMap.insert ∅ (fname.funid "consume_shared")
      (some (msk_real (msk_scp [] msk_true), (none, compiled env mode))) := by
  simp only [ModuleTemplate.raw, compile_mode, AST.prog, AST.global_definitions, Clightdefs.mkprogram, get_fnsems_mode,
    _consume_shared, Clightdefs.string_of_ident_of_string, compiled]

def mainFunction : ModuleTemplate.Function («Σ» := «Σ») AST.prog env :=
  ⟨fname.funid "consume_shared", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions, lookup_insert]; rfl⟩

end
end ClightPlus.Modules.ModularConsumer.Proofs.Function
