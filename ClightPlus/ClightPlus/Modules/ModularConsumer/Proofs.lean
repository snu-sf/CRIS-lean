module
public import ClightPlus.Modules.ModularConsumer.Layout
import all Init.Data.String.Defs
public import ClightPlus.Modules.ModularConsumer.Proofs.Function
@[expose] public section
namespace ClightPlus.Modules.ModularConsumer
open CRIS itreeS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [clightmemGS «Σ»]
namespace Proofs
-- Import additional proof and helper files from this module's Proofs/ directory.
theorem completed : Completed (Γ := Γ) (β := β) (τ := τ) := by
  apply IndependentProof.of_functions
  intro env args VALID sp REQ IMPORTS MEMORY fn
  rcases fn with ⟨fn, IN⟩
  change (PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») AST.prog env .N).fnsems fn).isSome = true at IN
  rw [Function.raw_functions] at IN
  by_cases E : fname.funid "consume_shared" = fn
  · subst fn
    have WF : GEnv.wf env.genv := REQ.1
    have BIND : InternalBinding env "read_shared" (Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default) := by
      change Facts.Requirements env at REQ
      unfold Facts.Requirements at REQ
      tauto
    exact Function.main_simulation env sp ⟨WF, BIND⟩ IMPORTS
  · simp only [lookup_insert_ne E, lookup_empty, Option.isSome_none, Bool.false_eq_true] at IN
end Proofs
end
end ClightPlus.Modules.ModularConsumer
