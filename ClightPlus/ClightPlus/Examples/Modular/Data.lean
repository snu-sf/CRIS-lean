module
public import ClightPlus.Examples.Modular.Contracts
@[expose] public section
namespace ClightPlus.ModularExample.Data
open CRIS Iris BI Iris.Std ModuleTemplate Ctypes Clightdefs
noncomputable section
def extra : ident := Clightdefs.ident_of_string "extra"
def value : globvar Ctypes.type := ⟨tint, [Init_int32 (Int.repr 42)], false, false⟩
def prog : Clight.program := Clightdefs.mkprogram []
  [(extra, Gvar value)] [extra] AST.main (by
    simp [wf_composites, build_composite_env, add_composite_definitions])
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]
def interface : Interface «Σ» where
  prog := prog
  requirements _ := True
  pre _ _ _ _ _ := iprop(⌜False⌝)
  post _ _ _ _ _ := iprop(⌜False⌝)
  imports _ _ := ∅
variable {Γ : HRA.{1}} {α : GAT.t.{1}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]

theorem module_proof : ModuleProof (Γ := Γ) (β := β) (τ := τ) (interface («Σ» := «Σ»)) := by
  apply ModuleProof.of_functions
  intro env args valid sp req imports locals memory fn
  have IN := fn.property
  change (PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») prog env .N).fnsems fn.val).isSome = true at IN
  simp [ModuleTemplate.raw, prog, Clightdefs.mkprogram, compile_mode, get_fnsems_mode,
    lookup_empty] at IN
end
end ClightPlus.ModularExample.Data
