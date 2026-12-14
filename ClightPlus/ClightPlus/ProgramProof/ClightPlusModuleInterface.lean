module
public import ClightPlus.ProgramProof.ClightPlusContractAdaptation
public import ClightPlus.Compiler.ClightPlusStartup
public import ClightPlus.Mem.ClightPlusMemN
@[expose] public section
namespace ClightPlus.ModuleTemplate
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
noncomputable section
variable {«Σ» : GRA.{1}}

/-- Contracts and environmental requirements can be shared without importing proofs.
`imports` names contracts required from other units. Local and memory contracts are
required separately, so every internal function participates in cancellation. -/
structure Interface («Σ» : GRA.{1}) [clightmemGS «Σ»] where
  prog : Clight.program
  requirements : Environment → Prop
  pre : (env : Environment) → Startup.arguments → Conditions («Σ» := «Σ») prog env
  post : (env : Environment) → Startup.arguments → Conditions («Σ» := «Σ») prog env
  imports : Environment → Startup.arguments → specmap.{0} «Σ»

variable [clightmemGS «Σ»]
variable {Γ : HRA.{1}} {α : GAT.t.{1}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]

/-- A completed proof is independent of the set and order of linked modules. -/
def ModuleProof (unit : Interface «Σ») : Prop :=
  ∀ (env : Environment) (args : Startup.arguments), Startup.valid_input args →
    ∀ (sp : specmap.{0} «Σ»), unit.requirements env →
    unit.imports env args ⊆ sp →
    SMod.sp_from (N unit.prog env (unit.pre env args) (unit.post env args)) ⊆ sp →
    MemN.sp env.genv ⊆ sp →
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (β := β) contextuality.open
      (source (Γ := Γ) (β := β) (τ := τ)
        unit.prog env (unit.pre env args) (unit.post env args) sp)
      (target (Γ := Γ) (β := β) (τ := τ) unit.prog env) Ist

theorem ModuleProof.of_functions (unit : Interface «Σ»)
    (proofs : ∀ (env : Environment) (args : Startup.arguments), Startup.valid_input args →
      ∀ (sp : specmap.{0} «Σ»), unit.requirements env →
      unit.imports env args ⊆ sp →
      SMod.sp_from (N unit.prog env (unit.pre env args) (unit.post env args)) ⊆ sp →
      MemN.sp env.genv ⊆ sp →
      FunctionProofs (Γ := Γ) (β := β) (τ := τ)
        unit.prog env (unit.pre env args) (unit.post env args) sp) :
    ModuleProof (Γ := Γ) (β := β) (τ := τ) unit := by
  intro env args valid sp req imports locals memory
  exact simulation unit.prog env (unit.pre env args) (unit.post env args) sp
    (proofs env args valid sp req imports locals memory)
/-- Module bodies use caller-owned requirements. Providers' own annotations need not
occur in the selected map: assembly proves their consequence obligations separately.
Recursive calls must be included among the unit's requirements. -/
def IndependentProof (unit : Interface «Σ») : Prop :=
  ∀ (env : Environment) (args : Startup.arguments), Startup.valid_input args →
    ∀ (sp : specmap.{0} «Σ»), unit.requirements env →
    Supports sp (unit.imports env args) → MemN.sp env.genv ⊆ sp →
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (β := β) contextuality.open
      (source (Γ := Γ) (β := β) (τ := τ)
        unit.prog env (unit.pre env args) (unit.post env args) sp)
      (target (Γ := Γ) (β := β) (τ := τ) unit.prog env) Ist

theorem IndependentProof.of_functions (unit : Interface «Σ»)
    (proofs : ∀ (env : Environment) (args : Startup.arguments), Startup.valid_input args →
      ∀ (sp : specmap.{0} «Σ»), unit.requirements env →
      Supports sp (unit.imports env args) → MemN.sp env.genv ⊆ sp →
      FunctionProofs (Γ := Γ) (β := β) (τ := τ)
        unit.prog env (unit.pre env args) (unit.post env args) sp) :
    IndependentProof (Γ := Γ) (β := β) (τ := τ) unit := by
  intro env args valid sp req imports memory
  exact simulation unit.prog env (unit.pre env args) (unit.post env args) sp
    (proofs env args valid sp req imports memory)

end
end ClightPlus.ModuleTemplate
