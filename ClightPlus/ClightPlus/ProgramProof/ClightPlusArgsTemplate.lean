module
public import ClightPlus.ProgramProof.ClightPlusArgvWholeTemplate
public import ClightPlus.ProgramProof.ClightPlusWholeTemplate
@[expose] public section
namespace ClightPlus.ArgsTemplate
open CRIS
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

def raw (prog : Clight.program) (args : Startup.arguments) (mode : FailureMode.t) :
    Mod.t.{0} «Σ» :=
  InitI.t_args (Γ := Γ) (β := β) (τ := τ) mode prog args (get_genv prog) ★
  SMod.to_mod (Γ := Γ) (β := β) ∅ (ProgramTemplate.raw prog mode) ★
  MemI.t_mode (Γ := Γ) (β := β) (τ := τ) (get_genv prog) mode ★
  ExtI.Default_mode (Γ := Γ) (β := β) (τ := τ) mode

theorem raw_legacy (prog : Clight.program) (args : Startup.arguments) (mode : FailureMode.t)
    (SELECT : InitI.main_input prog args (get_genv prog) = some .Legacy) :
    raw (Γ := Γ) (β := β) (τ := τ) prog args mode =
      WholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog mode := by
  unfold raw WholeTemplate.raw
  rw [InitI.args_selected mode prog args (get_genv prog) .Legacy SELECT]
  rfl

theorem raw_argv (prog : Clight.program) (args : Startup.arguments) (mode : FailureMode.t)
    (SELECT : InitI.main_input prog args (get_genv prog) = some (.Argv args)) :
    raw (Γ := Γ) (β := β) (τ := τ) prog args mode =
      ArgvWholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog args mode := by
  unfold raw ArgvWholeTemplate.raw
  rw [InitI.args_selected mode prog args (get_genv prog) (.Argv args) SELECT]
end
end ClightPlus.ArgsTemplate
