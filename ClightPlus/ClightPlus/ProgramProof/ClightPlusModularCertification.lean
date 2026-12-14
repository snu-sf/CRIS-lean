module
public import ClightPlus.ProgramProof.ClightPlusModularAssembly
@[expose] public section
namespace ClightPlus.ModularCertification
open CRIS Iris BI Iris.Std Certification
noncomputable section
set_option smartUnfolding false

/-- Close an assembly with the existing all-input certificate and its exact U/N
endpoints. The Boolean selects the supported C main signature, independently of args.
All linking, contract agreement, and resource obligations remain explicit and checked. -/
theorem assemble_all_args (prog : Clight.program) (argv : Bool)
    (TYPES : type_cond (get_genv prog))
    (INIT : mem_init_cond (get_genv prog) (get_genv prog))
    (INPUT : ∀ args, InitI.main_input prog args (get_genv prog) =
      some (if argv then Startup.input.Argv args else Startup.input.Legacy))
    (WF : ∀ (β : GATIntp.t (iProp behavioralSigma) (inv_instances.α (Γ := behavioralΓ)))
      (τ : TypG.t.{1})
      [Hinv : invGS behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ))]
      [Hcris : crisG behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ)) β τ]
      (args : Startup.arguments), Startup.valid_input args →
      Mod.wf (if argv then
        ArgvWholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .U
      else WholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog .U))
    (ASSEMBLY : ∀ (β : GATIntp.t (iProp behavioralSigma) (inv_instances.α (Γ := behavioralΓ)))
      (τ : TypG.t.{1})
      [Hinv : invGS behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ))]
      [Hcris : crisG behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ)) β τ]
      [Hmem : clightmemGS behavioralSigma]
      (args : Startup.arguments), Startup.valid_input args →
      _root_.Nonempty (if argv then
        ArgvAssembly (Γ := behavioralΓ) (β := β) (τ := τ) prog args
      else LegacyAssembly (Γ := behavioralΓ) (β := β) (τ := τ) prog args)) :
    Certification.claim_all_args prog := by
  intro args VALID
  cases argv with
  | false =>
    apply args_of_legacy prog args (INPUT args)
    apply Certification.close prog TYPES INIT
    · intro β τ Hinv Hcris
      exact WF β τ args VALID
    · intro β τ Hinv Hcris Hmem
      obtain ⟨a⟩ := ASSEMBLY β τ args VALID
      exact a.refinement VALID
  | true =>
    apply args_of_argv prog args (INPUT args)
    apply Certification.close_argv prog args TYPES INIT
    · intro β τ Hinv Hcris
      exact WF β τ args VALID
    · intro β τ Hinv Hcris Hmem
      obtain ⟨a⟩ := ASSEMBLY β τ args VALID
      exact a.refinement VALID
end
end ClightPlus.ModularCertification
