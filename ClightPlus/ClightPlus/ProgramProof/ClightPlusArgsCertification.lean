module
public import ClightPlus.ProgramProof.ClightPlusArgsTemplate
public import ClightPlus.ProgramProof.ClightPlusCertification
public import ClightPlus.Mem.ClightPlusMemRAGlobal
@[expose] public section
namespace ClightPlus.Certification
open CRIS Iris BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
noncomputable section
/-- The closed claim is fixed entirely by the frontend program. -/
def claim_argv (prog : Clight.program) (args : Startup.arguments) : Prop :=
  ∃ (β : GATIntp.t (iProp behavioralSigma) (inv_instances.α (Γ := behavioralΓ)))
    (τ : TypG.t.{1})
    (Hinv : invGS behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ)))
    (_ : @crisG behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ))
      β τ inferInstance Hinv) (src_res : GRAUR behavioralSigma),
    refines_lmod
      (Mod.to_lmod (ArgvWholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .U)
        (Iris.Discrete.CMRA.unit : GRAUR behavioralSigma))
      (Mod.to_lmod (ArgvWholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .N)
        src_res)

theorem close_argv (prog : Clight.program) (args : Startup.arguments)
    (TYPES : type_cond (get_genv prog))
    (INIT : mem_init_cond (get_genv prog) (get_genv prog))
    (WF : ∀ (β : GATIntp.t (iProp behavioralSigma) (inv_instances.α (Γ := behavioralΓ)))
      (τ : TypG.t.{1})
      [Hinv : invGS behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ))]
      [Hcris : crisG behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ)) β τ],
      Mod.wf (ArgvWholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .U))
    (SAFE : ∀ (β : GATIntp.t (iProp behavioralSigma) (inv_instances.α (Γ := behavioralΓ)))
      (τ : TypG.t.{1})
      [Hinv : invGS behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ))]
      [Hcris : crisG behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ)) β τ]
      [Hmem : clightmemGS behavioralSigma],
      iprop(MemA.InitCond (get_genv prog) ∗ uninit (1 / 2 : Iris.Std.Qp) ∗
        Cancel.init_res (Γ := behavioralΓ) (β := β) (τ := τ)) ⊢
      refines (Γ := behavioralΓ) (β := β)
        (ArgvWholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .U)
        (ArgvWholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .N)) :
    claim_argv prog args := by
  unfold claim_argv
  apply (own_admin_soundness («Σ» := behavioralSigma))
  letI : subHG behavioralΓ behavioralSigma := inferInstance
  letI : subG (invΓ.{1}).toGRA behavioralΓ.toGRA := by
    change subG (invΓ.{1}).toGRA
      (GRAs.app (GRAs.app (invΓ.{1}).toGRA (concΓ.{1}).toGRA)
        clightmemΓ.toGRA)
    apply subG.subG_app_l
  letI : subG
      («invΣ».{1} (inv_instances.α (Γ := behavioralΓ)))
      behavioralSigma := by
    unfold behavioralSigma
    apply subG.subG_app_l
  letI : invGpreS behavioralΓ behavioralSigma
      (inv_instances.α (Γ := behavioralΓ)) := inferInstance
  letI : subG (concΓ.{1}).toGRA behavioralΓ.toGRA := by
    change subG (concΓ.{1}).toGRA
      (GRAs.app (GRAs.app (invΓ.{1}).toGRA (concΓ.{1}).toGRA)
        clightmemΓ.toGRA)
    apply subG.subG_app_l
  letI : concGpreS behavioralSigma :=
    subG_concGH behavioralΓ behavioralSigma
  letI : subG clightmemΓ.toGRA behavioralΓ.toGRA := by
    change subG clightmemΓ.toGRA
      (GRAs.app (GRAs.app (invΓ.{1}).toGRA (concΓ.{1}).toGRA)
        clightmemΓ.toGRA)
    apply subG.subG_app_r
  letI : clightmemGpreS behavioralSigma :=
    subG_clightmemGpreSH behavioralΓ behavioralSigma
  imod (cris_alloc (Γ := behavioralΓ) («Σ» := behavioralSigma))
    as (Hinv β τ Hcris) HcrisRes
  letI : invGS behavioralΓ behavioralSigma
      (inv_instances.α (Γ := behavioralΓ)) := Hinv
  letI : GATIntp.t (iProp behavioralSigma)
      (inv_instances.α (Γ := behavioralΓ)) := β
  letI : crisG behavioralΓ behavioralSigma
      (inv_instances.α (Γ := behavioralΓ)) β τ := Hcris
  imod (clight_mem_alloc (get_genv prog) TYPES INIT) as (Hmem) RES
  letI : clightmemGS behavioralSigma := Hmem
  icases HcrisRes with ⟨WINV, HTID, HYIELD, HTIDAUTH, HYIELDAUTH⟩
  ihave ⟨WINV, EMPTY⟩ := winv_split_empty (Γ := behavioralΓ)
    (α := inv_instances.α (Γ := behavioralΓ)) (β := β)
    ((⊤ : CoPset), (⊤ : CoPset)) $$ WINV
  icases RES with ⟨U, MEM⟩
  ihave REF := SAFE β τ $$ [MEM U WINV HTID HYIELD HTIDAUTH HYIELDAUTH]
  · isplitl [MEM]
    · iexact MEM
    · isplitl [U]
      · iexact U
      · iunfold Cancel.init_res
        iframe
  iapply own_bupd_intro
  iexists β, τ, Hinv, Hcris
  iapply (pure_mono (PROP := iProp behavioralSigma)
    (fun (H : ∃ src_res : GRAUR behavioralSigma, ✓ src_res ∧
      refines_lmod
        (Mod.to_lmod (ArgvWholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .U)
          (Iris.Discrete.CMRA.unit : GRAUR behavioralSigma))
        (Mod.to_lmod (ArgvWholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .N)
          src_res)) => by
      rcases H with ⟨res, _, REF⟩
      exact ⟨res, REF⟩))
  iapply refines_adequacy (Γ := behavioralΓ) (β := β) (τ := τ) _ _ (WF β τ)
  iframe

def claim_args (prog : Clight.program) (args : Startup.arguments) : Prop :=
  ∃ (β : GATIntp.t (iProp behavioralSigma) (inv_instances.α (Γ := behavioralΓ)))
    (τ : TypG.t.{1})
    (Hinv : invGS behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ)))
    (_ : @crisG behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ))
      β τ inferInstance Hinv) (src_res : GRAUR behavioralSigma),
    refines_lmod
      (Mod.to_lmod (ArgsTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .U)
        (Iris.Discrete.CMRA.unit : GRAUR behavioralSigma))
      (Mod.to_lmod (ArgsTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog args .N)
        src_res)

/-- Every externally supplied valid argument list is covered. -/
def claim_all_args (prog : Clight.program) : Prop :=
  ∀ args : Startup.arguments, Startup.valid_input args → claim_args prog args

theorem args_of_legacy (prog : Clight.program) (args : Startup.arguments)
    (SELECT : InitI.main_input prog args (get_genv prog) = some .Legacy)
    (SAFE : claim prog) : claim_args prog args := by
  rcases SAFE with ⟨β, τ, Hinv, Hcris, res, SAFE⟩
  refine ⟨β, τ, Hinv, Hcris, res, ?_⟩
  simpa only [ArgsTemplate.raw_legacy prog args .U SELECT,
    ArgsTemplate.raw_legacy prog args .N SELECT] using SAFE

theorem args_of_argv (prog : Clight.program) (args : Startup.arguments)
    (SELECT : InitI.main_input prog args (get_genv prog) = some (.Argv args))
    (SAFE : claim_argv prog args) : claim_args prog args := by
  rcases SAFE with ⟨β, τ, Hinv, Hcris, res, SAFE⟩
  refine ⟨β, τ, Hinv, Hcris, res, ?_⟩
  simpa only [ArgsTemplate.raw_argv prog args .U SELECT,
    ArgsTemplate.raw_argv prog args .N SELECT] using SAFE

theorem close_all_legacy (prog : Clight.program)
    (SELECT : ∀ args, InitI.main_input prog args (get_genv prog) = some .Legacy)
    (SAFE : claim prog) : claim_all_args prog :=
  fun args _ => args_of_legacy prog args (SELECT args) SAFE

theorem close_all_argv (prog : Clight.program)
    (SELECT : ∀ args, InitI.main_input prog args (get_genv prog) = some (.Argv args))
    (SAFE : ∀ args, Startup.valid_input args → claim_argv prog args) : claim_all_args prog :=
  fun args VALID => args_of_argv prog args (SELECT args) (SAFE args VALID)

theorem empty_args (prog : Clight.program) (SAFE : claim_all_args prog) : claim_args prog [] :=
  SAFE [] StartupProof.empty_valid_input
end
end ClightPlus.Certification
