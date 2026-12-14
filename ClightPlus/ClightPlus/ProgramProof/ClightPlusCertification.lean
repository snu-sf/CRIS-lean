module
public import ClightPlus.ProgramProof.ClightPlusWholeTemplate
public import ClightPlus.Mem.ClightPlusMemRAGlobal
@[expose] public section
namespace ClightPlus.Certification
open CRIS Iris BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
noncomputable section
@[reducible]
noncomputable def behavioralΓ : HRA.{1} where
  len := (GRAs.app (GRAs.app (invΓ.{1}).toGRA (concΓ.{1}).toGRA)
    clightmemΓ.toGRA).len
  lookup := (GRAs.app (GRAs.app (invΓ.{1}).toGRA (concΓ.{1}).toGRA)
    clightmemΓ.toGRA).lookup

@[reducible]
noncomputable def behavioralSigma : GRA.{1} :=
  GRAs.app
    (GRAs.app behavioralΓ.toGRA
      («invΣ».{1} (inv_instances.α (Γ := behavioralΓ))))
    («stateΣ».{0})


/-- The closed claim is fixed entirely by the frontend program. -/
def claim (prog : Clight.program) : Prop :=
  ∃ (β : GATIntp.t (iProp behavioralSigma) (inv_instances.α (Γ := behavioralΓ)))
    (τ : TypG.t.{1})
    (Hinv : invGS behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ)))
    (_ : @crisG behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ))
      β τ inferInstance Hinv) (src_res : GRAUR behavioralSigma),
    refines_lmod
      (Mod.to_lmod (WholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog .U)
        (Iris.Discrete.CMRA.unit : GRAUR behavioralSigma))
      (Mod.to_lmod (WholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog .N)
        src_res)

theorem close (prog : Clight.program)
    (TYPES : type_cond (get_genv prog))
    (INIT : mem_init_cond (get_genv prog) (get_genv prog))
    (WF : ∀ (β : GATIntp.t (iProp behavioralSigma) (inv_instances.α (Γ := behavioralΓ)))
      (τ : TypG.t.{1})
      [Hinv : invGS behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ))]
      [Hcris : crisG behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ)) β τ],
      Mod.wf (WholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog .U))
    (SAFE : ∀ (β : GATIntp.t (iProp behavioralSigma) (inv_instances.α (Γ := behavioralΓ)))
      (τ : TypG.t.{1})
      [Hinv : invGS behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ))]
      [Hcris : crisG behavioralΓ behavioralSigma (inv_instances.α (Γ := behavioralΓ)) β τ]
      [Hmem : clightmemGS behavioralSigma],
      iprop(MemA.InitCond (get_genv prog) ∗ uninit (1 / 2 : Iris.Std.Qp) ∗
        Cancel.init_res (Γ := behavioralΓ) (β := β) (τ := τ)) ⊢
      refines (Γ := behavioralΓ) (β := β)
        (WholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog .U)
        (WholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog .N)) :
    claim prog := by
  unfold claim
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
        (Mod.to_lmod (WholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog .U)
          (Iris.Discrete.CMRA.unit : GRAUR behavioralSigma))
        (Mod.to_lmod (WholeTemplate.raw (Γ := behavioralΓ) (β := β) (τ := τ) prog .N)
          src_res)) => by
      rcases H with ⟨res, _, REF⟩
      exact ⟨res, REF⟩))
  iapply refines_adequacy (Γ := behavioralΓ) (β := β) (τ := τ) _ _ (WF β τ)
  iframe
end
end ClightPlus.Certification
