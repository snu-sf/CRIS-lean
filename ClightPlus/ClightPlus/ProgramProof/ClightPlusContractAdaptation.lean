module
public import ClightPlus.ProgramProof.ClightPlusModuleTemplateProof
public import ClightPlus.ProofMode.ClightPlusHoareCall
public import CRIS.Simulations.MSim.ISimRefl
@[expose] public section
namespace ClightPlus.ModuleTemplate
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
noncomputable section
universe m
set_option maxHeartbeats 4000000
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]

/-- Selected contracts supply each caller requirement by the consequence rule. -/
def Supports (selected required : specmap.{0} «Σ») : Prop :=
  (∀ fn req, PartialMap.get? required.1 fn = some req →
    ∃ offered, PartialMap.get? selected.1 fn = some offered ∧
      (⊢@{iProp «Σ»} fspec_imply offered req)) ∧
  (required.2 = true → selected.2 = true)

theorem Supports.of_subset {selected required : specmap.{0} «Σ»}
    (h : required ⊆ selected) : Supports selected required := by
  refine ⟨?_, h.2⟩
  intro fn req look
  exact ⟨req, h.1 fn req look, fspec_imply_refl req⟩

/-- Convenient consequence rule for simple contracts with the same metadata. -/
theorem simple_consequence {X : Type m}
    (P Q P' Q' : X → Any.t.{0} → iProp «Σ»)
    (PRE : ∀ x a, P' x a ⊢ P x a) (POST : ∀ x r, Q x r ⊢ Q' x r) :
    ⊢@{iProp «Σ»} fspec_imply
      (fspec_to_rel (fspec_simple (fun x => (P x, Q x))))
      (fspec_to_rel (fspec_simple (fun x => (P' x, Q' x)))) := by
  iunfold fspec_imply
  iintro %P1 %Q1 %REL %va %a PRE1
  obtain ⟨x, rfl, rfl⟩ := REL
  iunfold fspec_simple, fspec_mk in PRE1
  icases PRE1 with ⟨%EQ, PRE1⟩
  iapply own_bupd_intro
  iexists (fspec_simple (fun x => (P x, Q x))).precond x
  iexists (fspec_simple (fun x => (P x, Q x))).postcond x
  isplit
  · ipure_intro; exact fspec_to_rel_satisfy (fspec_simple (fun x => (P x, Q x))) x
  · isplitl [PRE1]
    · iunfold fspec_simple, fspec_mk
      isplitl []
      · ipure_intro; exact EQ
      · dsimp only; iapply (PRE x va) $$ PRE1
    · iintro %vr %r POST0
      iunfold fspec_simple, fspec_mk in POST0
      icases POST0 with ⟨%EQ, POST0⟩
      iapply own_bupd_intro
      iunfold fspec_simple, fspec_mk
      isplitl []
      · ipure_intro; exact EQ
      · dsimp only; iapply (POST x vr) $$ POST0

/-- A call uses a selected relational contract while its continuation sees the requirement. -/
theorem call_adapt [stateGS «Σ»]
    (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (inv : iProp «Σ»)
    {Rs Rt : Type} (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
    (RR : retr_type.{0,0,0} «Σ» Rs Rt) (ps pt : Bool)
    (ks : Any.t → itree (crisE «Σ») Rs) (kt : Any.t → itree (crisE «Σ») Rt)
    (fn : String) (va a : Any.t) (selected : fspec_rel.{0} «Σ»)
    (required : fspec.{0,m} «Σ») (m : required.«meta»)
    (COMPAT : ⊢@{iProp «Σ»} fspec_imply selected (fspec_to_rel required)) :
    iprop(required.precond m va a ∗ inv ∗
      (∀ vr r, required.postcond m vr r ∗ inv -∗
        wsim (Γ := Γ) (β := β) fl_s fl_t inv Ep g Rs Rt RR true true (ks vr) (kt r))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t inv Ep g Rs Rt RR ps pt
      (ITree.bind (SModTr.HoareCall (some selected) none fn va) ks)
      (ITree.bind (SModTr.triggerCall fn a) kt) := by
  iintro ⟨PRE, INV, CONT⟩
  ihave ADAPT := COMPAT
  iunfold fspec_imply in ADAPT
  ihave UPDATE : iprop(o=> ∃ P Q : Any.t → Any.t → iProp «Σ»,
      ⌜selected P Q⌝ ∧ P va a ∗ ∀ vr r, Q vr r o==∗ required.postcond m vr r)
      $$ [PRE ADAPT]
  · iapply ADAPT $$ %_ %_
    · ipure_intro; exact fspec_to_rel_satisfy _ m
    · iexact PRE
  imod UPDATE with ⟨%P, %Q, %REL, PRE, POST⟩
  simp only [SModTr.HoareCall, SModTr.omask_check, if_true]
  cNormS
  cForceS (FSpec_mk P Q REL)
  cForceS a
  cNormS
  iapply wsim_guarantee_src
  isplitl [PRE]
  · iexact PRE
  · cNormS; cNormT
    cCall [INV] as (r) INV
    cNormS
    iapply wsim_take_src
    iintro %vr
    cNormS
    iapply wsim_assume_src
    iintro QRET
    ihave UPDATE := POST $$ %vr %r QRET
    imod UPDATE with QRET
    cNormS
    iapply CONT $$ %vr %r
    iframe

/-- Reannotating the same body transports provider guarantees to selected contracts. -/
theorem annotation_refinement (prog : Clight.program) (env : Environment)
    (pre post pre' post' : Conditions («Σ» := «Σ») prog env)
    (sp : specmap.{0} «Σ»)
    (COMPAT : ∀ fn, ⊢@{iProp «Σ»} fspec_imply
      (fspec_to_rel (contract prog env pre post fn))
      (fspec_to_rel (contract prog env pre' post' fn))) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp)
      (source (Γ := Γ) (β := β) (τ := τ) prog env pre' post' sp) := by
  iapply main_adequacy (Γ := Γ) (β := β) (τ := τ) _ _ Ist
  iunfold ISim.t
  isplitl []
  · iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro; exact List.Subperm.refl []
    · iintro %STATE _ _
      iemp_intro
  · iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · intro fn entry H
        have IN := (source_dom prog env pre' post' sp fn).mp (Iris.Std.elem_of_dom_2 H)
        obtain ⟨body, RAW, LOOK⟩ := N_lookup prog env pre' post' ⟨fn, IN⟩
        simp only [source, SMod.to_mod, SMod.fnsems, Mod.fnsems, PartialMap.get?,
          Std.ExtTreeMap.getElem?_map] at H
        change (PartialMap.get? (N prog env pre' post').fnsems fn).map _ = _ at H
        rw [LOOK] at H
        cases H
        rfl
      · intro fn IN
        exact (source_dom prog env pre post sp fn).mpr
          ((source_dom prog env pre' post' sp fn).mp IN)
    · iintro %fn %IN
      let f : Function («Σ» := «Σ») prog env :=
        ⟨fn, (source_dom prog env pre' post' sp fn).mp IN⟩
      obtain ⟨body, RAW, LOOK⟩ := N_lookup prog env pre post f
      obtain ⟨body', RAW', LOOK'⟩ := N_lookup prog env pre' post' f
      have EQ : body' = body := by rw [RAW] at RAW'; cases RAW'; rfl
      subst body'
      refine cStart_sim_fun_intro
        (fs := SB.sandbox_body (contract_mask,
          SModTr.trans_fnsem (Γ := Γ) (β := β) sp
            (fsp_some (contract prog env pre' post' f), body)))
        (ft := SB.sandbox_body (contract_mask,
          SModTr.trans_fnsem (Γ := Γ) (β := β) sp
            (fsp_some (contract prog env pre post f), body))) ?_ ?_ ?_
      · intro _ _
        simp only [sandbox_fnsemmap_lookup, source, SMod.to_mod, SMod.fnsems, Mod.fnsems,
          cStart_lookup_extTreeMap_map]
        rw [LOOK']
        rfl
      · intro _ _
        simp only [sandbox_fnsemmap_lookup, source, SMod.to_mod, SMod.fnsems, Mod.fnsems,
          cStart_lookup_extTreeMap_map]
        rw [LOOK]
        rfl
      · intro STATE _ _
        _cStart_fun_body
        rename_i arg
        irename: (Ist _) => IST
        iapply wsim_take_src_fspec
        iintro %marg
        cNormS
        iapply wsim_take_src
        iintro %varg
        cNormS
        iapply wsim_assume_src
        iintro PRE
        ihave ADAPT := COMPAT f
        iunfold fspec_imply in ADAPT
        ihave UPDATE : iprop(o=> ∃ P Q : Any.t → Any.t → iProp «Σ»,
            ⌜fspec_to_rel (contract prog env pre post f) P Q⌝ ∧
            P varg arg ∗ ∀ vr r, Q vr r o==∗
              (contract prog env pre' post' f).postcond marg vr r) $$ [PRE ADAPT]
        · iapply ADAPT $$ %_ %_
          · ipure_intro; exact fspec_to_rel_satisfy _ marg
          · iexact PRE
        imod UPDATE with ⟨%P, %Q, %REL, PRE, POST⟩
        obtain ⟨marg0, rfl, rfl⟩ := REL
        cForceT marg0
        cForceT varg
        cNormT
        iapply wsim_assume_tgt
        isplitl [PRE]
        · iexact PRE
        · cNormS; cNormT
          iapply wsim_bind (QQ := ist_with_eq (Ist STATE))
          isplitl [IST]
          · cNormS; cNormT
            iapply isim_wsim
            iintro WINV
            iapply isim_refl (Ist := Ist STATE)
            · intro k v H
              simp [contract_mask, ProgramTemplate.contract_mask, msk_scp, subevent_pg_cris_eq, bool_decide_eq_true] at H
            · intro k H
              simp [contract_mask, ProgramTemplate.contract_mask, msk_scp, subevent_pg_cris_eq, bool_decide_eq_true] at H
            · iexact IST
          · iintro %r1 %r2 HRET
            iunfold ist_with_eq in HRET
            icases HRET with ⟨%EQ, IST⟩
            subst r2
            cNormT
            iapply wsim_choose_tgt
            iintro %ret
            cNormT
            iapply wsim_guarantee_tgt
            iintro QRET
            ihave UPDATE := POST $$ %r1 %ret QRET
            imod UPDATE with QRET
            cForceS ret
            cNormS
            iapply wsim_guarantee_src
            isplitl [QRET]
            · iexact QRET
            · cNormS; cNormT
              iapply wsim_ret
              iunfold ist_with_eq
              isplitl []
              · ipure_intro; rfl
              · iexact IST
end
end ClightPlus.ModuleTemplate
