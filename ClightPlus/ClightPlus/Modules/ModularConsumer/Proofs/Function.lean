module
public import ClightPlus.Modules.ModularConsumer.Layout
public import ClightPlus.ProofMode.ClightPlusMemTactics
public import ClightPlus.Verification.ClightPlusFunctionAuto
public import ClightPlus.Verification.ClightPlusVariadicExampleSupport
public import ClightPlus.Verification.ClightPlusProofAuto
import all Init.Data.String.Defs
public import ClightPlus.Modules.ModularConsumer.Proofs.Helpers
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

variable (sp : specmap.{0} «Σ») (REQ : callerRequirements env)
  (IMPORTS : Supports sp (Contracts.imports env []))
local notation "src" => ModuleTemplate.source (Γ := Γ) (β := β) (τ := τ)
  AST.prog env (fun _ => pre env) (fun _ => post env) sp
local notation "tgt" => ModuleTemplate.target (Γ := Γ) (β := β) (τ := τ) AST.prog env

include REQ IMPORTS in
theorem main_simulation :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open src tgt
      ModuleTemplate.Ist (fname.funid "consume_shared") := by
  obtain ⟨selected, CALL, COMPAT⟩ := IMPORTS.1 (fname.funid "read_shared")
    (fspec_to_rel (Contracts.required («Σ» := «Σ») env)) lookup_singleton
  obtain ⟨WF, idx, fd, ID, DEF, TYP⟩ := REQ
  refine cStart_sim_fun_intro
    (fs := SB.sandbox_body (ProgramTemplate.contract_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (β := β) sp
        (fsp_some (ModularExample.contract («Σ» := «Σ») env), compiled env .N)))
    (ft := SB.sandbox_body (msk_real (msk_scp [] msk_true),
      SModTr.trans_fnsem (Γ := Γ) (β := β) ∅ (none, compiled env .U))) ?_ ?_ ?_
  · intro _ _
    rw [sandbox_fnsemmap_lookup,
      ModuleTemplate.source_lookup (Γ := Γ) (β := β) (τ := τ) AST.prog env
        (fun _ => pre env) (fun _ => post env) sp (fname.funid "consume_shared"),
      raw_functions, lookup_insert]
    have IN : fname.funid "consume_shared" ∈ FinMapDom.dom
        (ModuleTemplate.raw («Σ» := «Σ») AST.prog env .N).fnsems :=
      (mainFunction («Σ» := «Σ») env).property
    simp only [ModuleTemplate.attach, dif_pos IN, Option.map_some]
    rfl
  · intro _ _
    simp only [sandbox_fnsemmap_lookup, ModuleTemplate.target, ModuleTemplate.U,
      SMod.to_mod, Mod.fnsems, SMod.fnsems, cStart_lookup_extTreeMap_map]
    rw [raw_functions, lookup_insert]
    rfl
  · intro STATE _ _
    _cStart_fun_body
    irename: (ModuleTemplate.Ist _) => IST
    cNormS
    iapply wsim_take_src_fspec
    iintro %marg
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold ModularExample.contract, fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%EQ, PRE⟩
    subst varg
    iunfold pre in PRE
    icases PRE with ⟨%ARG, GLOBAL⟩
    subst_vars
    unfold compiled FailureMode.cfun
    simp only [Any.upcast_downcast, FailureMode.unwrap]
    cNormS; cNormT
    iapply wsim_tau_tgt
    simp only [SRed.bind, SBRed.bind]
    iapply wsim_bind_ibot (QQ := fun vs vt =>
      iprop(⌜vs = Vint Int.zero ∧ vt = Vint Int.zero⌝ ∗ ModuleTemplate.Ist STATE))
    isplitl [GLOBAL IST]
    · rw [VariadicExampleSupport.enter_no_locals (f := f_consume_shared) (args := [])
          (le := create_undef_temps f_consume_shared.fn_temps) (mode := FailureMode.t.N)
          (FIXED := by rfl) (IDS := by rfl) (ARGS := by rfl) (LOCALS := by rfl),
        VariadicExampleSupport.enter_no_locals (f := f_consume_shared) (args := [])
          (le := create_undef_temps f_consume_shared.fn_temps) (mode := FailureMode.t.U)
          (FIXED := by rfl) (IDS := by rfl) (ARGS := by rfl) (LOCALS := by rfl)]
      try simp only [ClightStmtSim.exec_bind, SRed.bind, SBRed.bind, bind_bind]
      clFoldExec
      simp only [f_consume_shared]
      iapply VariadicStmtSim.wsim_seq
      iapply VariadicExampleSupport.wsim_call (QQ := fun vs vt =>
        iprop(∃ value : val, ⌜vs = value ∧ vt = value⌝ ∗ ModuleTemplate.Ist STATE))
      isplitl [GLOBAL IST]
      · rw [VariadicExampleSupport.scall_global (VALID := by decide) (ID := ID) (GD := DEF) (FIXED := by rfl),
          VariadicExampleSupport.scall_global (VALID := by decide) (ID := ID) (GD := DEF) (FIXED := by rfl)]
        simp only [eval_exprlist_c_mode, bind_ret_l,
          Variadic.call_body_internal (ret := Clightdefs.tint) (TYPE := TYP)]
        simp only [ClightStmtSim.exec_unfold, FailureMode.ccall]
        cStepsS; cStepsT
        simp only [fn_name, fnsig]
        rw [CALL, (show PartialMap.get? (∅ : specmap «Σ»).1
          (fname.funid "read_shared") = none from lookup_empty)]
        cNormS; cNormT
        ihave ADAPT := COMPAT
        iunfold fspec_imply in ADAPT
        ihave UPDATE : iprop(o=> ∃ P Q : Any.t → Any.t → iProp «Σ»,
            ⌜selected P Q⌝ ∧ P (([] : List val)↑) (([] : List val)↑) ∗
            ∀ vr r, Q vr r o==∗ (Contracts.required env).postcond marg vr r)
            $$ [GLOBAL ADAPT]
        · iapply ADAPT $$ %((Contracts.required env).precond marg) %((Contracts.required env).postcond marg)
          · ipure_intro; exact fspec_to_rel_satisfy (Contracts.required env) marg
          · iunfold Contracts.required, fspec_simple, fspec_mk
            isplitl []
            · ipure_intro; rfl
            · iunfold pre
              isplitl []
              · ipure_intro; rfl
              · iexact GLOBAL
        imod UPDATE with ⟨%P, %Q, %REL, PRE, POST⟩
        cForceS (FSpec_mk P Q REL)
        cForceS (([] : List val)↑ : Any.t)
        cNormS
        iapply wsim_guarantee_src
        isplitl [PRE]
        · iexact PRE
        · cNormS; cNormT
          cCall [IST] as (ret) IST
          cNormS
          iapply wsim_take_src
          iintro %vret
          cNormS
          iapply wsim_assume_src
          iintro QRET
          ihave UPDATE := POST $$ %vret %ret QRET
          imod UPDATE with POST
          iunfold Contracts.required, fspec_simple, fspec_mk in POST
          icases POST with ⟨%EQ, POST⟩
          subst vret
          icases POST with ⟨%value, %EQ, _⟩
          subst ret
          simp only [Any.upcast_downcast, FailureMode.unwrap]
          cNormS; cNormT
          simp only [Any.upcast_downcast]
          cNormS; cNormT
          clRet
          iexists value
          isplitl []
          · ipure_intro; exact ⟨rfl, rfl⟩
          · iexact IST
      · iintro %vs %vt ⟨%value, %EQ, IST⟩
        rcases EQ with ⟨rfl, rfl⟩
        iapply VariadicStmtSim.wsim_skip_seq
        iapply VariadicStmtSim.wsim_return_pure (EVAL_S := by rfl) (EVAL_T := by rfl)
          (CAST_S := ClightPure.cast_int _ _) (CAST_T := ClightPure.cast_int _ _)
        simp only [ClightFunction.finish_return_no_locals]
        clRet
        isplitl []
        · ipure_intro; exact ⟨rfl, rfl⟩
        · iexact IST
    · iintro %vs %vt ⟨%EQ, IST⟩
      rcases EQ with ⟨rfl, rfl⟩
      cNormS; cNormT
      cForceS ((Vint Int.zero)↑ : Any.t.{0})
      cNormS
      iapply wsim_guarantee_src
      isplitl []
      · iunfold ModularExample.contract, fspec_simple, fspec_mk
        isplitl []
        · ipure_intro; rfl
        · iunfold post
          iexists Int.zero
          ipure_intro; rfl
      · cNormS; cNormT
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro; rfl
        · iexact IST


end
end ClightPlus.Modules.ModularConsumer.Proofs.Function
