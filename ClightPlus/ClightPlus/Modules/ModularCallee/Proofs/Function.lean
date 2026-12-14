module
public import ClightPlus.Mem.ClightPlusMemLookup
public import ClightPlus.Modules.ModularCallee.Layout
public import ClightPlus.ProofMode.ClightPlusMemTactics
public import ClightPlus.Verification.ClightPlusFunctionAuto
public import ClightPlus.Verification.ClightPlusVariadicExampleSupport
public import ClightPlus.Verification.ClightPlusProofAuto
import all Init.Data.String.Defs
public import ClightPlus.Modules.ModularCallee.Proofs.Helpers
@[expose] public section
namespace ClightPlus.Modules.ModularCallee.Proofs.Function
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

variable (sp : specmap.{0} «Σ») (WF : GEnv.wf env.genv) (MEMORY : MemN.sp env.genv ⊆ sp)
local notation "src" => ModuleTemplate.source (Γ := Γ) (β := β) (τ := τ)
  AST.prog env (fun _ => pre env) (fun _ => post env) sp
local notation "tgt" => ModuleTemplate.target (Γ := Γ) (β := β) (τ := τ) AST.prog env

include WF MEMORY in
theorem reader_simulation :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open src tgt
      ModuleTemplate.Ist (fname.funid "read_shared") := by
  have LOAD := MemN.lookup_load_of_inclusion env.genv MEMORY
  refine cStart_sim_fun_intro
    (fs := SB.sandbox_body (ProgramTemplate.contract_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (β := β) sp
        (fsp_some (ModularExample.contract («Σ» := «Σ») env), compiled env .N)))
    (ft := SB.sandbox_body (msk_real (msk_scp [] msk_true),
      SModTr.trans_fnsem (Γ := Γ) (β := β) ∅ (none, compiled env .U))) ?_ ?_ ?_
  · intro _ _
    rw [sandbox_fnsemmap_lookup,
      ModuleTemplate.source_lookup (Γ := Γ) (β := β) (τ := τ) AST.prog env
        (fun _ => pre env) (fun _ => post env) sp (fname.funid "read_shared"),
      raw_functions, lookup_insert]
    have IN : fname.funid "read_shared" ∈ FinMapDom.dom
        (ModuleTemplate.raw («Σ» := «Σ») AST.prog env .N).fnsems :=
      (readerFunction («Σ» := «Σ») env).property
    simp only [ModuleTemplate.attach, dite_eq_left IN, Option.map_some]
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
    iunfold GlobalResource in GLOBAL
    icases GLOBAL with ⟨%n, %LOOK, GLOBAL⟩
    have ID : (CEnv.load_genvenv env.genv).id2blk "shared" = some n := by
      apply (CEnv.load_genvenv_wf env.genv WF "shared" n).mpr
      simp only [CEnv.load_genvenv, LOOK, Option.map_some]
    simp only [genv_permissions, Any.upcast_downcast] at *
    icases GLOBAL with ⟨⟨%m, LIVE, _, POINTS⟩, _⟩
    have BLOCK : ∀ k : Nat, (Pos.succ^[k]) Pos.P1 = Pos.of_succ_nat k := by
      intro k
      induction k with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
    rw [BLOCK n] at *
    simp only [ModularExample.AST.v_shared, Genv.perm_globvar, genv_points_to, Bool.false_eq_true, ite_false]
    icases POINTS with ⟨POINTS, _⟩
    unfold compiled FailureMode.cfun
    simp only [Any.upcast_downcast, FailureMode.unwrap]
    cNormS; cNormT
    iapply wsim_tau_tgt
    simp only [SRed.bind, SBRed.bind]
    iapply wsim_bind_ibot (QQ := fun vs vt =>
      iprop(⌜vs = Vint (Int.repr 7) ∧ vt = Vint (Int.repr 7)⌝ ∗ ModuleTemplate.Ist STATE))
    isplitl [LIVE POINTS IST]
    · rw [VariadicExampleSupport.enter_no_locals (f := f_read_shared) (args := [])
          (le := create_undef_temps f_read_shared.fn_temps) (mode := FailureMode.t.N)
          (FIXED := by rfl) (IDS := by rfl) (ARGS := by rfl) (LOCALS := by rfl),
        VariadicExampleSupport.enter_no_locals (f := f_read_shared) (args := [])
          (le := create_undef_temps f_read_shared.fn_temps) (mode := FailureMode.t.U)
          (FIXED := by rfl) (IDS := by rfl) (ARGS := by rfl) (LOCALS := by rfl)]
      simp only [SRed.bind, SBRed.bind]
      clFoldExec
      simp only [f_read_shared]
      iapply VariadicStmtSim.wsim_seq
      iapply VariadicStmtSim.wsim_set (QQ := fun vs vt =>
        iprop(⌜vs = Vint (Int.repr 7) ∧ vt = Vint (Int.repr 7)⌝ ∗ ModuleTemplate.Ist STATE))
      isplitl [LIVE POINTS IST]
      · rw [ClightPureSteps.global (VALID := by decide) (GLOBAL := ID),
          ClightPureSteps.global (VALID := by decide) (GLOBAL := ID)]
        simp only [deref_loc_c_mode, Clightdefs.tint, Ctypes.access_mode]
        let cell : ClightMemAccess.layout := ⟨m, Unfreeable, (1 : Iris.Std.Qp) / 2, Ptrofs.zero⟩
        have READ : ClightMemAccess.readable cell Mint32
            (encode_val Mint32 (Vint (Int.repr 7))) (Vint (Int.repr 7)) := by
          apply ClightMemAccess.readable_encoded (l := cell)
          · decide
          · simp [cell, Ptrofs.unsigned_zero]
          · simpa only [decode_encode_val] using
              decode_encode_val_general (Vint (Int.repr 7)) Mint32 Mint32
        iapply ClightMemAccess.wsim_load_at_allowed (l := cell) (q := 1) (READ := READ) (SPEC := LOAD)
          (IMG := by clScoped) (CALL_S := by clScoped) (CALL_T := by clScoped)
        isplitl [LIVE POINTS]
        · iapply (ClightMemAccess.owns_zero m Unfreeable ((1 : Iris.Std.Qp) / 2) _ 1 _).mpr
          ieval (rewrite [show Ptrofs.repr 0 = Ptrofs.zero from rfl]) in POINTS
          iframe
        · isplitl [IST]
          · iexact IST
          · iintro ⟨_, IST⟩
            isplitl []
            · ipure_intro; exact ⟨rfl, rfl⟩
            · iexact IST
      · iintro %vs %vt ⟨%EQ, IST⟩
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
      cForceS ((Vint (Int.repr 7))↑ : Any.t.{0})
      cNormS
      iapply wsim_guarantee_src
      isplitl []
      · iunfold ModularExample.contract, fspec_simple, fspec_mk
        isplitl []
        · ipure_intro; rfl
        · iunfold post
          iexists (Int.repr 7)
          ipure_intro; rfl
      · cNormS; cNormT
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro; rfl
        · iexact IST

end
end ClightPlus.Modules.ModularCallee.Proofs.Function
