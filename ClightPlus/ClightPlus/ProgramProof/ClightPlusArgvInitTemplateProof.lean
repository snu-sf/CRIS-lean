/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ClightPlus.ProgramProof.ClightPlusArgvInitTemplate
public import ClightPlus.ProgramProof.ClightPlusStartupProof
public import ClightPlus.Mem.ClightPlusMemN
public import ClightPlus.ProofMode.ClightPlusHoareCall
public import ClightPlus.ProofMode.ClightPlusMaskProof
public import CRIS.Simulations.MSim.TacticsInit
@[expose] public section
namespace ClightPlus.ArgvInitTemplate
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
set_option maxHeartbeats 2000000
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]
variable (args : Startup.arguments) (VALID : Startup.valid_input args)
variable (prog : Clight.program) (pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog)
variable (main : ProgramTemplate.Function («Σ» := «Σ») prog)
variable (MAIN : main.val = fname.funid (Clightdefs.string_of_ident prog.prog_main))
variable (idx : Nat) (fd : Clight.function)
variable (ID : (CEnv.load_genvenv (get_genv prog)).id2blk
  (Clightdefs.string_of_ident prog.prog_main) = some idx)
variable (DEF : (get_genv prog)[idx]? = some (Clightdefs.string_of_ident prog.prog_main,
  ((Gfun (F := Clight.fundef) (V := Ctypes.type) (Ctypes.fundef.Internal fd))↑ : Any.t.{0})))
variable (TYP : Clight.type_of_function fd = InitI.argv_type)
variable (WF : GEnv.wf (get_genv prog)) (sp : specmap.{0} «Σ»)
variable (MEMORY : MemN.sp (get_genv prog) ⊆ sp)
variable (LOOKUP : PartialMap.get? sp.1 main.val = fsp_some (ProgramTemplate.contract prog pre post main))

def source : Mod.t.{0} «Σ» := SMod.to_mod (Γ := Γ) (β := β) sp (N prog args pre post main)
def target : Mod.t.{0} «Σ» := InitI.t_input (Γ := Γ) (β := β) (τ := τ) .U prog (.Argv args) (get_genv prog)

include VALID MAIN ID DEF TYP WF MEMORY LOOKUP in
theorem init_simulation :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
      (source (Γ := Γ) (β := β) (τ := τ) args prog pre post main sp)
      (target (Γ := Γ) (β := β) (τ := τ) args prog) ProgramTemplate.Ist fname.entry := by
  cStartFunSim
  rename_i STATE WFS WFT arg
  irename: (ProgramTemplate.Ist _) => IST
  cNormS
  iapply wsim_take_src_fspec
  iintro %meta_arg
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%EQ, PRE⟩
  subst varg
  iunfold entry_pre in PRE
  icases PRE with ⟨UNINIT, PRE⟩
  simp only [InitI.Init_fun_input]
  rw [ID]
  simp only [FailureMode.unwrap, FailureMode.ccall]
  cNormT
  iapply wsim_tau_tgt
  cNormS; cNormT
  rw [DEF]
  cNormS; cNormT
  cNormS; cNormT
  simp only [Any.upcast_downcast]
  cNormS; cNormT
  simp only [Clight.type_of_fundef, TYP, if_pos]
  cNormS; cNormT
  have Hmem0 : PartialMap.get? (MemN.sp («Σ» := «Σ») (get_genv prog)).1
      (fid MemName.init_mem) = fsp_some (MemA.init_mem_spec («Σ» := «Σ») (get_genv prog)) := by
    unfold MemN.sp MemA.sp
    simp only [LawfulPartialMap.ofList_cons, lookup_insert]
    rfl
  have Hmem : PartialMap.get? sp.1 (fname.funid (fn_name MemName.init_mem)) =
      fsp_some (MemA.init_mem_spec («Σ» := «Σ») (get_genv prog)) := MEMORY.1 _ _ Hmem0
  have Hempty : PartialMap.get? (∅ : specmap «Σ»).1 (fname.funid (fn_name MemName.init_mem)) = none := lookup_empty
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  rw [Hmem, Hempty]
  cNormS; cNormT
  unfold MemA.init_mem_spec
  cHoareCallS (get_public prog) with [UNINIT] as (ret) INIT IST
  · isplitl []
    · ipure_intro
      exact ⟨rfl, WF⟩
    · iexact UNINIT
  · icases INIT with ⟨%Hret, INIT⟩
    subst ret
    simp only [Any.upcast_downcast]
    cNormS; cNormT
    have STEP := StartupProof.construct_rule (R_s := Any.t.{0}) (R_t := Any.t.{0}) (Γ := Γ) (β := β) (τ := τ) sp (get_genv prog) MEMORY
      (sandbox_fnsemmap (source (Γ := Γ) (β := β) (τ := τ) args prog pre post main sp).fnsems)
      (sandbox_fnsemmap (target (Γ := Γ) (β := β) (τ := τ) args prog).fnsems) (ProgramTemplate.Ist STATE)
      (∅, ∅) ibot (ist_with_eq (ProgramTemplate.Ist STATE)) args VALID
    unfold StartupProof.src StartupProof.tgt at STEP
    iapply STEP
    isplitl [IST]
    · iexact IST
    · iintro %argv ⟨ARGV, IST⟩
      imod PRE $$ %argv [INIT ARGV] with ⟨%marg, PRE, POST⟩
      · icases INIT with ⟨GLOBALS, NULL⟩
        iframe
      cNormS; cNormT
      try simp only [FailureMode.ccall]
      cStepsS; cStepsT
      try iapply wsim_tau_src
      try iapply wsim_tau_tgt
      simp only [fn_name, fnsig]
      have Hmain : PartialMap.get? sp.1 (fname.funid (Clightdefs.string_of_ident prog.prog_main)) =
          fsp_some (ProgramTemplate.contract prog pre post main) := by
        rw [← MAIN]
        exact LOOKUP
      have HemptyMain : PartialMap.get? (∅ : specmap «Σ»).1
          (fname.funid (Clightdefs.string_of_ident prog.prog_main)) = none := lookup_empty
      rw [Hmain, HemptyMain]
      cNormS; cNormT
      unfold ProgramTemplate.contract
      cHoareCallS marg with [PRE] as (ret) RESULT IST
      · iexact PRE
      · imod POST $$ %ret RESULT with %Hret
        rcases Hret with ⟨i, rfl⟩
        simp only [Any.upcast_downcast]
        cNormS; cNormT
        unfold InitI.is_int_mode
        cNormS; cNormT
        cForceS ((Vint i)↑ : Any.t.{0})
        cNormS
        iapply wsim_guarantee_src
        isplitl []
        · iunfold spec, fspec_simple, fspec_mk
          isplitl []
          · ipure_intro; rfl
          · ipure_intro; exact ⟨i, rfl⟩
        · cNormS; cNormT
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro; rfl
          · iexact IST

include VALID MAIN ID DEF TYP WF MEMORY LOOKUP in
theorem init_refinement :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (target (Γ := Γ) (β := β) (τ := τ) args prog)
      (source (Γ := Γ) (β := β) (τ := τ) args prog pre post main sp) := by
  iapply main_adequacy (Γ := Γ) (β := β) (τ := τ) _ _ ProgramTemplate.Ist
  have SIM := init_simulation (Γ := Γ) (β := β) (τ := τ) args VALID prog pre post main MAIN idx fd ID DEF TYP WF sp MEMORY LOOKUP
  cStartModSim
  · iemp_intro
  · exact SIM

include τ crisG0 in
theorem cancelled_init_refinement :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (SMod.to_mod (Γ := Γ) (β := β) ∅ (SMod.cancel (N prog args pre post main)))
      (InitI.t_input (Γ := Γ) (β := β) (τ := τ) .N prog (.Argv args) (get_genv prog)) := by
  apply mask_refinement (Γ := Γ) (β := β) (τ := τ)
  · rfl
  · rfl
  · intro fn entry H
    simp only [InitI.t_input, SMod.to_mod, SMod.fnsems, InitI.Mod_input, InitI.entry_module,
      PartialMap.get?, Std.ExtTreeMap.getElem?_map] at H
    have E := H
    change (PartialMap.get? (PartialMap.singleton fname.entry
      (some (msk_real (msk_scp [] msk_true),
        (none, InitI.Init_fun_input («Σ» := «Σ») .N prog (.Argv args) (get_genv prog)))) : fnsemmap «Σ») fn).map _ = _ at E
    cases L : PartialMap.get? (PartialMap.singleton fname.entry
      (some (msk_real (msk_scp [] msk_true),
        (none, InitI.Init_fun_input («Σ» := «Σ») .N prog (.Argv args) (get_genv prog)))) : fnsemmap «Σ») fn with
    | none => simp [L] at E
    | some e =>
      rw [lookup_singleton_Some] at L
      obtain ⟨rfl, rfl⟩ := L
      simp only [lookup_singleton, Option.map, Option.some.injEq] at E
      subst entry
      refine ⟨msk_real (msk_scp [] msk_true), ProgramTemplate.contract_mask,
        _, rfl, ?_, real_scope_sub []⟩
      simp only [SMod.to_mod, SMod.fnsems, SMod.cancel, N, ProgramTemplate.singleton,
        PartialMap.get?, Std.ExtTreeMap.getElem?_map, lookup_singleton, Option.map]
      rfl
end
end ClightPlus.ArgvInitTemplate
