/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ClightPlus.ProgramProof.ClightPlusModulegenProof
public import ClightPlus.ProgramProof.ClightPlusArgvInitTemplateProof
public import ClightPlus.ProgramProof.ClightPlusExternalTemplate
public import ClightPlus.Mem.UN.ClightPlusMemNCancel
public import CRIS.Cancellation.Cancel
public import CRIS.Simulations.CtxRefine.CtxRefineFacts
@[expose] public section
namespace ClightPlus.ArgvWholeTemplate
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
set_option maxHeartbeats 4000000
set_option smartUnfolding false
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]
variable (prog : Clight.program) (args : Startup.arguments)

/-- Executable endpoints depend only on the fixed program and failure mode. -/
def raw (mode : FailureMode.t) : Mod.t.{0} «Σ» :=
  InitI.t_input (Γ := Γ) (β := β) (τ := τ) mode prog (.Argv args) (get_genv prog) ★
  SMod.to_mod (Γ := Γ) (β := β) ∅ (ProgramTemplate.raw prog mode) ★
  MemI.t_mode (Γ := Γ) (β := β) (τ := τ) (get_genv prog) mode ★
  ExtI.Default_mode (Γ := Γ) (β := β) (τ := τ) mode

variable (pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog)
variable (main : ProgramTemplate.Function («Σ» := «Σ») prog)

def annotated : SMod.t.{0} «Σ» :=
  ArgvInitTemplate.N prog args pre post main ☆ ProgramTemplate.N prog pre post ☆
    MemN.Mod (get_genv prog) ☆ ExternalTemplate.N

def sp : specmap.{0} «Σ» := SMod.sp_from (annotated prog args pre post main)

variable (VALID : Startup.valid_input args)
variable (MAIN : main.val = fname.funid (Clightdefs.string_of_ident prog.prog_main))
variable (idx : Nat) (fd : Clight.function)
variable (ID : (CEnv.load_genvenv (get_genv prog)).id2blk
  (Clightdefs.string_of_ident prog.prog_main) = some idx)
variable (DEF : (get_genv prog)[idx]? = some (Clightdefs.string_of_ident prog.prog_main,
  ((Gfun (F := Clight.fundef) (V := Ctypes.type) (Ctypes.fundef.Internal fd))↑ : Any.t.{0})))
variable (TYP : Clight.type_of_function fd = InitI.argv_type)
variable (WF : GEnv.wf (get_genv prog))
variable (MEMORY : MemN.sp (get_genv prog) ⊆ sp prog args pre post main)
variable (LOOKUP : PartialMap.get? (sp prog args pre post main).1 main.val =
  fsp_some (ProgramTemplate.contract prog pre post main))
variable (ENTRY : PartialMap.get? (sp prog args pre post main).1 fname.entry =
  fsp_some (ArgvInitTemplate.spec prog args pre post main))
variable (FUNCTIONS : ProgramTemplate.FunctionProofs (Γ := Γ) (β := β) (τ := τ)
  prog pre post (sp prog args pre post main))

variable (FUNCTION_REFINEMENT : ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
  (ProgramTemplate.target (Γ := Γ) (β := β) (τ := τ) prog)
  (ProgramTemplate.source (Γ := Γ) (β := β) (τ := τ)
    prog pre post (sp prog args pre post main)))

include VALID MAIN ID DEF TYP WF MEMORY LOOKUP FUNCTION_REFINEMENT in
theorem contextual_of_refinement : MemA.InitCond (get_genv prog) ⊢@{iProp «Σ»}
    ctx_refines (Γ := Γ) (β := β) (raw (Γ := Γ) (β := β) (τ := τ) prog args .U)
      (SMod.to_mod (Γ := Γ) (β := β) (sp prog args pre post main) (annotated prog args pre post main)) := by
  iintro MEM
  unfold raw annotated
  rw [SMod.to_mod_add, SMod.to_mod_add, SMod.to_mod_add]
  iapply ctxr_compose_hor
  isplitl []
  · exact ArgvInitTemplate.init_refinement (Γ := Γ) (β := β) (τ := τ)
      args VALID prog pre post main MAIN idx fd ID DEF TYP WF _ MEMORY LOOKUP
  · iapply ctxr_compose_hor
    isplitl []
    · exact FUNCTION_REFINEMENT
    · iapply ctxr_compose_hor
      isplitl [MEM]
      · ihave REF := MemUNProof.ctx_refines_mem (Γ := Γ) (β := β) (τ := τ)
          (get_genv prog) (sp prog args pre post main) MEMORY $$ MEM
        iunfold MemI.t, MemN.t in REF
        ieval (change ctx_refines (Γ := Γ) (β := β) (MemI.t_mode (Γ := Γ) (β := β) (τ := τ) (get_genv prog) .U) _ ⊢ _) in REF
        iexact REF
      · exact ExternalTemplate.refinement (Γ := Γ) (β := β) (τ := τ) _

include VALID MAIN ID DEF TYP WF MEMORY LOOKUP FUNCTIONS in
theorem contextual : MemA.InitCond (get_genv prog) ⊢@{iProp «Σ»}
    ctx_refines (Γ := Γ) (β := β) (raw (Γ := Γ) (β := β) (τ := τ) prog args .U)
      (SMod.to_mod (Γ := Γ) (β := β) (sp prog args pre post main) (annotated prog args pre post main)) := by
  exact contextual_of_refinement prog args pre post main VALID MAIN idx fd ID DEF TYP WF MEMORY LOOKUP (ProgramTemplate.refinement (Γ := Γ) (β := β) (τ := τ) prog pre post _ FUNCTIONS)

include τ crisG0 in
theorem cancelled : ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
    (SMod.to_mod (Γ := Γ) (β := β) ∅ (SMod.cancel (annotated prog args pre post main)))
    (raw (Γ := Γ) (β := β) (τ := τ) prog args .N) := by
  unfold raw annotated
  rw [SMod.cancel_add, SMod.cancel_add, SMod.cancel_add,
    SMod.to_mod_add, SMod.to_mod_add, SMod.to_mod_add]
  iapply ctxr_compose_hor
  isplitl []
  · exact ArgvInitTemplate.cancelled_init_refinement (Γ := Γ) (β := β) (τ := τ) args prog pre post main
  · iapply ctxr_compose_hor
    isplitl []
    · exact cancelled_program_refinement (Γ := Γ) (β := β) (τ := τ) prog pre post
    · iapply ctxr_compose_hor
      isplitl []
      · exact cancelled_memory_refinement (Γ := Γ) (β := β) (τ := τ) (get_genv prog)
      · exact ExternalTemplate.cancelled_refinement (Γ := Γ) (β := β) (τ := τ)

include ENTRY in
theorem erase :
    iprop(ArgvInitTemplate.entry_pre prog args pre post main ∗ Cancel.init_res (Γ := Γ) (α := α) (β := β) (τ := τ)) ⊢
      refines (Γ := Γ) (β := β)
        (SMod.to_mod (Γ := Γ) (β := β) (sp prog args pre post main) (annotated prog args pre post main))
        (SMod.to_mod (Γ := Γ) (β := β) ∅ (SMod.cancel (annotated prog args pre post main))) := by
  iintro ⟨PRE, CANCEL⟩
  iapply refines_trans
  isplitl []
  · iapply ctxr_refines
    apply Cancel.prepare (Γ := Γ) (β := β) (τ := τ)
      (sp prog args pre post main) (sp prog args pre post main) (annotated prog args pre post main)
    · intro fn arg mask p FIND fc NE
      exact (NE rfl).elim
    · rfl
    · intro H
      cases H
  · iunfold sp
    iapply Cancel.cancel (Γ := Γ) (β := β) (τ := τ) (annotated prog args pre post main)
      ((ArgvInitTemplate.spec prog args pre post main).precond ())
      ((ArgvInitTemplate.spec prog args pre post main).postcond ())
    · apply SMod.cancellable_add
      · exact ArgvInitTemplate.init_cancellable _ _ _ _ _
      · apply SMod.cancellable_add
        · exact ProgramTemplate.N_cancellable _ _ _
        · apply SMod.cancellable_add
          · exact memory_cancellable _
          · exact ExternalTemplate.cancellable
    · change fspec_flat (PartialMap.get? (sp prog args pre post main).1 fname.entry) _ _
      rw [ENTRY]
      exact fspec_to_rel_satisfy _ _
    · intro va a
      iunfold ArgvInitTemplate.spec, fspec_simple, fspec_mk
      iintro ⟨EQ, _⟩
      iexact EQ
    · iunfold Cancel.init_res in CANCEL
      icases CANCEL with ⟨_, _, _, HTID, HYIELD⟩
      isplitl [PRE]
      · iunfold ArgvInitTemplate.spec, fspec_simple, fspec_mk
        isplitl []
        · ipure_intro; rfl
        · iexact PRE
      · iframe

include VALID MAIN ID DEF TYP WF MEMORY LOOKUP ENTRY FUNCTION_REFINEMENT in
theorem refinement_of_refinement :
    iprop(MemA.InitCond (get_genv prog) ∗
      ArgvInitTemplate.entry_pre prog args pre post main ∗ Cancel.init_res (Γ := Γ) (α := α) (β := β) (τ := τ)) ⊢
      refines (Γ := Γ) (β := β)
        (raw (Γ := Γ) (β := β) (τ := τ) prog args .U)
        (raw (Γ := Γ) (β := β) (τ := τ) prog args .N) := by
  iintro ⟨MEM, PRE, CANCEL⟩
  iapply refines_trans
  isplitl [MEM]
  · iapply ctxr_refines
    iapply contextual_of_refinement prog args pre post main VALID MAIN idx fd ID DEF TYP WF MEMORY LOOKUP FUNCTION_REFINEMENT
    iexact MEM
  · iapply refines_trans
    isplitl [PRE CANCEL]
    · iapply erase prog args pre post main ENTRY
      iframe
    · iapply ctxr_refines
      exact cancelled (Γ := Γ) (β := β) (τ := τ) prog args pre post main
include VALID MAIN ID DEF TYP WF MEMORY LOOKUP ENTRY FUNCTIONS in
theorem refinement :
    iprop(MemA.InitCond (get_genv prog) ∗
      ArgvInitTemplate.entry_pre prog args pre post main ∗ Cancel.init_res (Γ := Γ) (α := α) (β := β) (τ := τ)) ⊢
      refines (Γ := Γ) (β := β)
        (raw (Γ := Γ) (β := β) (τ := τ) prog args .U)
        (raw (Γ := Γ) (β := β) (τ := τ) prog args .N) := by
  exact refinement_of_refinement prog args pre post main VALID MAIN idx fd ID DEF TYP WF MEMORY LOOKUP ENTRY (ProgramTemplate.refinement (Γ := Γ) (β := β) (τ := τ) prog pre post _ FUNCTIONS)

end
end ClightPlus.ArgvWholeTemplate
