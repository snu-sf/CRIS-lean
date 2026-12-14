module
public import ClightPlus.ProgramProof.ClightPlusModuleInterface
public import ClightPlus.CompilerProof.ClightPlusgenLink
public import ClightPlus.ProgramProof.ClightPlusArgsCertification
@[expose] public section
namespace ClightPlus.ModularCertification
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode ModuleTemplate
set_option smartUnfolding false
set_option maxHeartbeats 4000000
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

/-- Composition of independent proofs uses one ambient contract map. -/
theorem modules_refinement (units : List (Interface «Σ»)) (env : Environment)
    (args : Startup.arguments) (VALID : Startup.valid_input args) (sp : specmap.{0} «Σ»)
    (PROOFS : ∀ u ∈ units, ModuleProof (Γ := Γ) (β := β) (τ := τ) u)
    (BINDINGS : ∀ u ∈ units, u.requirements env ∧ u.imports env args ⊆ sp ∧
      SMod.sp_from (ModuleTemplate.N u.prog env (u.pre env args) (u.post env args)) ⊆ sp)
    (MEMORY : MemN.sp env.genv ⊆ sp) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (Mod.addL (units.map (fun u =>
        ModuleTemplate.target (Γ := Γ) (β := β) (τ := τ) u.prog env)))
      (Mod.addL (units.map (fun u =>
        ModuleTemplate.source (Γ := Γ) (β := β) (τ := τ)
          u.prog env (u.pre env args) (u.post env args) sp))) := by
  induction units with
  | nil =>
    simpa only [List.map_nil] using
      (ctxr_refl (Γ := Γ) (β := β) (Mod.addL ([] : List (Mod.t.{0} «Σ»))))
  | cons u units ih =>
    change ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β) (_ ★ _) (_ ★ _)
    iapply ctxr_compose_hor (Γ := Γ) (β := β)
    isplitl []
    · iapply main_adequacy (Γ := Γ) (β := β) (τ := τ) _ _ ModuleTemplate.Ist
      obtain ⟨REQ, IMP, LOCAL⟩ := BINDINGS u List.mem_cons_self
      exact PROOFS u List.mem_cons_self env args VALID sp REQ IMP LOCAL MEMORY
    · exact ih
        (fun u h => PROOFS u (List.mem_cons_of_mem _ h))
        (fun u h => BINDINGS u (List.mem_cons_of_mem _ h))

/-- Generated agreement identifies the combined annotations with the contracts used
by startup. Same-mode linking fixes the executable program on the other side. -/
theorem program_refinement (units : List (Interface «Σ»))
    (srcs : Coqlib.nlist Clight.program) (prog : Clight.program)
    (SOURCES : nlist2list srcs = units.map Interface.prog)
    (CHK : List.Forall
      (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true) (nlist2list srcs))
    (ND : List.Forall (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs))
    (LINK : link_list srcs = some prog)
    (args : Startup.arguments) (VALID : Startup.valid_input args)
    (pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog) (sp : specmap.{0} «Σ»)
    (PROOFS : ∀ u ∈ units, ModuleProof (Γ := Γ) (β := β) (τ := τ) u)
    (BINDINGS : ∀ u ∈ units, u.requirements (.ofProgram prog) ∧
      u.imports (.ofProgram prog) args ⊆ sp ∧
      SMod.sp_from (ModuleTemplate.N u.prog (.ofProgram prog)
        (u.pre (.ofProgram prog) args) (u.post (.ofProgram prog) args)) ⊆ sp)
    (MEMORY : MemN.sp (get_genv prog) ⊆ sp)
    (AGREEMENT : SMod.addL (units.map (fun u =>
      ModuleTemplate.N u.prog (.ofProgram prog)
        (u.pre (.ofProgram prog) args) (u.post (.ofProgram prog) args))) =
      ProgramTemplate.N prog pre post) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (ProgramTemplate.target (Γ := Γ) (β := β) (τ := τ) prog)
      (ProgramTemplate.source (Γ := Γ) (β := β) (τ := τ) prog pre post sp) := by
  have HLINK := compile_link_eq_mode (Γ := Γ) (β := β) (τ := τ) .U
    srcs prog (get_genv prog) (get_ce prog) (get_public prog) CHK ND LINK
  rw [SOURCES, List.map_map] at HLINK
  have HANN := congrArg (SMod.to_mod (Γ := Γ) (β := β) sp) AGREEMENT
  rw [SMod.to_mod_addL, List.map_map] at HANN
  have REF := modules_refinement (Γ := Γ) (β := β) (τ := τ)
    units (.ofProgram prog) args VALID sp PROOFS BINDINGS MEMORY
  change ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
    (SMod.to_mod (Γ := Γ) (β := β) ∅ (ProgramTemplate.raw prog .U))
    (SMod.to_mod (Γ := Γ) (β := β) sp (ProgramTemplate.N prog pre post))
  unfold ProgramTemplate.raw ProgramTemplate.genv
  rw [← HLINK, ← HANN]
  exact REF

/-- The assembler supplies checked linking and contract agreement facts, while each
unit supplies its environment-independent proof. -/
structure ProgramAssembly (prog : Clight.program) (args : Startup.arguments)
    (pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog) (sp : specmap.{0} «Σ») where
  units : List (Interface «Σ»)
  srcs : Coqlib.nlist Clight.program
  sources : nlist2list srcs = units.map Interface.prog
  identifiers : List.Forall
    (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true) (nlist2list srcs)
  unique : List.Forall (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs)
  linked : link_list srcs = some prog
  proofs : ∀ u ∈ units, ModuleProof (Γ := Γ) (β := β) (τ := τ) u
  bindings : ∀ u ∈ units, u.requirements (.ofProgram prog) ∧
    u.imports (.ofProgram prog) args ⊆ sp ∧
    SMod.sp_from (ModuleTemplate.N u.prog (.ofProgram prog)
      (u.pre (.ofProgram prog) args) (u.post (.ofProgram prog) args)) ⊆ sp
  agreement : SMod.addL (units.map (fun u =>
    ModuleTemplate.N u.prog (.ofProgram prog)
      (u.pre (.ofProgram prog) args) (u.post (.ofProgram prog) args))) =
    ProgramTemplate.N prog pre post

theorem ProgramAssembly.refinement {prog : Clight.program} {args : Startup.arguments}
    {pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog} {sp : specmap.{0} «Σ»}
    (a : ProgramAssembly (Γ := Γ) (β := β) (τ := τ) prog args pre post sp)
    (valid : Startup.valid_input args) (memory : MemN.sp (get_genv prog) ⊆ sp) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (ProgramTemplate.target (Γ := Γ) (β := β) (τ := τ) prog)
      (ProgramTemplate.source (Γ := Γ) (β := β) (τ := τ) prog pre post sp) :=
  program_refinement a.units a.srcs prog a.sources a.identifiers a.unique a.linked
    args valid pre post sp a.proofs a.bindings memory a.agreement

/-- Assembly chooses each module's annotations and proves both directions of contract use. -/
structure AdaptedProgramAssembly (prog : Clight.program) (args : Startup.arguments)
    (pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog) (sp : specmap.{0} «Σ») where
  units : List (Interface «Σ»)
  srcs : Coqlib.nlist Clight.program
  sources : nlist2list srcs = units.map Interface.prog
  identifiers : List.Forall
    (fun p => (p.prog_defs.map Prod.fst).all chk_ident = true) (nlist2list srcs)
  unique : List.Forall (fun p => (p.prog_defs.map Prod.fst).Nodup) (nlist2list srcs)
  linked : link_list srcs = some prog
  proofs : ∀ u ∈ units, IndependentProof (Γ := Γ) (β := β) (τ := τ) u
  selectedPre : (u : Interface «Σ») → Conditions («Σ» := «Σ») u.prog (.ofProgram prog)
  selectedPost : (u : Interface «Σ») → Conditions («Σ» := «Σ») u.prog (.ofProgram prog)
  bindings : ∀ u ∈ units, u.requirements (.ofProgram prog) ∧
    Supports sp (u.imports (.ofProgram prog) args)
  providers : ∀ u ∈ units, ∀ fn, ⊢@{iProp «Σ»} fspec_imply
    (fspec_to_rel (ModuleTemplate.contract u.prog (.ofProgram prog)
      (u.pre (.ofProgram prog) args) (u.post (.ofProgram prog) args) fn))
    (fspec_to_rel (ModuleTemplate.contract u.prog (.ofProgram prog)
      (selectedPre u) (selectedPost u) fn))
  agreement : SMod.addL (units.map (fun u =>
    ModuleTemplate.N u.prog (.ofProgram prog) (selectedPre u) (selectedPost u))) =
    ProgramTemplate.N prog pre post

theorem AdaptedProgramAssembly.refinement {prog : Clight.program} {args : Startup.arguments}
    {pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog} {sp : specmap.{0} «Σ»}
    (a : AdaptedProgramAssembly (Γ := Γ) (β := β) (τ := τ) prog args pre post sp)
    (valid : Startup.valid_input args) (memory : MemN.sp (get_genv prog) ⊆ sp) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (ProgramTemplate.target (Γ := Γ) (β := β) (τ := τ) prog)
      (ProgramTemplate.source (Γ := Γ) (β := β) (τ := τ) prog pre post sp) := by
  have compose : ∀ units : List (Interface «Σ»),
      (∀ u ∈ units, u ∈ a.units) →
      ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
        (Mod.addL (units.map (fun u => ModuleTemplate.target (Γ := Γ) (β := β) (τ := τ)
          u.prog (.ofProgram prog))))
        (Mod.addL (units.map (fun u => ModuleTemplate.source (Γ := Γ) (β := β) (τ := τ)
          u.prog (.ofProgram prog) (a.selectedPre u) (a.selectedPost u) sp))) := by
    intro units
    induction units with
    | nil =>
      intro _
      simpa only [List.map_nil] using
        (ctxr_refl (Γ := Γ) (β := β) (Mod.addL ([] : List (Mod.t.{0} «Σ»))))
    | cons u units ih =>
      intro incl
      have IN := incl u List.mem_cons_self
      change ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β) (_ ★ _) (_ ★ _)
      iapply ctxr_compose_hor (Γ := Γ) (β := β)
      isplitl []
      · iapply ctxr_trans (M2 := ModuleTemplate.source (Γ := Γ) (β := β) (τ := τ)
          u.prog (.ofProgram prog) (u.pre (.ofProgram prog) args)
          (u.post (.ofProgram prog) args) sp)
        isplitl []
        · iapply main_adequacy (Γ := Γ) (β := β) (τ := τ) _ _ ModuleTemplate.Ist
          exact a.proofs u IN _ args valid sp (a.bindings u IN).1 (a.bindings u IN).2 memory
        · exact annotation_refinement u.prog (.ofProgram prog) _ _ _ _ sp (a.providers u IN)
      · exact ih (fun u h => incl u (List.mem_cons_of_mem _ h))
  have HLINK := compile_link_eq_mode (Γ := Γ) (β := β) (τ := τ) .U
    a.srcs prog (get_genv prog) (get_ce prog) (get_public prog)
    a.identifiers a.unique a.linked
  rw [a.sources, List.map_map] at HLINK
  have HANN := congrArg (SMod.to_mod (Γ := Γ) (β := β) sp) a.agreement
  rw [SMod.to_mod_addL, List.map_map] at HANN
  change ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
    (SMod.to_mod (Γ := Γ) (β := β) ∅ (ProgramTemplate.raw prog .U))
    (SMod.to_mod (Γ := Γ) (β := β) sp (ProgramTemplate.N prog pre post))
  unfold ProgramTemplate.raw ProgramTemplate.genv
  rw [← HLINK, ← HANN]
  exact compose a.units (fun _ h => h)

/-- Startup facts and the application-specific resource initialization obligation. -/
structure LegacyAssembly (prog : Clight.program) (args : Startup.arguments) where
  pre : ProgramTemplate.Conditions («Σ» := «Σ») prog
  post : ProgramTemplate.Conditions («Σ» := «Σ») prog
  main : ProgramTemplate.Function («Σ» := «Σ») prog
  main_name : main.val = fname.funid (Clightdefs.string_of_ident prog.prog_main)
  idx : Nat
  fd : Clight.function
  main_id : (CEnv.load_genvenv (get_genv prog)).id2blk
    (Clightdefs.string_of_ident prog.prog_main) = some idx
  main_def : (get_genv prog)[idx]? = some (Clightdefs.string_of_ident prog.prog_main,
    ((Gfun (F := Clight.fundef) (V := Ctypes.type) (Ctypes.fundef.Internal fd))↑ : Any.t.{0}))
  main_type : Clight.type_of_function fd = Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default
  environment_wf : GEnv.wf (get_genv prog)
  memory : MemN.sp (get_genv prog) ⊆ WholeTemplate.sp prog pre post main
  main_lookup : PartialMap.get? (WholeTemplate.sp prog pre post main).1 main.val =
    fsp_some (ProgramTemplate.contract prog pre post main)
  entry_lookup : PartialMap.get? (WholeTemplate.sp prog pre post main).1 fname.entry =
    fsp_some (InitTemplate.spec prog pre post main)
  program : Startup.valid_input args →
    MemN.sp (get_genv prog) ⊆ WholeTemplate.sp prog pre post main →
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (ProgramTemplate.target (Γ := Γ) (β := β) (τ := τ) prog)
      (ProgramTemplate.source (Γ := Γ) (β := β) (τ := τ)
        prog pre post (WholeTemplate.sp prog pre post main))
  meta_arg : Any.t.{0}
  entry_resources : uninit (1 / 2 : Iris.Std.Qp) ⊢@{iProp «Σ»}
    InitTemplate.entry_pre prog pre post main meta_arg

theorem LegacyAssembly.refinement {prog : Clight.program} {args : Startup.arguments}
    (a : LegacyAssembly (Γ := Γ) (β := β) (τ := τ) prog args)
    (valid : Startup.valid_input args) :
    iprop(MemA.InitCond (get_genv prog) ∗ uninit (1 / 2 : Iris.Std.Qp) ∗
      Cancel.init_res (Γ := Γ) (β := β) (τ := τ)) ⊢
    refines (Γ := Γ) (β := β)
      (WholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog .U)
      (WholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog .N) := by
  iintro ⟨MEM, U, CANCEL⟩
  iapply WholeTemplate.refinement_of_refinement prog a.pre a.post a.main
    a.main_name a.idx a.fd a.main_id a.main_def a.main_type
    a.environment_wf a.memory a.main_lookup a.entry_lookup
    (a.program valid a.memory) a.meta_arg
  isplitl [MEM]
  · iexact MEM
  isplitl [U]
  · iapply a.entry_resources
    iexact U
  · iexact CANCEL

/-- Startup facts and the application-specific resource initialization obligation. -/
structure ArgvAssembly (prog : Clight.program) (args : Startup.arguments) where
  pre : ProgramTemplate.Conditions («Σ» := «Σ») prog
  post : ProgramTemplate.Conditions («Σ» := «Σ») prog
  main : ProgramTemplate.Function («Σ» := «Σ») prog
  main_name : main.val = fname.funid (Clightdefs.string_of_ident prog.prog_main)
  idx : Nat
  fd : Clight.function
  main_id : (CEnv.load_genvenv (get_genv prog)).id2blk
    (Clightdefs.string_of_ident prog.prog_main) = some idx
  main_def : (get_genv prog)[idx]? = some (Clightdefs.string_of_ident prog.prog_main,
    ((Gfun (F := Clight.fundef) (V := Ctypes.type) (Ctypes.fundef.Internal fd))↑ : Any.t.{0}))
  main_type : Clight.type_of_function fd = InitI.argv_type
  environment_wf : GEnv.wf (get_genv prog)
  memory : MemN.sp (get_genv prog) ⊆ ArgvWholeTemplate.sp prog args pre post main
  main_lookup : PartialMap.get? (ArgvWholeTemplate.sp prog args pre post main).1 main.val =
    fsp_some (ProgramTemplate.contract prog pre post main)
  entry_lookup : PartialMap.get? (ArgvWholeTemplate.sp prog args pre post main).1 fname.entry =
    fsp_some (ArgvInitTemplate.spec prog args pre post main)
  program : Startup.valid_input args →
    MemN.sp (get_genv prog) ⊆ ArgvWholeTemplate.sp prog args pre post main →
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (ProgramTemplate.target (Γ := Γ) (β := β) (τ := τ) prog)
      (ProgramTemplate.source (Γ := Γ) (β := β) (τ := τ)
        prog pre post (ArgvWholeTemplate.sp prog args pre post main))
  entry_resources : uninit (1 / 2 : Iris.Std.Qp) ⊢@{iProp «Σ»}
    ArgvInitTemplate.entry_pre prog args pre post main

theorem ArgvAssembly.refinement {prog : Clight.program} {args : Startup.arguments}
    (a : ArgvAssembly (Γ := Γ) (β := β) (τ := τ) prog args)
    (valid : Startup.valid_input args) :
    iprop(MemA.InitCond (get_genv prog) ∗ uninit (1 / 2 : Iris.Std.Qp) ∗
      Cancel.init_res (Γ := Γ) (β := β) (τ := τ)) ⊢
    refines (Γ := Γ) (β := β)
      (ArgvWholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog args .U)
      (ArgvWholeTemplate.raw (Γ := Γ) (β := β) (τ := τ) prog args .N) := by
  iintro ⟨MEM, U, CANCEL⟩
  iapply ArgvWholeTemplate.refinement_of_refinement prog args a.pre a.post a.main
    valid a.main_name a.idx a.fd a.main_id a.main_def a.main_type
    a.environment_wf a.memory a.main_lookup a.entry_lookup
    (a.program valid a.memory)
  isplitl [MEM]
  · iexact MEM
  isplitl [U]
  · iapply a.entry_resources
    iexact U
  · iexact CANCEL
end
end ClightPlus.ModularCertification
