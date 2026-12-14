module
public import ClightPlus.Mem.ClightPlusMemLookup
public import ClightPlus.ProofMode.ClightPlusFunctionStart
public import ClightPlus.Examples.Pointer.PointerAST
public import ClightPlus.ProgramProof.ClightPlusWholeTemplate
public import ClightPlus.ProofMode.ClightPlusMemTactics
public import ClightPlus.ProofMode.CProofMode
public import ClightPlus.Verification.ClightPlusFunctionAuto
public import ClightPlus.Verification.ClightPlusProofAuto
public import ClightPlus.Verification.ClightPlusVariadicPointerSupport
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Pointer
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
open AST Ctypes Clight
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

def compiled (mode : FailureMode.t) (f : Clight.function) : fbody.{0} «Σ» :=
  FailureMode.cfun mode (fntyp (List val) val)
    (Variadic.interp_function (get_genv prog) (get_ce prog) (get_public prog) f mode)

theorem raw_functions (mode : FailureMode.t) :
    (ProgramTemplate.raw («Σ» := «Σ») prog mode).fnsems =
      PartialMap.insert
        (PartialMap.insert ∅ (fname.funid "main")
          (some (msk_real (msk_scp [] msk_true), (none, compiled mode f_main))))
        (fname.funid "bump")
          (some (msk_real (msk_scp [] msk_true), (none, compiled mode f_bump))) := by
  simp only [ProgramTemplate.raw, compile_mode, pointer_defs, global_definitions, get_fnsems_mode]
  simp only [compiled, ProgramTemplate.genv, _main, _bump, Clightdefs.string_of_ident_of_string]

def bump : ProgramTemplate.Function («Σ» := «Σ») prog :=
  ⟨fname.funid "bump", by
    change (PartialMap.get? _ _).isSome = true
    rw [raw_functions, lookup_insert]
    rfl⟩

def pre (fn : ProgramTemplate.Function («Σ» := «Σ») prog) (marg arg : Any.t.{0}) : iProp «Σ» :=
  if fn.val = fname.funid "bump" then
    iprop(∃ (m : metadata) (b : block) (n : Int.int),
      ⌜marg = ((m, b, n)↑ : Any.t.{0}) ∧ arg = (([Vptr b Ptrofs.zero])↑ : Any.t.{0})⌝ ∗
      (live[m, Local, (1 : Iris.Std.Qp)] (Vptr b Ptrofs.zero)) ∗
      (Vptr b Ptrofs.zero ↦[m, (1 : Iris.Std.Qp)] encode_val Mint32 (Vint n)))
  else iprop(⌜arg = (([] : List val)↑ : Any.t.{0})⌝)

def post (fn : ProgramTemplate.Function («Σ» := «Σ») prog) (marg ret : Any.t.{0}) : iProp «Σ» :=
  if fn.val = fname.funid "bump" then
    iprop(∃ (m : metadata) (b : block) (n : Int.int),
      ⌜marg = ((m, b, n)↑ : Any.t.{0}) ∧ ret = (Vundef↑ : Any.t.{0})⌝ ∗
      (live[m, Local, (1 : Iris.Std.Qp)] (Vptr b Ptrofs.zero)) ∗
      (Vptr b Ptrofs.zero ↦[m, (1 : Iris.Std.Qp)] encode_val Mint32 (Vint (Int.add n Int.one))))
  else iprop(∃ n : Int.int, ⌜ret = ((Vint n)↑ : Any.t.{0})⌝)

variable (sp : specmap.{0} «Σ»)
variable (PROGRAM : SMod.sp_from (ProgramTemplate.N prog pre post) ⊆ sp)
variable (MEMORY : MemN.sp (get_genv prog) ⊆ sp)

local notation "source" => ProgramTemplate.source (Γ := Γ) (β := β) (τ := τ) prog pre post sp
local notation "target" => ProgramTemplate.target (Γ := Γ) (β := β) (τ := τ) prog

include MEMORY in
theorem bump_simulation :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open source target
      ProgramTemplate.Ist (fname.funid "bump") := by
  have LOAD := MemN.lookup_load_of_inclusion (get_genv prog) MEMORY
  have STORE := MemN.lookup_store_of_inclusion (get_genv prog) MEMORY
  refine cStart_sim_fun_intro
    (fs := SB.sandbox_body (ProgramTemplate.contract_mask («Σ» := «Σ»),
      SModTr.trans_fnsem (Γ := Γ) (β := β) sp
        (fsp_some (ProgramTemplate.contract («Σ» := «Σ») prog pre post bump), compiled .N f_bump)))
    (ft := SB.sandbox_body (msk_real (msk_scp [] msk_true),
      SModTr.trans_fnsem (Γ := Γ) (β := β) ∅ (none, compiled .U f_bump))) ?_ ?_ ?_
  · intro _ _
    rw [sandbox_fnsemmap_lookup,
      ProgramTemplate.source_lookup (Γ := Γ) (β := β) (τ := τ)
        prog pre post sp (fname.funid "bump"),
      raw_functions, lookup_insert]
    have IN : fname.funid "bump" ∈ FinMapDom.dom
        (ProgramTemplate.raw («Σ» := «Σ») prog .N).fnsems :=
      (bump («Σ» := «Σ»)).property
    simp only [ProgramTemplate.attach, dite_eq_left IN, Option.map_some]
    rfl
  · intro _ _
    simp only [sandbox_fnsemmap_lookup, ProgramTemplate.target, ProgramTemplate.U,
      SMod.to_mod, Mod.fnsems, SMod.fnsems, cStart_lookup_extTreeMap_map]
    rw [raw_functions, lookup_insert]
    rfl
  · intro STATE _ _
    _cStart_fun_body
    irename: (ProgramTemplate.Ist _) => IST
    cNormS
    iapply wsim_take_src_fspec
    iintro %marg
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold ProgramTemplate.contract, fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%EQ, PRE⟩
    subst varg
    iunfold pre in PRE
    simp only [bump, ↓reduceIte] at *
    icases PRE with ⟨%m, %b, %n, %EQ, LIVE, POINTS⟩
    rcases EQ with ⟨rfl, rfl⟩
    unfold compiled FailureMode.cfun
    simp only [Any.upcast_downcast, FailureMode.unwrap]
    cNormS; cNormT
    iapply wsim_tau_tgt
    simp only [SRed.bind, SBRed.bind]
    -- Isolate the value-returning body from the dynamically typed contract wrapper.
    iapply wsim_bind_ibot (QQ := fun vs vt => iprop(⌜vs = Vundef ∧ vt = Vundef⌝ ∗
      is_alive m Local 1 (Vptr b Ptrofs.zero) ∗
      points_to (Vptr b Ptrofs.zero) m (encode_val Mint32 (Vint (Int.add n Int.one))) 1 ∗
      ProgramTemplate.Ist STATE))
    isplitl [LIVE POINTS IST]
    -- Entry keeps the actual cleanup continuation; the body has no local allocations.
    · rw [VariadicExampleSupport.enter_no_locals (f := f_bump)
          (args := [Vptr b Ptrofs.zero])
          (le := alist_add _p (Vptr b Ptrofs.zero) (create_undef_temps f_bump.fn_temps))
          (mode := FailureMode.t.N) (FIXED := by rfl) (IDS := by rfl) (ARGS := by rfl) (LOCALS := by rfl),
        VariadicExampleSupport.enter_no_locals (f := f_bump)
          (args := [Vptr b Ptrofs.zero])
          (le := alist_add _p (Vptr b Ptrofs.zero) (create_undef_temps f_bump.fn_temps))
          (mode := FailureMode.t.U) (FIXED := by rfl) (IDS := by rfl) (ARGS := by rfl) (LOCALS := by rfl)]
      simp only [SRed.bind, SBRed.bind]
      clFoldExec
      simp only [f_bump]
      iapply VariadicStmtSim.wsim_seq
      let cell : ClightMemAccess.layout := ⟨m, Local, 1, Ptrofs.zero⟩
      have READ : ClightMemAccess.readable cell Mint32 (encode_val Mint32 (Vint n)) (Vint n) := by
        apply ClightMemAccess.readable_encoded (l := cell)
        · decide
        · simp [cell, Ptrofs.unsigned_zero]
        · simpa only [decode_encode_val] using decode_encode_val_general (Vint n) Mint32 Mint32
      iapply VariadicPointerSupport.wsim_set_load_allowed (l := cell) (q := 1) (READ := READ) (SPEC := LOAD)
        (IMG := by clScoped) (CALL_S := by clScoped) (CALL_T := by clScoped)
        (TEMP_S := by rfl) (TEMP_T := by rfl) (ACCESS := by rfl)
      isplitl [LIVE POINTS]
      · iapply (ClightMemAccess.owns_zero m Local 1 _ 1 _).mpr
        iframe
      · isplitl [IST]
        · iexact IST
        · iintro ⟨CELL, IST⟩
          iapply VariadicStmtSim.wsim_skip_seq
          iapply VariadicPointerSupport.store_temp (l := cell) (SPEC := STORE)
            (bytes := encode_val Mint32 (Vint n)) (v := Vint (Int.add n Int.one))
            (stored := Vint (Int.add n Int.one))
            (IMG := by clScoped) (CALL_S := by clScoped) (CALL_T := by clScoped)
            (LEN := encode_val_length _ _) (ALIGN := by simp [cell, Ptrofs.unsigned_zero])
            (TEMP_S := by rfl) (TEMP_T := by rfl) (ACCESS := by rfl)
            (EVAL_S := by apply ClightPure.expr_sound; rfl)
            (EVAL_T := by apply ClightPure.expr_sound; rfl)
            (CAST_S := ClightPure.cast_int _ _) (CAST_T := ClightPure.cast_int _ _)
          isplitl [CELL]
          · iexact CELL
          · isplitl [IST]
            · iexact IST
            · iintro ⟨CELL, IST⟩
              ihave ⟨LIVE, POINTS⟩ := (ClightMemAccess.owns_zero m Local 1 _ 1 _).mp $$ CELL
              simp only [VariadicStmt.run_skip_stop, ClightStmtSim.exec_ret, bind_ret_l,
                ClightFunction.finish_return_no_locals]
              clRet
              isplitl []
              · ipure_intro; exact ⟨rfl, rfl⟩
              · iframe
    · iintro %vs %vt ⟨%EQ, LIVE, POINTS, IST⟩
      rcases EQ with ⟨rfl, rfl⟩
      cNormS; cNormT
      cForceS (Vundef↑ : Any.t.{0})
      cNormS
      iapply wsim_guarantee_src
      isplitl [LIVE POINTS]
      · iunfold ProgramTemplate.contract, fspec_simple, fspec_mk
        isplitl []
        · ipure_intro; rfl
        · iunfold post
          simp only [↓reduceIte]
          iexists m, b, n
          isplitl []
          · ipure_intro; exact ⟨rfl, True.intro⟩
          · iframe
      · cNormS; cNormT
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro; rfl
        · iexact IST

end
end ClightPlus.Pointer
