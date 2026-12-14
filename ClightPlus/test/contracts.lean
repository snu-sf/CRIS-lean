module

public import ClightPlus.ProgramProof.ClightPlusModulegenProof
public import ClightPlus.ProofMode.ClightPlusMemTactics
public import ClightPlus.ProofMode.ClightPlusGlobalTactics
public meta import Lean

@[expose] public section
namespace ClightPlus.ContractTests
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [STATE : stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable {R_s R_t : Type} (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
variable (RR : retr_type.{0,0,0} «Σ» R_s R_t) (ps pt : Bool)

theorem wsim_hoare_call_simple_src
    (k_src : Any.t.{0} → itree (crisE.{0} «Σ») R_s)
    (k_tgt : Any.t.{0} → itree (crisE.{0} «Σ») R_t)
    (fn : String) (arg : Any.t.{0}) (fspo : Option (fspec_rel «Σ»))
    {X : Type} (PQ : X → (Any.t.{0} → iProp «Σ») × (Any.t.{0} → iProp «Σ»))
    (meta_arg : X) (SPEC : fspo = fsp_some (fspec_simple PQ)) :
    iprop((PQ meta_arg).1 arg ∗ Ist ∗
      (∀ ret, (PQ meta_arg).2 ret ∗ Ist -∗
        wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
          (k_src ret) (k_tgt ret))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (ITree.bind (SModTr.HoareCall fspo none fn arg) k_src)
      (ITree.bind (SModTr.triggerCall fn arg) k_tgt) := by
  subst fspo
  iintro ⟨PRE, IST, CONT⟩
  cHoareCallS meta_arg with [PRE] as (ret) POST IST
  · iexact PRE
  · iapply CONT $$ %ret
    iframe


variable [clightmemGS «Σ»]

theorem salloc_wrapper
    (k_src : Any.t.{0} → itree (crisE.{0} «Σ») R_s)
    (k_tgt : Any.t.{0} → itree (crisE.{0} «Σ») R_t) (arg : Any.t.{0}) (m : (MemA.salloc_spec («Σ» := «Σ»)).«meta») :
    iprop((MemA.salloc_spec («Σ» := «Σ»)).precond m arg arg ∗ Ist ∗
      (∀ ret, (MemA.salloc_spec («Σ» := «Σ»)).postcond m ret ret ∗ Ist -∗
        wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
          (k_src ret) (k_tgt ret))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (ITree.bind (SModTr.HoareCall (fsp_some (MemA.salloc_spec («Σ» := «Σ»)))
        none (fn_name MemName.salloc) arg) k_src)
      (ITree.bind (SModTr.triggerCall (fn_name MemName.salloc) arg) k_tgt) := by
  iintro ⟨PRE, IST, CONT⟩
  iunfold MemA.salloc_spec, fspec_simple, fspec_mk in PRE
  icases PRE with ⟨_, PRE⟩
  cMemSalloc m with [PRE] as (ret) POST IST
  · iexact PRE
  · iapply CONT $$ %ret
    isplitl [POST]
    · isplitl []
      · ipure_intro; trivial
      · iexact POST
    · iexact IST

theorem load_wrapper
    (k_src : Any.t.{0} → itree (crisE.{0} «Σ») R_s)
    (k_tgt : Any.t.{0} → itree (crisE.{0} «Σ») R_t) (arg : Any.t.{0}) (m : (MemA.load_spec («Σ» := «Σ»)).«meta») :
    iprop((MemA.load_spec («Σ» := «Σ»)).precond m arg arg ∗ Ist ∗
      (∀ ret, (MemA.load_spec («Σ» := «Σ»)).postcond m ret ret ∗ Ist -∗
        wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
          (k_src ret) (k_tgt ret))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (ITree.bind (SModTr.HoareCall (fsp_some (MemA.load_spec («Σ» := «Σ»)))
        none (fn_name MemName.load) arg) k_src)
      (ITree.bind (SModTr.triggerCall (fn_name MemName.load) arg) k_tgt) := by
  rcases m with ⟨chunk, vaddr, md, tg, q0, ofs, q1, mvs⟩
  iintro ⟨PRE, IST, CONT⟩
  iunfold MemA.load_spec, fspec_simple, fspec_mk in PRE
  icases PRE with ⟨_, PRE⟩
  cMemLoad (chunk, vaddr, md, tg, q0, ofs, q1, mvs) with [PRE] as (ret) POST IST
  · iexact PRE
  · iapply CONT $$ %ret
    isplitl [POST]
    · isplitl []
      · ipure_intro; trivial
      · iexact POST
    · iexact IST

theorem store_wrapper
    (k_src : Any.t.{0} → itree (crisE.{0} «Σ») R_s)
    (k_tgt : Any.t.{0} → itree (crisE.{0} «Σ») R_t) (arg : Any.t.{0}) (m : (MemA.store_spec («Σ» := «Σ»)).«meta») :
    iprop((MemA.store_spec («Σ» := «Σ»)).precond m arg arg ∗ Ist ∗
      (∀ ret, (MemA.store_spec («Σ» := «Σ»)).postcond m ret ret ∗ Ist -∗
        wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
          (k_src ret) (k_tgt ret))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (ITree.bind (SModTr.HoareCall (fsp_some (MemA.store_spec («Σ» := «Σ»)))
        none (fn_name MemName.store) arg) k_src)
      (ITree.bind (SModTr.triggerCall (fn_name MemName.store) arg) k_tgt) := by
  rcases m with ⟨chunk, vaddr, md, ofs, tg, q, v_new⟩
  iintro ⟨PRE, IST, CONT⟩
  iunfold MemA.store_spec, fspec_simple, fspec_mk in PRE
  icases PRE with ⟨_, PRE⟩
  cMemStore (chunk, vaddr, md, ofs, tg, q, v_new) with [PRE] as (ret) POST IST
  · iexact PRE
  · iapply CONT $$ %ret
    isplitl [POST]
    · isplitl []
      · ipure_intro; trivial
      · iexact POST
    · iexact IST

theorem sfree_wrapper
    (k_src : Any.t.{0} → itree (crisE.{0} «Σ») R_s)
    (k_tgt : Any.t.{0} → itree (crisE.{0} «Σ») R_t) (arg : Any.t.{0}) :
    iprop((MemA.sfree_spec («Σ» := «Σ»)).precond () arg arg ∗ Ist ∗
      (∀ ret, (MemA.sfree_spec («Σ» := «Σ»)).postcond () ret ret ∗ Ist -∗
        wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
          (k_src ret) (k_tgt ret))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (ITree.bind (SModTr.HoareCall (fsp_some (MemA.sfree_spec («Σ» := «Σ»)))
        none (fn_name MemName.sfree) arg) k_src)
      (ITree.bind (SModTr.triggerCall (fn_name MemName.sfree) arg) k_tgt) := by
  iintro ⟨PRE, IST, CONT⟩
  iunfold MemA.sfree_spec, fspec_simple, fspec_mk in PRE
  icases PRE with ⟨_, PRE⟩
  cMemSfree with [PRE] as (ret) POST IST
  · iexact PRE
  · iapply CONT $$ %ret
    isplitl [POST]
    · isplitl []
      · ipure_intro; trivial
      · iexact POST
    · iexact IST

-- Every compiled internal function retains the same N body and its own contract.
example (prog : Clight.program) (pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog)
    (fn : ProgramTemplate.Function («Σ» := «Σ») prog) :
    ∃ body,
      PartialMap.get? (ProgramTemplate.raw («Σ» := «Σ») prog .N).fnsems fn.val =
        some (some (msk_real (msk_scp [] msk_true), (none, body))) ∧
      PartialMap.get? (ProgramTemplate.N prog pre post).fnsems fn.val =
        some (some (ProgramTemplate.contract_mask,
          (fsp_some (ProgramTemplate.contract prog pre post fn), body))) :=
  ProgramTemplate.N_lookup prog pre post fn

#print axioms ClightPlus.cancelled_program_refinement
#print axioms ClightPlus.ProgramTemplate.refinement

open Lean in
run_meta do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let helpers := #[``ClightPlus.isim_mask_weaken, ``ClightPlus.mask_refinement,
    ``ClightPlus.real_scope_sub, ``ClightPlus.cancelled_program_refinement,
    ``ClightPlus.wsim_hoare_call_src, ``ClightPlus.wsim_hoare_call_simple_src,
    ``ClightPlus.permissions_skip]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "ClightPlus.ProgramTemplate." ||
        name.toString.startsWith "ClightPlus.ContractTests." || helpers.contains name then
      let axioms ← collectAxioms name
      unless axioms.all (allowed.contains ·) do
        throwError "unexpected assumptions in {name}: {axioms}"
      checked := checked + 1
  unless checked > 20 do
    throwError "contract audit selected too few declarations: {checked}"
  logInfo m!"Checked assumptions of {checked} contract declarations and regressions."
end
end ClightPlus.ContractTests
