/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.ProgramProof.ClightPlusModulegen
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! Independent module proofs interpret every body in a supplied environment.
Contracts may refer to symbols through that environment; assembly chooses their addresses. -/
namespace ClightPlus.ModuleTemplate
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
noncomputable section
variable {«Σ» : GRA.{1}}
/-- Environments are supplied by assembly and remain abstract in module proofs. -/
structure Environment where
  genv : GEnv.t.{0}
  ce : cp_cenv
  publics : List String

def Environment.ofProgram (p : Clight.program) : Environment :=
  ⟨get_genv p, get_ce p, get_public p⟩

variable (prog : Clight.program) (env : Environment)

def raw (mode : FailureMode.t) : SMod.t.{0} «Σ» :=
  compile_mode mode prog env.genv env.ce env.publics

def Function := {fn : fname // fn ∈ FinMapDom.dom (raw («Σ» := «Σ») prog env .N).fnsems}
def Conditions := Function («Σ» := «Σ») prog env → Any.t.{0} → Any.t.{0} → iProp «Σ»
variable (pre post : Conditions («Σ» := «Σ») prog env)

def contract (fn : Function («Σ» := «Σ») prog env) : fspec.{0} «Σ» :=
  fspec_simple (fun x : Any.t.{0} => (pre fn x, post fn x))

abbrev contract_mask := ProgramTemplate.contract_mask («Σ» := «Σ»)
abbrev contract_mask_img := ProgramTemplate.contract_mask_img («Σ» := «Σ»)
abbrev contract_mask_call := ProgramTemplate.contract_mask_call («Σ» := «Σ»)

def attach (fn : fname) (body : Option (fnsem_type.{0} «Σ»)) : Option (fnsem_type.{0} «Σ») := by
  classical
  exact if h : fn ∈ FinMapDom.dom (raw («Σ» := «Σ») prog env .N).fnsems then
    body.map fun x => (contract_mask, (fsp_some (contract prog env pre post ⟨fn, h⟩), x.2.2))
  else body

theorem raw_lookup (mode : FailureMode.t) (fn : fname) (entry)
    (H : PartialMap.get? (raw («Σ» := «Σ») prog env mode).fnsems fn = some entry) :
    ∃ body, entry = some (msk_real (msk_scp [] msk_true), (none, body)) := by
  change PartialMap.get? (get_fnsems_mode mode _ _ _ prog.prog_defs) fn = some entry at H
  generalize prog.prog_defs = defs at H
  induction defs with
  | nil => simpa [get_fnsems_mode, Iris.Std.lookup_empty] using H
  | cons hd defs ih =>
    rcases hd with ⟨id, gd⟩
    cases gd with
    | Gvar v => exact ih H
    | Gfun fd =>
      cases fd with
      | External ef args res cc => exact ih H
      | Internal f =>
        simp only [get_fnsems_mode, Iris.Std.lookup_insert_Some] at H
        rcases H with ⟨_, H⟩ | ⟨_, H⟩
        · exact ⟨_, H.symm⟩
        · exact ih H

def N : SMod.t.{0} «Σ» :=
  { scopes := []
    fnsems := (raw prog env .N).fnsems.map (attach prog env pre post)
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fn x H
      rw [lookup_omap_id] at H
      simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at H
      cases E : (raw («Σ» := «Σ») prog env .N).fnsems[fn]? with
      | none => simp [E] at H
      | some entry =>
        obtain ⟨body, rfl⟩ := raw_lookup prog env .N fn entry E
        have Hin : fn ∈ FinMapDom.dom (raw («Σ» := «Σ») prog env .N).fnsems :=
          Iris.Std.elem_of_dom_2 E
        simp only [E, Option.map, attach, dif_pos Hin] at H
        simp only [Option.bind_some, id_eq, Option.some.injEq] at H
        subst x
        constructor
        · intro k v H
          simpa [contract_mask, ProgramTemplate.contract_mask, msk_scp, subevent_pg_cris_eq, bool_decide_eq_true] using H
        · intro k H
          simpa [contract_mask, ProgramTemplate.contract_mask, msk_scp, subevent_pg_cris_eq, bool_decide_eq_true] using H
    well_scoped_init := by
      intro k H
      change (PartialMap.get? (∅ : initMap.{0}) k).isSome = true at H
      simp [Iris.Std.lookup_empty] at H
    nodup_init := fun _ => Iris.Std.map_Forall_empty _ }

theorem N_lookup (fn : Function («Σ» := «Σ») prog env) :
    ∃ body,
      PartialMap.get? (raw («Σ» := «Σ») prog env .N).fnsems fn.val =
        some (some (msk_real (msk_scp [] msk_true), (none, body))) ∧
      PartialMap.get? (N prog env pre post).fnsems fn.val =
        some (some (contract_mask, (fsp_some (contract prog env pre post fn), body))) := by
  obtain ⟨entry, E⟩ : ∃ entry, PartialMap.get? (raw («Σ» := «Σ») prog env .N).fnsems fn.val = some entry := by
    have H := fn.property
    change (PartialMap.get? (raw («Σ» := «Σ») prog env .N).fnsems fn.val).isSome = true at H
    exact Option.isSome_iff_exists.mp H
  obtain ⟨body, rfl⟩ := raw_lookup prog env .N fn.val entry E
  refine ⟨body, E, ?_⟩
  simp only [N, PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  change (PartialMap.get? (raw («Σ» := «Σ») prog env .N).fnsems fn.val).map _ = _
  simp [E, attach, fn.property] <;> rfl

theorem N_cancellable : SMod.cancellable (N prog env pre post) := by
  intro fn entry H
  unfold SMod.fnsems N at H
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at H
  cases E : (raw («Σ» := «Σ») prog env .N).fnsems[fn]? with
  | none => simp [E] at H
  | some rawentry =>
    obtain ⟨body, rfl⟩ := raw_lookup prog env .N fn rawentry E
    have Hin : fn ∈ FinMapDom.dom (raw («Σ» := «Σ») prog env .N).fnsems :=
      Iris.Std.elem_of_dom_2 E
    simp only [E, Option.map, attach, dif_pos Hin, Option.some.injEq] at H
    subst entry
    exact ⟨contract_mask_img, contract_mask_call⟩


theorem raw_dom (m1 m2 : FailureMode.t) (fn : fname) :
    fn ∈ FinMapDom.dom (raw («Σ» := «Σ») prog env m1).fnsems ↔
      fn ∈ FinMapDom.dom (raw («Σ» := «Σ») prog env m2).fnsems := by
  change (PartialMap.get? (get_fnsems_mode m1 _ _ _ prog.prog_defs) fn).isSome = true ↔
    (PartialMap.get? (get_fnsems_mode m2 _ _ _ prog.prog_defs) fn).isSome = true
  generalize prog.prog_defs = defs
  induction defs with
  | nil => rfl
  | cons hd defs ih =>
    rcases hd with ⟨id, gd⟩
    cases gd with
    | Gvar v => exact ih
    | Gfun fd =>
      cases fd with
      | External ef args res cc => exact ih
      | Internal f =>
        classical
        by_cases H : fname.funid (Clightdefs.string_of_ident id) = fn
        · subst fn
          simp only [get_fnsems_mode, Iris.Std.lookup_insert, Option.isSome_some]
        · simpa only [get_fnsems_mode, Iris.Std.lookup_insert_ne H] using ih

variable {Γ : HRA.{1}} {α : GAT.t.{1}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]

def U := raw («Σ» := «Σ») prog env .U
def source (sp : specmap.{0} «Σ») : Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (β := β) sp (N prog env pre post)
def target : Mod.t.{0} «Σ» := SMod.to_mod (Γ := Γ) (β := β) ∅ (U prog env)
def Ist (_ : stateGS «Σ») : iProp «Σ» := emp

theorem source_lookup (sp : specmap.{0} «Σ») (fn : fname) :
    PartialMap.get? (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp).fnsems fn =
      (PartialMap.get? (raw («Σ» := «Σ») prog env .N).fnsems fn).map
        (fun entry => (attach prog env pre post fn entry).map
          (SMod.fnsem_to_mod (Γ := Γ) (β := β) sp)) := by
  simp only [source, SMod.to_mod, SMod.fnsems, N, PartialMap.get?,
    Std.ExtTreeMap.getElem?_map, Option.map_map]
  rfl

theorem source_dom (sp : specmap.{0} «Σ») (fn : fname) :
    fn ∈ FinMapDom.dom (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp).fnsems ↔
      fn ∈ FinMapDom.dom (raw («Σ» := «Σ») prog env .N).fnsems := by
  change (PartialMap.get? _ fn).isSome = true ↔ (PartialMap.get? _ fn).isSome = true
  rw [source_lookup]
  simp

def FunctionProofs (sp : specmap.{0} «Σ») : Prop :=
  ∀ fn : Function («Σ» := «Σ») prog env,
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β) contextuality.open
      (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp) (target (Γ := Γ) (β := β) (τ := τ) prog env)
      Ist fn.val

theorem simulation (sp : specmap.{0} «Σ»)
    (proofs : FunctionProofs (Γ := Γ) (β := β) (τ := τ) prog env pre post sp) :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (β := β) contextuality.open
      (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp) (target (Γ := Γ) (β := β) (τ := τ) prog env) Ist := by
  iunfold ISim.t
  isplitl []
  · iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      exact List.Subperm.refl []
    · iintro %STATE _ _
      iemp_intro
  · iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · intro fn entry H
        change PartialMap.get? (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp).fnsems fn = _ at H
        rw [source_lookup] at H
        cases E : PartialMap.get? (raw («Σ» := «Σ») prog env .N).fnsems fn with
        | none => simp [E] at H
        | some rawentry =>
          obtain ⟨body, rfl⟩ := raw_lookup prog env .N fn rawentry E
          have Hin := Iris.Std.elem_of_dom_2 E
          simp only [E, Option.map, attach, dif_pos Hin, Option.some.injEq] at H
          subst entry
          rfl
      · intro fn H
        have HR := (raw_dom prog env .N .U fn).mp
          ((source_dom (Γ := Γ) (β := β) (τ := τ) prog env pre post sp fn).mp H)
        change (PartialMap.get? (raw («Σ» := «Σ») prog env .U).fnsems fn).isSome = true at HR
        change (PartialMap.get? _ fn).isSome = true
        simpa [target, U, SMod.to_mod, SMod.fnsems, Mod.fnsems, PartialMap.get?,
          Std.ExtTreeMap.getElem?_map] using HR
    · iintro %fn %Hin
      exact proofs ⟨fn, (source_dom (Γ := Γ) (β := β) (τ := τ) prog env pre post sp fn).mp Hin⟩

include τ crisG0 in
theorem refinement (sp : specmap.{0} «Σ»)
    (proofs : FunctionProofs (Γ := Γ) (β := β) (τ := τ) prog env pre post sp) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β)
      (target (Γ := Γ) (β := β) (τ := τ) prog env) (source (Γ := Γ) (β := β) (τ := τ) prog env pre post sp) := by
  iapply main_adequacy (Γ := Γ) (β := β) (τ := τ) _ _ Ist
  exact simulation prog env pre post sp proofs

end
end ClightPlus.ModuleTemplate
