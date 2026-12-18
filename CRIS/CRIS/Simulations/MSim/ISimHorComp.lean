/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA
public import CRIS.Common.StatePredicate
public import CRIS.Modules.Mod
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.ISim
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Horizontal composition for Iris simulation

Lean port of `theories/simulations/msim/ISimHorComp.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Std

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe g

@[rocq_alias mod_add_scope_set]
private theorem mod_add_scope_set {«Σ» : GRA.{g+1}}
    (m1 m2 : Mod.t.{g} «Σ») :
    (LawfulSet.ofList (Mod.scopes (m1 ★ m2)) : GSet String) =
      LawfulSet.ofList (Mod.scopes m1) ∪ LawfulSet.ofList (Mod.scopes m2) := by
  apply LawfulSet.ext
  intro scope
  rw [LawfulSet.mem_union, ← LawfulSet.mem_ofList,
    ← LawfulSet.mem_ofList, ← LawfulSet.mem_ofList]
  change scope ∈ merge_sort Iris.Std.String.le
      (Mod.scopes m1 ++ Mod.scopes m2) ↔ _
  rw [(merge_sort_Permutation Iris.Std.String.le _).mem_iff,
    List.mem_append]

@[rocq_alias mod_add_scope_disjoint]
private theorem mod_add_scope_disjoint {«Σ» : GRA.{g+1}}
    (m1 m2 : Mod.t.{g} «Σ») (WF : Mod.wf (m1 ★ m2)) :
    (LawfulSet.ofList (Mod.scopes m1) : GSet String) ##
      (LawfulSet.ofList (Mod.scopes m2) : GSet String) := by
  intro scope IN
  have IN1 : scope ∈ Mod.scopes m1 := LawfulSet.mem_ofList.mpr IN.1
  have IN2 : scope ∈ Mod.scopes m2 := LawfulSet.mem_ofList.mpr IN.2
  exact NoDup_app_disjoint (Mod.scopes m1) (Mod.scopes m2)
    (Mod.add_wf_inv m1 m2 WF).2.2.2 scope IN1 IN2

@[rocq_alias state_slice_union_with_l]
private theorem state_slice_union_with_l
    (S1 S2 : GSet String)
    (m1 m2 : GMap key (Option (Any.t.{g})))
    (SCOPED2 : ∀ k, k ∈ FinMapDom.dom m2 → k.scope ∈ S2)
    (DISJ : S1 ## S2) :
    state_slice S1 (union_with_uwnd m1 m2) = state_slice S1 m1 := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k
  rw [state_slice_lookup, state_slice_lookup]
  by_cases IN : k.scope ∈ S1
  · simp only [IN, ite_true]
    rw [lookup_union_with_uwnd]
    cases LOOK2 : PartialMap.get? m2 k with
    | none => cases PartialMap.get? m1 k <;> rfl
    | some v =>
        exfalso
        exact DISJ k.scope ⟨IN, SCOPED2 k (Iris.Std.elem_of_dom_2 LOOK2)⟩
  · simp [IN]

@[rocq_alias state_slice_union_with_r]
private theorem state_slice_union_with_r
    (S1 S2 : GSet String)
    (m1 m2 : GMap key (Option (Any.t.{g})))
    (SCOPED1 : ∀ k, k ∈ FinMapDom.dom m1 → k.scope ∈ S1)
    (DISJ : S1 ## S2) :
    state_slice S2 (union_with_uwnd m1 m2) = state_slice S2 m2 := by
  apply ExtensionalPartialMap.equiv_iff_eq.mp
  intro k
  rw [state_slice_lookup, state_slice_lookup]
  by_cases IN : k.scope ∈ S2
  · simp only [IN, ite_true]
    rw [lookup_union_with_uwnd]
    cases LOOK1 : PartialMap.get? m1 k with
    | none => cases PartialMap.get? m2 k <;> rfl
    | some v =>
        exfalso
        exact DISJ k.scope ⟨SCOPED1 k (Iris.Std.elem_of_dom_2 LOOK1), IN⟩
  · simp [IN]

section HORIZONTAL_COMPOSITION

variable {Γ : HRA.{g+1}}
variable {«Σ» : GRA.{g+1}}
variable [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]

@[rocq_alias add_init_ist]
theorem add_init_ist
    (Ms Mt Ns Nt : Mod.t.{g} «Σ»)
    (IstM IstN : stateGS «Σ» → iProp «Σ») :
    iprop(ISim.init_ist Ms Mt IstM ∗ ISim.init_ist Ns Nt IstN) ⊢
      ISim.init_ist (Ms ★ Ns) (Mt ★ Nt)
        (fun STATE => iprop(IstM STATE ∗ IstN STATE)) := by
  iintro H
  icases H with ⟨HM, HN⟩
  iunfold ISim.init_ist
  iintro %WF
  rcases Mod.add_wf_inv Mt Nt WF with
    ⟨WFMT, WFNT, FNSDISJ, SCOPEND⟩
  iunfold ISim.init_ist in HM
  ispecialize HM $$ [#]
  · ipure_intro
    exact WFMT
  icases HM with ⟨%SCPM, HM⟩
  iunfold ISim.init_ist in HN
  ispecialize HN $$ [#]
  · ipure_intro
    exact WFNT
  icases HN with ⟨%SCPN, HN⟩
  let SMs : GSet String := LawfulSet.ofList (Mod.scopes Ms)
  let SMt : GSet String := LawfulSet.ofList (Mod.scopes Mt)
  let SNs : GSet String := LawfulSet.ofList (Mod.scopes Ns)
  let SNt : GSet String := LawfulSet.ofList (Mod.scopes Nt)
  have TGT_DISJ : SMt ## SNt := by
    exact mod_add_scope_disjoint Mt Nt WF
  have MS_SUB : SMs ⊆ SMt := by
    intro scope IN
    change scope ∈ (LawfulSet.ofList (Mod.scopes Ms) : GSet String) at IN
    rw [← LawfulSet.mem_ofList] at IN
    change scope ∈ (LawfulSet.ofList (Mod.scopes Mt) : GSet String)
    rw [← LawfulSet.mem_ofList]
    exact SCPM.subset IN
  have NS_SUB : SNs ⊆ SNt := by
    intro scope IN
    change scope ∈ (LawfulSet.ofList (Mod.scopes Ns) : GSet String) at IN
    rw [← LawfulSet.mem_ofList] at IN
    change scope ∈ (LawfulSet.ofList (Mod.scopes Nt) : GSet String)
    rw [← LawfulSet.mem_ofList]
    exact SCPN.subset IN
  have SRC_DISJ : SMs ## SNs := by
    intro scope IN
    exact TGT_DISJ scope ⟨MS_SUB scope IN.1, NS_SUB scope IN.2⟩
  have SLICE_SRC_M :
      state_slice SMs (Mod.initial_st (Ms ★ Ns)) =
        state_slice SMs (Mod.initial_st Ms) := by
    exact state_slice_union_with_l SMs SNs
      (Mod.initial_st Ms) (Mod.initial_st Ns)
      (by
        intro k IN
        rw [← LawfulSet.mem_ofList]
        exact Mod.well_scoped_init Ns k IN) SRC_DISJ
  have SLICE_SRC_N :
      state_slice SNs (Mod.initial_st (Ms ★ Ns)) =
        state_slice SNs (Mod.initial_st Ns) := by
    exact state_slice_union_with_r SMs SNs
      (Mod.initial_st Ms) (Mod.initial_st Ns)
      (by
        intro k IN
        rw [← LawfulSet.mem_ofList]
        exact Mod.well_scoped_init Ms k IN) SRC_DISJ
  have SLICE_TGT_M :
      state_slice SMt (Mod.initial_st (Mt ★ Nt)) =
        state_slice SMt (Mod.initial_st Mt) := by
    exact state_slice_union_with_l SMt SNt
      (Mod.initial_st Mt) (Mod.initial_st Nt)
      (by
        intro k IN
        rw [← LawfulSet.mem_ofList]
        exact Mod.well_scoped_init Nt k IN) TGT_DISJ
  have SLICE_TGT_N :
      state_slice SNt (Mod.initial_st (Mt ★ Nt)) =
        state_slice SNt (Mod.initial_st Nt) := by
    exact state_slice_union_with_r SMt SNt
      (Mod.initial_st Mt) (Mod.initial_st Nt)
      (by
        intro k IN
        rw [← LawfulSet.mem_ofList]
        exact Mod.well_scoped_init Mt k IN) TGT_DISJ
  isplitl []
  · ipure_intro
    have SRCPERM := merge_sort_Permutation Iris.Std.String.le
      (Mod.scopes Ms ++ Mod.scopes Ns)
    have TGTPERM := merge_sort_Permutation Iris.Std.String.le
      (Mod.scopes Mt ++ Mod.scopes Nt)
    have APP : List.Subperm
        (Mod.scopes Ms ++ Mod.scopes Ns)
        (Mod.scopes Mt ++ Mod.scopes Nt) := by
      rcases SCPM with ⟨lsM, PERMM, SUBM⟩
      rcases SCPN with ⟨lsN, PERMN, SUBN⟩
      exact ⟨lsM ++ lsN, PERMM.append PERMN, SUBM.append SUBN⟩
    exact SRCPERM.subperm_right.mpr (TGTPERM.subperm_left.mpr APP)
  · iintro %STATE SRC TGT
    ieval (rewrite [mod_add_scope_set Ms Ns]) in SRC
    ieval (rewrite [mod_add_scope_set Mt Nt]) in TGT
    ihave SRC' := (state_init_src_union SMs SNs
      (Mod.initial_st (Ms ★ Ns)) SRC_DISJ).mp $$ SRC
    icases SRC' with ⟨SRCM, SRCN⟩
    ihave TGT' := (state_init_tgt_union SMt SNt
      (Mod.initial_st (Mt ★ Nt)) TGT_DISJ).mp $$ TGT
    icases TGT' with ⟨TGTM, TGTN⟩
    ihave SRCM := (state_init_src_ext SMs (Mod.initial_st (Ms ★ Ns))
      (Mod.initial_st Ms) SLICE_SRC_M).mp $$ SRCM
    ihave SRCN := (state_init_src_ext SNs (Mod.initial_st (Ms ★ Ns))
      (Mod.initial_st Ns) SLICE_SRC_N).mp $$ SRCN
    ihave TGTM := (state_init_tgt_ext SMt (Mod.initial_st (Mt ★ Nt))
      (Mod.initial_st Mt) SLICE_TGT_M).mp $$ TGTM
    ihave TGTN := (state_init_tgt_ext SNt (Mod.initial_st (Mt ★ Nt))
      (Mod.initial_st Nt) SLICE_TGT_N).mp $$ TGTN
    isplitl [HM SRCM TGTM]
    · iapply HM $$ %STATE SRCM TGTM
    · iapply HN $$ %STATE SRCN TGTN

@[rocq_alias add_sim_funs]
theorem add_sim_funs
    (ctx : contextuality)
    (Ks Kt : Mod.t.{g} «Σ»)
    (Ist : stateGS «Σ» → iProp «Σ»)
    (Ms Mt Ns Nt : Mod.t.{g} «Σ») :
    iprop(ISim.sim_funs (Γ := Γ) (α := α) (β := β) ctx Ks Kt Ist Ms Mt ∗
      ISim.sim_funs (Γ := Γ) (α := α) (β := β) ctx Ks Kt Ist Ns Nt) ⊢
      ISim.sim_funs (Γ := Γ) (α := α) (β := β) ctx Ks Kt Ist
        (Ms ★ Ns) (Mt ★ Nt) := by
  iintro H
  icases H with ⟨HM, HN⟩
  iunfold ISim.sim_funs
  iintro %WF
  rcases Mod.add_wf_inv Mt Nt WF with
    ⟨WFMT, WFNT, TGT_DISJ, SCOPEND⟩
  iunfold ISim.sim_funs in HM
  ispecialize HM $$ [#]
  · ipure_intro
    exact WFMT
  icases HM with ⟨%PUREM, SIMM⟩
  iunfold ISim.sim_funs in HN
  ispecialize HN $$ [#]
  · ipure_intro
    exact WFNT
  icases HN with ⟨%PUREN, SIMN⟩
  rcases PUREM with ⟨SOMEM, SUBM⟩
  rcases PUREN with ⟨SOMEN, SUBN⟩
  have SRC_DISJ :
      PartialMap.disjoint (Mod.fnsems Ms) (Mod.fnsems Ns) := by
    intro fn IN
    exact TGT_DISJ fn ⟨SUBM fn IN.1, SUBN fn IN.2⟩
  isplitl []
  · ipure_intro
    constructor
    · exact map_Forall_union_with (Mod.fnsems Ms) (Mod.fnsems Ns)
        SRC_DISJ ⟨SOMEM, SOMEN⟩
    · intro fn IN
      rw [Mod.dom_fnsems_add] at IN ⊢
      rcases IN with IN | IN
      · exact Or.inl (SUBM fn IN)
      · exact Or.inr (SUBN fn IN)
  · iintro %fn %IN
    rw [Mod.dom_fnsems_add] at IN
    rcases IN with IN | IN
    · iapply SIMM $$ %fn [#]
      ipure_intro
      exact IN
    · iapply SIMN $$ %fn [#]
      ipure_intro
      exact IN

end HORIZONTAL_COMPOSITION

end CRIS
