/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Map.MapM
public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.Functions
public import Iris.BI.BigOp.BigSepList
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract Map module

Lean port of `sequential/map/MapA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

/-! ## Resource algebra for `MapM ⊆ MapA` -/

abbrev MapPendingRA.{g} : Type g := ULift.{g,0} (Option (Excl Unit))

abbrev MapAuthFun.{g} : Type g := Z.{g} -d> Option (Excl Z.{g})

abbrev MapAuthRA.{g} : Type g := Discrete.Auth Iris.Discrete.PNat MapAuthFun.{g}

abbrev MapInnerRA.{g} : Type g := MapPendingRA.{g} × MapAuthRA.{g}

namespace MapA

abbrev RA.{g} : Type (g+1) := ULift.{g+1,g} MapInnerRA.{g}

end MapA

/- `RA` is file-local in Rocq.  This descriptive Lean-only alias lets the
exported declarations refer to the same camera without leaking the mangled
private name into their source-level presentation. -/
abbrev MapRA.{g} := MapA.RA.{g}

noncomputable instance instUCMRAMapRA : UCMRA MapRA.{g} := inferInstance

@[rocq_alias mapGpreS]
class mapGpreS.{g} («Σ» : GRA.{g+1}) where
  map_inG : inG MapRA.{g} «Σ»

attribute [reducible, instance] mapGpreS.map_inG

@[rocq_alias mapGS]
class mapGS.{g} («Σ» : GRA.{g+1}) extends mapGpreS «Σ» where
  map_name : GName

@[reducible, rocq_alias mapΓ]
noncomputable def mapΓ.{g} : HRA.{g+1} where
  len := 1
  lookup _ := ⟨MapRA.{g}, inferInstance⟩

@[reducible]
noncomputable def «mapΣ».{g} : GRA.{g+1} where
  len := 1
  lookup _ := ⟨MapRA.{g}, inferInstance⟩

@[rocq_alias subG_mapGpreS]
instance subG_mapGpreS.{g} («Σ» : GRA.{g+1}) [subG «mapΣ».{g} «Σ»] :
    mapGpreS «Σ» where
  map_inG := inG_ofSubGIndex («Σ₁» := «mapΣ».{g}) («Σ₂» := «Σ») 0

@[reducible]
noncomputable def subG_mapGpreSH (Γ : HRA.{g+1}) («Σ» : GRA.{g+1}) [subHG Γ «Σ»]
    [subG (mapΓ.{g}).toGRA Γ.toGRA] : mapGpreS «Σ» where
  map_inG :=
    let _ : inG MapRA.{g} Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := (mapΓ.{g}).toGRA) («Σ₂» := Γ.toGRA) 0
    in_subG_general Γ «Σ»

namespace MapA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [mapGS «Σ»] [mapMGS «Σ»]

@[rocq_alias MapA.pending]
def pending : iProp «Σ» :=
  let _ : inG MapRA.{g+1} «Σ» := mapGS.tomapGpreS.map_inG
  own (mapGS.map_name «Σ»)
    (ULift.up ((⟨some (Excl.excl ())⟩, Discrete.CMRA.unit) : MapInnerRA.{g+1}))

@[rocq_alias MapA.initial_fun]
def initial_fun : MapAuthFun.{g+1} :=
  fun _ => some (Excl.excl (zOfInt 0 : Z.{g+1}))

@[rocq_alias MapA.initial_map]
def initial_map : iProp «Σ» :=
  let _ : inG MapRA.{g+1} «Σ» := mapGS.tomapGpreS.map_inG
  own (mapGS.map_name «Σ»)
    (ULift.up ((Discrete.CMRA.unit,
      Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) initial_fun •
        Discrete.Auth.frag (F := Iris.Discrete.PNat) initial_fun) : MapInnerRA.{g+1}))

@[rocq_alias MapA.auth_allocated]
def auth_allocated (f : Z.{g+1} → Z.{g+1}) : iProp «Σ» :=
  let _ : inG MapRA.{g+1} «Σ» := mapGS.tomapGpreS.map_inG
  own (mapGS.map_name «Σ»)
    (ULift.up ((Discrete.CMRA.unit,
      Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
        (fun k => some (Excl.excl (f k)))) : MapInnerRA.{g+1}))

@[rocq_alias MapA.auth_unallocated]
def auth_unallocated (sz : Z.{g+1}) : iProp «Σ» :=
  let _ : inG MapRA.{g+1} «Σ» := mapGS.tomapGpreS.map_inG
  own (mapGS.map_name «Σ»)
    (ULift.up ((Discrete.CMRA.unit,
      Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (fun k =>
          if (0 : Int) > k.down then
            some (Excl.excl (zOfInt 0 : Z.{g+1}))
          else if sz.down > k.down then
            none
          else
            some (Excl.excl (zOfInt 0 : Z.{g+1})))) : MapInnerRA.{g+1}))

@[rocq_alias MapA.points_to]
def points_to (k v : Z.{g+1}) : iProp «Σ» :=
  let _ : inG MapRA.{g+1} «Σ» := mapGS.tomapGpreS.map_inG
  own (mapGS.map_name «Σ»)
    (ULift.up ((Discrete.CMRA.unit,
      Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (discreteFunSingleton k (some (Excl.excl v)))) : MapInnerRA.{g+1}))

@[rocq_alias MapA.initial_points_tos]
def initial_points_tos (sz : Nat) : iProp «Σ» :=
  iprop([∗list] i ↦ v ∈ List.replicate sz (zOfInt 0 : Z.{g+1}),
    points_to («Σ» := «Σ») (zOfInt (Int.ofNat i) : Z.{g+1}) v)

private def unallocated_fun (sz : Z.{g+1}) : MapAuthFun.{g+1} :=
  fun k =>
    if (0 : Int) > k.down then
      some (Excl.excl (zOfInt 0 : Z.{g+1}))
    else if sz.down > k.down then
      none
    else
      some (Excl.excl (zOfInt 0 : Z.{g+1}))

private theorem initial_fun_eq_unallocated_zero :
    (initial_fun : MapAuthFun.{g+1}) = unallocated_fun (zOfInt 0 : Z.{g+1}) := by
  funext k
  unfold initial_fun unallocated_fun
  by_cases hneg : (0 : Int) > k.down
  · simp [hneg]
  · have hnonneg : (zOfInt 0 : Z.{g+1}) ≤ k := by
      change (0 : Int) <= k.down
      omega
    simp [hneg, hnonneg]

private theorem unallocated_fun_succ_eq (n : Nat) :
    unallocated_fun (zOfInt (Int.ofNat n) : Z.{g+1}) =
      unallocated_fun (zOfInt (Int.ofNat (n + 1)) : Z.{g+1}) •
        discreteFunSingleton (zOfInt (Int.ofNat n) : Z.{g+1})
          (some (Excl.excl (zOfInt 0 : Z.{g+1}))) := by
  funext k
  unfold unallocated_fun
  rw [discreteFunLookupOp]
  by_cases hk : (zOfInt (Int.ofNat n) : Z.{g+1}) = k
  · subst k
    simp [zOfInt, show ¬ (n : Int) < 0 by omega]
    exact Discrete.CMRA.unit_left_id.symm
  · have hkdown : k.down ≠ Int.ofNat n := by
      intro h
      apply hk
      cases k
      simp [zOfInt] at h ⊢
      exact h.symm
    have hkdownNat : k.down ≠ (n : Int) := by
      simpa [Int.ofNat_eq_natCast] using hkdown
    rw [discreteFunLookupSingleton_ne _ hk, Discrete.CMRA.unit_right_id]
    by_cases hneg : (0 : Int) > k.down
    · simp [hneg]
    · by_cases hlt : (Int.ofNat n) > k.down
      · have hltNat : k.down < (n : Int) := by
          simpa [Int.ofNat_eq_natCast] using hlt
        have hltSucc : k.down < Int.ofNat (n + 1) := by
          simp [Int.ofNat_eq_natCast]
          omega
        simp [hneg]
        change (if k.down < Int.ofNat n then none
            else some (Excl.excl (zOfInt 0 : Z.{g+1}))) =
          if k.down < Int.ofNat (n + 1) then none
          else some (Excl.excl (zOfInt 0 : Z.{g+1}))
        rw [ite_eq_left hlt, ite_eq_left hltSucc]
      · have hnltNat : ¬ (n : Int) > k.down := by
          simpa [Int.ofNat_eq_natCast] using hlt
        have hgtNat : (n : Int) < k.down := by omega
        have hnltSucc : ¬ k.down < Int.ofNat (n + 1) := by
          simp [Int.ofNat_eq_natCast]
          omega
        simp [hneg]
        change (if k.down < Int.ofNat n then none
            else some (Excl.excl (zOfInt 0 : Z.{g+1}))) =
          if k.down < Int.ofNat (n + 1) then none
          else some (Excl.excl (zOfInt 0 : Z.{g+1}))
        rw [ite_eq_right hlt, ite_eq_right hnltSucc]

omit [mapMGS «Σ»] in
private theorem initialize_zero_entails :
    initial_map («Σ» := «Σ») ⊢
      iprop(auth_allocated («Σ» := «Σ») (fun _ : Z.{g+1} => zOfInt 0) ∗
      auth_unallocated («Σ» := «Σ») (zOfInt 0) ∗
      initial_points_tos («Σ» := «Σ») 0) := by
  unfold initial_map auth_allocated auth_unallocated initial_points_tos
  let γ := mapGS.map_name «Σ»
  change (own γ ((ULift.up ((Discrete.CMRA.unit, Discrete.Auth.auth (F := Iris.Discrete.PNat)
        (DFrac.own (1 : Iris.Discrete.PNat)) initial_fun) : MapInnerRA.{g+1})) •
      ULift.up ((Discrete.CMRA.unit, Discrete.Auth.frag (F := Iris.Discrete.PNat) initial_fun) :
        MapInnerRA.{g+1})) :
      iProp «Σ») ⊢
    iprop(own γ (ULift.up ((Discrete.CMRA.unit, Discrete.Auth.auth (F := Iris.Discrete.PNat)
        (DFrac.own (1 : Iris.Discrete.PNat)) initial_fun) : MapInnerRA.{g+1})) ∗
      own γ (ULift.up ((Discrete.CMRA.unit, Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (unallocated_fun (zOfInt 0 : Z.{g+1}))) : MapInnerRA.{g+1})) ∗ emp)
  rw [show (Discrete.Auth.frag (F := Iris.Discrete.PNat) initial_fun : MapAuthRA.{g+1}) =
      Discrete.Auth.frag (F := Iris.Discrete.PNat) (unallocated_fun (zOfInt 0 : Z.{g+1})) by
    rw [initial_fun_eq_unallocated_zero]]
  rw [own_op]
  exact BI.sep_mono_right BI.sep_emp.2

omit [mapMGS «Σ»] in
private theorem auth_unallocated_succ_entails (n : Nat) :
    auth_unallocated («Σ» := «Σ») (zOfInt (Int.ofNat n)) ⊢
      iprop(auth_unallocated («Σ» := «Σ») (zOfInt (Int.ofNat (n + 1))) ∗
        points_to («Σ» := «Σ») (zOfInt (Int.ofNat n)) (zOfInt 0)) := by
  unfold auth_unallocated points_to
  let γ := mapGS.map_name «Σ»
  change (own γ (ULift.up ((Discrete.CMRA.unit, Discrete.Auth.frag (F := Iris.Discrete.PNat)
    (unallocated_fun (zOfInt (Int.ofNat n) : Z.{g+1}))) : MapInnerRA.{g+1})) :
    iProp «Σ») ⊢ _
  rw [unallocated_fun_succ_eq n]
  rw [Discrete.Auth.frag_op]
  change (own γ ((ULift.up ((Discrete.CMRA.unit, Discrete.Auth.frag (F := Iris.Discrete.PNat)
      (unallocated_fun (zOfInt (Int.ofNat (n + 1)) : Z.{g+1}))) :
        MapInnerRA.{g+1})) •
    ULift.up ((Discrete.CMRA.unit, Discrete.Auth.frag (F := Iris.Discrete.PNat)
      (discreteFunSingleton (zOfInt (Int.ofNat n) : Z.{g+1})
        (some (Excl.excl (zOfInt 0 : Z.{g+1}))))) : MapInnerRA.{g+1})) :
    iProp «Σ») ⊢
    iprop(own γ (ULift.up ((Discrete.CMRA.unit, Discrete.Auth.frag (F := Iris.Discrete.PNat)
      (unallocated_fun (zOfInt (Int.ofNat (n + 1)) : Z.{g+1}))) :
        MapInnerRA.{g+1})) ∗
    own γ (ULift.up ((Discrete.CMRA.unit, Discrete.Auth.frag (F := Iris.Discrete.PNat)
      (discreteFunSingleton (zOfInt (Int.ofNat n) : Z.{g+1})
        (some (Excl.excl (zOfInt 0 : Z.{g+1}))))) : MapInnerRA.{g+1})))
  rw [own_op]

omit [mapMGS «Σ»] in
@[rocq_alias MapA.pending_unique]
theorem pending_unique :
    ⊢@{iProp «Σ»} iprop(pending («Σ» := «Σ») -∗ pending («Σ» := «Σ») -∗ False) := by
  unfold pending
  iintro P1 P2
  icombine P1 P2 gives %CONT
  have hbad : False := by
    have hbad' : ✓ ((⟨some (Excl.excl ())⟩ : MapPendingRA.{g+1}) •
        (⟨some (Excl.excl ())⟩ : MapPendingRA.{g+1})) := CONT.1
    change False at hbad'
    exact hbad'
  contradiction

omit [mapMGS «Σ»] in
@[rocq_alias MapA.initialize]
theorem «initialize» (sz : Nat) :
    ⊢@{iProp «Σ»} iprop(initial_map («Σ» := «Σ») ==∗
      auth_allocated («Σ» := «Σ») (fun _ : Z.{g+1} => zOfInt 0) ∗
      auth_unallocated («Σ» := «Σ») (zOfInt (Int.ofNat sz)) ∗
      initial_points_tos («Σ» := «Σ») sz) := by
  induction sz with
  | zero =>
      iintro H
      imodintro
      iapply initialize_zero_entails
      iexact H
  | succ n ih =>
      iintro H
      ihave Hinit := ih $$ H
      imod Hinit with Hinit
      icases Hinit with ⟨Hauth, Hrest⟩
      icases Hrest with ⟨Hunalloc, Hpts⟩
      ihave Hstep := auth_unallocated_succ_entails n $$ Hunalloc
      icases Hstep with ⟨Hunalloc, Hpt⟩
      imodintro
      isplitl [Hauth]
      · iexact Hauth
      · isplitl [Hunalloc]
        · iexact Hunalloc
        · unfold initial_points_tos
          rw [List.replicate_succ']
          rw [Iris.BI.equiv_iff.mpr (Iris.BI.BigSepL.bigSepL_snoc
            (Φ := fun i v => points_to («Σ» := «Σ»)
              (zOfInt (Int.ofNat i) : Z.{g+1}) v))]
          isplitl [Hpts]
          · iexact Hpts
          · rw [List.length_replicate]
            iexact Hpt

omit [mapMGS «Σ»] in
@[rocq_alias MapA.initial_map_points_to]
theorem initial_map_points_to (k v : Z.{g+1}) :
    ⊢@{iProp «Σ»} iprop(initial_map («Σ» := «Σ») -∗
      points_to («Σ» := «Σ») k v -∗ False) := by
  unfold initial_map points_to
  iintro I PT
  icombine I PT gives %wf
  have hwf : ✓ ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) initial_fun •
      Discrete.Auth.frag (F := Iris.Discrete.PNat) initial_fun) •
      Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (discreteFunSingleton k (some (Excl.excl v))) : MapAuthRA.{g+1}) := wf.2
  rw [← Discrete.CMRA.assoc] at hwf
  have hwf' := Discrete.CMRA.valid_op_right hwf
  rw [← Discrete.Auth.frag_op, Discrete.Auth.frag_valid] at hwf'
  have hwfk := hwf' k
  simp [initial_fun] at hwfk
  have hbad : False := by
    change False at hwfk
    exact hwfk
  contradiction

omit [mapMGS «Σ»] in
@[rocq_alias MapA.auth_unallocated_points_to]
theorem auth_unallocated_points_to (sz k v : Z.{g+1}) :
    ⊢@{iProp «Σ»} iprop(auth_unallocated («Σ» := «Σ») sz -∗
      points_to («Σ» := «Σ») k v -∗ ⌜0 <= k.down ∧ k.down < sz.down⌝) := by
  unfold auth_unallocated points_to
  iintro I PT
  icombine I PT gives %wf
  have hwf : ✓ ((Discrete.Auth.frag (F := Iris.Discrete.PNat)
      (fun k =>
        if (0 : Int) > k.down then
          some (Excl.excl (zOfInt 0 : Z.{g+1}))
        else if sz.down > k.down then
          none
        else
          some (Excl.excl (zOfInt 0 : Z.{g+1})))) •
      Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (discreteFunSingleton k (some (Excl.excl v))) : MapAuthRA.{g+1}) := wf.2
  rw [← Discrete.Auth.frag_op, Discrete.Auth.frag_valid] at hwf
  have hwfk := hwf k
  by_cases hneg : (0 : Int) > k.down
  · simp [hneg] at hwfk
    have hbad : False := by
      change False at hwfk
      exact hwfk
    contradiction
  · by_cases hlt : sz.down > k.down
    · ipure_intro
      exact And.intro (by omega) (by omega)
    · have hnotlt : ¬ k < sz := by
        intro hk
        exact hlt hk
      simp [hneg, hnotlt] at hwfk
      have hbad : False := by
        change False at hwfk
        exact hwfk
      contradiction

omit [mapMGS «Σ»] in
@[rocq_alias MapA.auth_allocated_get]
theorem auth_allocated_get (f : Z.{g+1} → Z.{g+1}) (k v : Z.{g+1}) :
    ⊢@{iProp «Σ»} iprop(auth_allocated («Σ» := «Σ») f -∗
      points_to («Σ» := «Σ») k v -∗ ⌜f k = v⌝) := by
  unfold auth_allocated points_to
  iintro A P
  icombine A P gives %wf
  have hwf : ✓ ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
        (fun k => some (Excl.excl (f k)))) •
      Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (discreteFunSingleton k (some (Excl.excl v))) : MapAuthRA.{g+1}) := wf.2
  rw [Discrete.Auth.both_valid] at hwf
  rcases hwf with ⟨⟨frame, hframe⟩, _hvalid⟩
  have hkv : (some (Excl.excl v) : Option (Excl Z.{g+1})) ≼
      some (Excl.excl (f k)) := by
    refine ⟨frame k, ?_⟩
    simpa using congrFun hframe k
  have heq := Excl.excl_inc_iff.mp hkv
  ipure_intro
  exact heq.symm

omit [mapMGS «Σ»] in
private theorem auth_allocated_set_update (f : Z.{g+1} → Z.{g+1})
    (k v w : Z.{g+1}) :
    ((ULift.up ((Discrete.CMRA.unit,
        Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
          (fun x => some (Excl.excl (f x)))) : MapInnerRA.{g+1})) •
      ULift.up ((Discrete.CMRA.unit,
        Discrete.Auth.frag (F := Iris.Discrete.PNat)
          (discreteFunSingleton k (some (Excl.excl w)))) : MapInnerRA.{g+1})) ~~>₀
    ((ULift.up ((Discrete.CMRA.unit,
        Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
          (fun x => some (Excl.excl ((Iris.Std.fn_insert k v f) x)))) :
            MapInnerRA.{g+1})) •
      ULift.up ((Discrete.CMRA.unit,
        Discrete.Auth.frag (F := Iris.Discrete.PNat)
          (discreteFunSingleton k (some (Excl.excl v)))) : MapInnerRA.{g+1})) := by
  apply ulift_update
  apply Discrete.Update.prod
  · exact Discrete.Update.id
  · apply Discrete.Auth.auth_update
    apply discreteFunLocalUpdate
    intro x
    by_cases hx : k = x
    · subst x
      simp [Iris.Std.fn_insert]
      apply Discrete.LocalUpdate.option
      exact Discrete.LocalUpdate.exclusive (x' := Excl.excl v) trivial
    · simp [Iris.Std.fn_insert, hx]
      exact Discrete.LocalUpdate.id _

omit [mapMGS «Σ»] in
private theorem auth_allocated_set_sep (f : Z.{g+1} → Z.{g+1}) (k v w : Z.{g+1}) :
    (iprop(auth_allocated («Σ» := «Σ») f ∗
      points_to («Σ» := «Σ») k w : iProp «Σ»)) ⊢
    iprop(|==> (auth_allocated («Σ» := «Σ») (Iris.Std.fn_insert k v f) ∗
      points_to («Σ» := «Σ») k v)) := by
  let γ := mapGS.map_name «Σ»
  let a : MapRA.{g+1} :=
    ULift.up (Discrete.CMRA.unit,
      Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
        (fun x => some (Excl.excl (f x))))
  let b : MapRA.{g+1} :=
    ULift.up (Discrete.CMRA.unit,
      Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (discreteFunSingleton k (some (Excl.excl w))))
  let a' : MapRA.{g+1} :=
    ULift.up (Discrete.CMRA.unit,
      Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
        (fun x => some (Excl.excl ((Iris.Std.fn_insert k v f) x))))
  let b' : MapRA.{g+1} :=
    ULift.up (Discrete.CMRA.unit,
      Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (discreteFunSingleton k (some (Excl.excl v))))
  unfold auth_allocated points_to
  change (iprop(own γ a ∗ own γ b : iProp «Σ»)) ⊢
    iprop(|==> (own γ a' ∗ own γ b'))
  rw [show (iprop(own γ a ∗ own γ b : iProp «Σ»)) = own γ (a • b) from
    (own_op γ a b).symm]
  rw [show (iprop(own γ a' ∗ own γ b' : iProp «Σ»)) = own γ (a' • b') from
    (own_op γ a' b').symm]
  exact own_update γ (auth_allocated_set_update f k v w)

omit [mapMGS «Σ»] in
@[rocq_alias MapA.auth_allocated_set]
theorem auth_allocated_set (f : Z.{g+1} → Z.{g+1}) (k v w : Z.{g+1}) :
    ⊢@{iProp «Σ»} iprop(auth_allocated («Σ» := «Σ») f -∗
      points_to («Σ» := «Σ») k w ==∗
      auth_allocated («Σ» := «Σ») (Iris.Std.fn_insert k v f) ∗
      points_to («Σ» := «Σ») k v) := by
  iintro AU PT
  iapply (auth_allocated_set_sep f k v w)
  isplitl [AU]
  · iexact AU
  · iexact PT

@[rocq_alias MapA.init_spec]
def init_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := ULift.{g+1,0} Nat) (fun sz =>
    let n := sz.down
    ((fun varg => iprop(⌜varg = (([Vint (Int.ofNat n)] : List val.{g+1})↑) ∧
        8 * Int.ofNat n < modulus_64⌝ ∗ pending)),
     (fun vret => iprop(⌜vret = (((Vundef : val.{g+1})↑) : Any.t.{g+1})⌝ ∗
        initial_points_tos («Σ» := «Σ») n))))

@[rocq_alias MapA.get_spec]
def get_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := Z.{g+1} × Z.{g+1}) (fun kv =>
    let k := kv.1
    let v := kv.2
    ((fun varg => iprop(⌜varg = (([Vint k.down] : List val.{g+1})↑)⌝ ∗
        points_to («Σ» := «Σ») k v)),
     (fun vret => iprop(⌜vret = (((Vint v.down : val.{g+1})↑) : Any.t.{g+1})⌝ ∗
        points_to («Σ» := «Σ») k v))))

@[rocq_alias MapA.set_spec]
def set_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := Z.{g+1} × Z.{g+1} × Z.{g+1}) (fun x =>
    let k := x.1
    let w := x.2.1
    let v := x.2.2
    ((fun varg => iprop(⌜varg = (([Vint k.down, Vint v.down] : List val.{g+1})↑)⌝ ∗
        points_to («Σ» := «Σ») k w)),
     (fun vret => iprop(⌜vret = (((Vundef : val.{g+1})↑) : Any.t.{g+1})⌝ ∗
        points_to («Σ» := «Σ») k v))))

@[rocq_alias MapA.set_by_user_spec]
def set_by_user_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := Z.{g+1} × Z.{g+1}) (fun x =>
    let k := x.1
    let w := x.2
    ((fun varg => iprop(⌜varg = (([Vint k.down] : List val.{g+1})↑)⌝ ∗
        points_to («Σ» := «Σ») k w)),
     (fun vret => iprop(⌜vret = (((Vundef : val.{g+1})↑) : Any.t.{g+1})⌝ ∗
        ∃ v : Z.{g+1}, points_to («Σ» := «Σ») k v))))

@[rocq_alias MapA.sp]
def sp : specmap.{g+1} «Σ» :=
  (PartialMap.ofList
    [(fname.funid (fn_name MapHdr.init.{g+1}),
        (init_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»)),
     (fname.funid (fn_name MapHdr.get.{g+1}),
        (get_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»)),
     (fname.funid (fn_name MapHdr.set.{g+1}),
        (set_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»)),
     (fname.funid (fn_name MapHdr.set_by_user.{g+1}),
        (set_by_user_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»))],
   false)

@[rocq_alias MapA.scopes]
def scopes : List String := ["Map"]

@[rocq_alias MapA.v_map]
def v_map : key := "Map" ↯ "map"

@[rocq_alias MapA.set]
def set (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} := do
  let kv ← (pargs [Tint, Tint] varg)?
  let k := kv.1
  let v := kv.2
  let f ← cgetN (E := crisE.{g+1} «Σ») (T := Z.{g+1} → Z.{g+1}) v_map
  cput (E := crisE.{g+1} «Σ») (T := Z.{g+1} → Z.{g+1}) v_map
    (Iris.Std.fn_insert k v f) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias MapA.get]
def get (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} := do
  let k ← (pargs [Tint] varg)?
  let f ← cgetN (E := crisE.{g+1} «Σ») (T := Z.{g+1} → Z.{g+1}) v_map
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) (Vint ((f k).down))

@[rocq_alias MapA.set_by_user]
def set_by_user (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} :=
  k <- ((pargs [Tint] varg)?) ;;
  v <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    Z.{g+2}
    (coreE.IO (O := ImpUnit.{g+2}) (I := Z.{g+2}) "input" (ULift.up ())) ;;
  ccallN (E := crisE.{g+1} «Σ») MapHdr.set.{g+1}
    [Vint k.down, Vint v.down]

@[rocq_alias MapA.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name MapHdr.init.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (init_spec («Σ» := «Σ»)),
            fbody_trivial))),
     (fname.funid (fn_name MapHdr.get.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (get_spec («Σ» := «Σ»)),
            cfunN (E := crisE.{g+1} «Σ») MapHdr.get.{g+1} get))),
     (fname.funid (fn_name MapHdr.set.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (set_spec («Σ» := «Σ»)),
            cfunN (E := crisE.{g+1} «Σ») MapHdr.set.{g+1} set))),
     (fname.funid (fn_name MapHdr.set_by_user.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (set_by_user_spec («Σ» := «Σ»)),
            cfunN (E := crisE.{g+1} «Σ») MapHdr.set_by_user.{g+1} set_by_user)))]

omit [mapMGS «Σ»] in
private theorem fnsems_lookup_mask {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems («Σ» := «Σ»)) fno = some (some x) →
      x.1 = msk_scp scopes msk_true := by
  intro hx
  unfold fnsems at hx
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

@[rocq_alias MapA.initial_st]
def initial_st : initMap.{g+1} :=
  PartialMap.ofList
    [(v_map, some (((fun _ : Z.{g+1} => zOfInt 0) : Z.{g+1} → Z.{g+1})↑))]

@[rocq_alias MapA.smod]
def smod : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ»)
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems («Σ» := «Σ»)) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (fno := fno) (x := y) hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [msk_scp, subevent_pg_cris_eq] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_scp, subevent_pg_cris_eq] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? initial_st k).isSome = true at hk
      unfold initial_st at hk
      rw [Iris.Std.LawfulPartialMap.ofList_cons] at hk
      by_cases hmap : v_map = k
      · subst k
        simp [scopes, v_map, sf]
      · rw [Iris.Std.lookup_insert_ne hmap] at hk
        change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
        rw [Iris.Std.lookup_empty] at hk
        cases hk
    nodup_init := by
      intro _ k v hv
      unfold initial_st at hv
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hv
      rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩
      · rw [← hv]
        rfl
      change PartialMap.get? (∅ : initMap.{g+1}) k = some v at hv
      rw [Iris.Std.lookup_empty] at hv
      cases hv }

@[rocq_alias MapA.init_cond]
def init_cond : iProp «Σ» :=
  iprop(initial_map («Σ» := «Σ») ∗ MapM.pending («Σ» := «Σ»))

@[rocq_alias MapA.t]
def t (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (smod («Σ» := «Σ»))

end MapA

end

end CRIS
