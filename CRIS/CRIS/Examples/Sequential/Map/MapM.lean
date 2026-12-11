/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Map.MapHeader
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public import CRIS.IrisCompat.Algebra.Excl
public import CRIS.IrisCompat.Std.Functions
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Intermediate Map module

Lean port of `sequential/map/MapM.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

/-! ## Resource algebra for `MapI ⊆ MapM` -/

abbrev MapMRA.{g} : Type g := ULift.{g,0} (Option (Excl Unit))

noncomputable instance instUCMRAMapMRA : UCMRA MapMRA.{g} := inferInstance

@[rocq_alias mapMGpreS]
class mapMGpreS.{g} («Σ» : GRA.{g}) where
  mapM_inG : inG MapMRA.{g} «Σ»

attribute [reducible, instance] mapMGpreS.mapM_inG

@[rocq_alias mapMGS]
class mapMGS.{g} («Σ» : GRA.{g}) extends mapMGpreS «Σ» where
  mapM_name : GName

@[reducible, rocq_alias mapMΓ]
noncomputable def mapMΓ.{g} : HRA.{g} where
  len := 1
  lookup _ := ⟨MapMRA.{g}, inferInstance⟩

@[reducible]
noncomputable def «mapMΣ».{g} : GRA.{g} where
  len := 1
  lookup _ := ⟨MapMRA.{g}, inferInstance⟩

@[rocq_alias subG_mapMG]
instance subG_mapMG.{g} («Σ» : GRA.{g}) [subG «mapMΣ».{g} «Σ»] :
    mapMGpreS «Σ» where
  mapM_inG := inG_ofSubGIndex («Σ₁» := «mapMΣ».{g}) («Σ₂» := «Σ») 0

@[reducible]
noncomputable def subG_mapMGH (Γ : HRA.{g}) («Σ» : GRA.{g}) [subHG Γ «Σ»]
    [subG (mapMΓ.{g}).toGRA Γ.toGRA] : mapMGpreS «Σ» where
  mapM_inG :=
    let _ : inG MapMRA.{g} Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := (mapMΓ.{g}).toGRA) («Σ₂» := Γ.toGRA) 0
    in_subG_general Γ «Σ»

namespace MapM

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [mapMGS «Σ»]

@[rocq_alias MapM.pending]
def pending : iProp «Σ» :=
  let _ : inG MapMRA.{g+2} «Σ» := mapMGS.tomapMGpreS.mapM_inG
  own (mapMGS.mapM_name «Σ») (⟨some (Excl.excl ())⟩ : MapMRA.{g+2})

@[rocq_alias MapM.pending_unique]
theorem pending_unique :
    ⊢@{iProp «Σ»} iprop(pending («Σ» := «Σ») -∗ pending («Σ» := «Σ») -∗ False) := by
  unfold pending
  iintro P1 P2
  icombine P1 P2 gives %CONT
  cases CONT

@[rocq_alias MapM.init_spec]
def init_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := ULift.{g+1,0} Nat) (fun sz =>
    let n := sz.down
    ((fun varg => iprop(⌜varg = (([Vint (Int.ofNat n)] : List val.{g+1})↑) ∧
        8 * Int.ofNat n < modulus_64⌝ ∗ pending)),
     (fun _ => iprop(emp))))

@[rocq_alias MapM.get_spec]
def get_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := Z.{g+1}) (fun k =>
    ((fun varg => iprop(⌜varg = (([Vint k.down] : List val.{g+1})↑)⌝)),
     (fun _ => iprop(emp))))

@[rocq_alias MapM.set_spec]
def set_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := Z.{g+1} × Z.{g+1}) (fun kv =>
    let k := kv.1
    let v := kv.2
    ((fun varg => iprop(⌜varg = (([Vint k.down, Vint v.down] : List val.{g+1})↑)⌝)),
     (fun _ => iprop(emp))))

@[rocq_alias MapM.set_by_user_spec]
def set_by_user_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := Z.{g+1}) (fun k =>
    ((fun varg => iprop(⌜varg = (([Vint k.down] : List val.{g+1})↑)⌝)),
     (fun _ => iprop(emp))))

@[rocq_alias MapM.sp]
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

@[rocq_alias MapM.scopes]
def scopes : List String := ["Map"]

@[rocq_alias MapM.v_size]
def v_size : key := "Map" ↯ "size"

@[rocq_alias MapM.v_map]
def v_map : key := "Map" ↯ "map"

@[rocq_alias MapM.init]
def init (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} := do
  let size ← (pargs [Tint] varg)?
  cput (E := crisE.{g+1} «Σ») (T := Z.{g+1}) v_size size ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias MapM.get]
def get (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} :=
  k <- ((pargs [Tint] varg)?) ;;
  size <- cgetU (E := crisE.{g+1} «Σ») (T := Z.{g+1}) v_size ;;
  assume (E := crisE.{g+1} «Σ») (0 <= k.down ∧ k.down < size.down) ;;;
  f <- cgetU (E := crisE.{g+1} «Σ») (T := Z.{g+1} → Z.{g+1}) v_map ;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) (Vint ((f k).down))

@[rocq_alias MapM.set]
def set (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} :=
  kv <- ((pargs [Tint, Tint] varg)?) ;;
  let k := kv.1
  let v := kv.2
  size <- cgetU (E := crisE.{g+1} «Σ») (T := Z.{g+1}) v_size ;;
  assume (E := crisE.{g+1} «Σ») (0 <= k.down ∧ k.down < size.down) ;;;
  f <- cgetU (E := crisE.{g+1} «Σ») (T := Z.{g+1} → Z.{g+1}) v_map ;;
  cput (E := crisE.{g+1} «Σ») (T := Z.{g+1} → Z.{g+1}) v_map
    (Iris.Std.fn_insert k v f) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias MapM.set_by_user]
def set_by_user (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} :=
  k <- ((pargs [Tint] varg)?) ;;
  v <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    Z.{g+2}
    (coreE.IO (O := ImpUnit.{g+2}) (I := Z.{g+2}) "input" (ULift.up ())) ;;
  ccallU (E := crisE.{g+1} «Σ») MapHdr.set.{g+1} [Vint k.down, Vint v.down]

@[rocq_alias MapM.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name MapHdr.init.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (init_spec («Σ» := «Σ»)),
            cfunU (E := crisE.{g+1} «Σ») MapHdr.init.{g+1} init))),
     (fname.funid (fn_name MapHdr.get.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (get_spec («Σ» := «Σ»)),
            cfunU (E := crisE.{g+1} «Σ») MapHdr.get.{g+1} get))),
     (fname.funid (fn_name MapHdr.set.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (set_spec («Σ» := «Σ»)),
            cfunU (E := crisE.{g+1} «Σ») MapHdr.set.{g+1} set))),
     (fname.funid (fn_name MapHdr.set_by_user.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (set_by_user_spec («Σ» := «Σ»)),
            cfunU (E := crisE.{g+1} «Σ») MapHdr.set_by_user.{g+1} set_by_user)))]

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

@[rocq_alias MapM.initial_st]
def initial_st : initMap.{g+1} :=
  PartialMap.ofList
    [(v_size, some ((zOfInt 0 : Z.{g+1})↑)),
     (v_map, some (((fun _ : Z.{g+1} => zOfInt 0) : Z.{g+1} → Z.{g+1})↑))]

@[rocq_alias MapM.smod]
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
      by_cases hsize : v_size = k
      · subst k
        simp [scopes, v_size, sf]
      · rw [Iris.Std.lookup_insert_ne hsize] at hk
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
      rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hv
      rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩
      · rw [← hv]
        rfl
      change PartialMap.get? (∅ : initMap.{g+1}) k = some v at hv
      rw [Iris.Std.lookup_empty] at hv
      cases hv }

@[rocq_alias MapM.t]
def t (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (smod («Σ» := «Σ»))

end MapM

end

end CRIS
