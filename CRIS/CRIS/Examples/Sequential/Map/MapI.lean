/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Map.MapHeader
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemHeader
public import CRIS.Lib.ITreelib
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete Map module

Lean port of `sequential/map/MapI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace MapI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias MapI.scopes]
def scopes : List String := ["Map"]

@[rocq_alias MapI.v_hptr]
def v_hptr : key := "Map" ↯ "hptr"

@[rocq_alias MapI.init]
def init (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} := do
  let sz ← (pargs [Tint] varg)?
  let hptr ← ccallU (E := crisE.{g+1} «Σ») MemHdr.alloc.{g+1}
    [Vint sz.down]
  cput (E := crisE.{g+1} «Σ») (T := val.{g+1}) v_hptr hptr ;;;
  iterC (E := crisE.{g+1} «Σ»)
    (R := Unit) (I := Z.{g+1})
    (fun i =>
      if i.down < sz.down then
        do
          let vptr ← (vadd hptr (Vint (i.down * 8)))?
          ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
            [vptr, Vint 0] ;;;
          Ret (E := crisE.{g+1} «Σ»)
            (R := Z.{g+1} ⊕ Unit)
            (Sum.inl (zOfInt (i.down + 1)))
      else
        Ret (E := crisE.{g+1} «Σ»)
          (R := Z.{g+1} ⊕ Unit)
          (Sum.inr ()))
    (zOfInt 0 : Z.{g+1}) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias MapI.get]
def get (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} := do
  let k ← (pargs [Tint] varg)?
  let hptr ← cgetU (E := crisE.{g+1} «Σ») (T := val.{g+1}) v_hptr
  let vptr ← (vadd hptr (Vint (k.down * 8)))?
  let rRaw ← ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1} [vptr]
  let r ← (unint rRaw)?
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) (Vint r.down)

@[rocq_alias MapI.set]
def set (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} := do
  let kv ← (pargs [Tint, Tint] varg)?
  let k := kv.1
  let v := kv.2
  let hptr ← cgetU (E := crisE.{g+1} «Σ») (T := val.{g+1}) v_hptr
  let vptr ← (vadd hptr (Vint (k.down * 8)))?
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
    [vptr, Vint v.down] ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias MapI.set_by_user]
def set_by_user (varg : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») val.{g+1} :=
  k <- ((pargs [Tint] varg)?) ;;
  v <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    Z.{g+2}
    (coreE.IO (O := ImpUnit.{g+2}) (I := Z.{g+2}) "input" (ULift.up ())) ;;
  ccallU (E := crisE.{g+1} «Σ») MapHdr.set.{g+1}
    [Vint k.down, Vint v.down]

@[rocq_alias MapI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name MapHdr.init.{g+1}),
        some (msk_scp scopes msk_true,
          (none,
            cfunU (E := crisE.{g+1} «Σ») MapHdr.init.{g+1} init))),
     (fname.funid (fn_name MapHdr.get.{g+1}),
        some (msk_scp scopes msk_true,
          (none,
            cfunU (E := crisE.{g+1} «Σ») MapHdr.get.{g+1} get))),
     (fname.funid (fn_name MapHdr.set.{g+1}),
        some (msk_scp scopes msk_true,
          (none,
            cfunU (E := crisE.{g+1} «Σ») MapHdr.set.{g+1} set))),
     (fname.funid (fn_name MapHdr.set_by_user.{g+1}),
        some (msk_scp scopes msk_true,
          (none,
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

@[rocq_alias MapI.initial_st]
def initial_st : initMap.{g+1} :=
  PartialMap.ofList
    [(v_hptr, some ((Vnullptr : val.{g+1})↑))]

@[rocq_alias MapI.smod]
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
      by_cases hptr : v_hptr = k
      · subst k
        simp [scopes, v_hptr, sf]
      · rw [Iris.Std.lookup_insert_ne hptr] at hk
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

@[rocq_alias MapI.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (smod («Σ» := «Σ»))

end MapI

end

end CRIS
