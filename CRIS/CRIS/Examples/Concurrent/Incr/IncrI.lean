/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Incr.IncrHeader
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemHeader
public import CRIS.Library.Scheduler.SchHeader
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete increment module

Lean port of `concurrent/incr/IncrI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace IncrI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias IncrI.scopes]
def scopes : List String := []

@[rocq_alias IncrI.incr]
def incr (arg : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  bofsRaw <- ((pargs [Tptr] arg)?) ;;
  let bofs := bofsRaw.down
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  iterC (E := crisE.{g+1} «Σ») (R := val.{g+1}) (I := Unit)
    (fun _ =>
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      vRaw <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1} [Vptr bofs] ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      v <- ((pargs [Tint] [vRaw])?) ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      sRaw <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cas.{g+1}
        [Vptr bofs, Vint v.down, Vint (v.down + 1)] ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      s <- ((pargs [Tint] [sRaw])?) ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      if s.down = v.down then
        Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1}) (Sum.inr (Vint v.down))
      else
        Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1}) (Sum.inl ()))
    ()

@[rocq_alias IncrI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name IncrHdr.incr.{g+1}),
        some (msk_scp scopes msk_true,
          (none, cfunU (E := crisE.{g+1} «Σ») IncrHdr.incr.{g+1} incr)))]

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
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

@[rocq_alias IncrI.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias IncrI.smod]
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
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _ k v hv
      unfold initial_st at hv
      rw [Iris.Std.lookup_empty] at hv
      cases hv }

@[rocq_alias IncrI.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (smod («Σ» := «Σ»))

end IncrI

end

end CRIS
