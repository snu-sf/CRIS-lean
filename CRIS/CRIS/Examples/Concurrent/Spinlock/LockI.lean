/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Spinlock.LockHeader
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemHeader
public import CRIS.Library.Scheduler.SchHeader
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete spinlock module

Lean port of `concurrent/spinlock/LockI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace SpinLockI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias SpinLockI.scopes]
def scopes : List String := []

@[rocq_alias SpinLockI.newlock]
def newlock (_ : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  loc <- ccallU (E := crisE.{g+1} «Σ») MemHdr.alloc.{g+1} [Vint 1] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1} [loc, Vint 0] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) loc

@[rocq_alias SpinLockI.acquire]
def acquire (x : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  iterC (E := crisE.{g+1} «Σ») (R := Unit) (I := Unit)
    (fun _ =>
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      bRaw <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cas.{g+1}
        (x ++ [Vint 0, Vint 1]) ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      b <- unwrapU (E := crisE.{g+1} «Σ») (X := Z.{g+1}) (pargs [Tint] [bRaw]) ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      if b.down = 1 then
        Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Unit) (Sum.inl ())
      else if b.down = 0 then
        Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Unit) (Sum.inr ())
      else
        triggerUB (E := crisE.{g+1} «Σ») (A := Unit ⊕ Unit))
    () ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias SpinLockI.release]
def release (x : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1} (x ++ [Vint 0]) ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias SpinLockI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name SpinLockHdr.newlock.{g+1}),
        some (msk_real (msk_scp scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
            (newlock («Σ» := «Σ»))))),
     (fname.funid (fn_name SpinLockHdr.acquire.{g+1}),
        some (msk_real (msk_scp scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
            (acquire («Σ» := «Σ»))))),
     (fname.funid (fn_name SpinLockHdr.release.{g+1}),
        some (msk_real (msk_scp scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
            (release («Σ» := «Σ»)))))]

private theorem fnsems_lookup_mask {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems («Σ» := «Σ»)) fno = some (some x) →
      x.1 = msk_real (msk_scp scopes msk_true) := by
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
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

@[rocq_alias SpinLockI.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias SpinLockI.smod]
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
                simp [msk_real, msk_scp, subevent_pg_cris_eq] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_real, msk_scp, subevent_pg_cris_eq] at hmaskEvent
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

@[rocq_alias SpinLockI.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (smod («Σ» := «Σ»))

end SpinLockI

end

end CRIS
