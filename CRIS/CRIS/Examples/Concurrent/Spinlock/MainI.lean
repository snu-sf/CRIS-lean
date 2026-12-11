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

/-! # Concrete spinlock client module

Lean port of `concurrent/spinlock/MainI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace SpinLockMainI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias SpinLockMainI.scopes]
def scopes : List String := []

@[rocq_alias SpinLockMainI.main]
def main (_ : Any.t.{g+1}) : itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  v <- ccallU (E := crisE.{g+1} «Σ») MemHdr.alloc.{g+1} [Vint 1] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1} [v, Vint 0] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  l <- ccallU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1} [] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  t1 <- Sch.spawn (E := crisE.{g+1} «Σ»)
    ("incr", SpinLockMainHdr.arg_sany l v) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  t2 <- Sch.spawn (E := crisE.{g+1} «Σ»)
    ("incr", SpinLockMainHdr.arg_sany l v) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Sch.join (E := crisE.{g+1} «Σ») t1 ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Sch.join (E := crisE.{g+1} «Σ») t2 ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1} [l] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  xRaw <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1} [v] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  x <- unwrapU (E := crisE.{g+1} «Σ») (X := Z.{g+1}) (pargs [Tint] [xRaw]) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1} [l] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    ImpUnit.{g+2}
    (coreE.IO (O := Z.{g+2}) (I := ImpUnit.{g+2}) "printf" (ULift.up x.down)) ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
    (Any.upcast (T := ImpUnit.{g+1}) (ULift.up ()))

@[rocq_alias SpinLockMainI.incr]
def incr (arg : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  lv <- unwrapU (E := crisE.{g+1} «Σ»)
    (X := (ULift.{g+1,0} (mblock × ptrofs) × ULift.{g+1,0} (mblock × ptrofs)))
    (pargs [Tptr, Tptr] arg) ;;
  let l := lv.1.down
  let v := lv.2.down
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1} [Vptr l] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  xRaw <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1} [Vptr v] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  x <- unwrapU (E := crisE.{g+1} «Σ») (X := Z.{g+1}) (pargs [Tint] [xRaw]) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
    [Vptr v, Vint (x.down + 1)] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1} [Vptr l] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

def incr_sfun (arg : SAny.t.{g}) : itree (crisE.{g+1} «Σ») SAny.t.{g} :=
  xs <- unwrapU (E := crisE.{g+1} «Σ») (X := List val.{g})
    (SAny.downcast (T := List val.{g}) arg) ;;
  r <- incr («Σ» := «Σ») (xs.map SpinLockMainHdr.val_lift) ;;
  Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g})
    (SpinLockMainHdr.ret_sany (SpinLockMainHdr.val_shrink r))

@[rocq_alias SpinLockMainI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.entry,
        some (msk_real (msk_scp scopes msk_true),
          (none, main («Σ» := «Σ»)))),
     (fname.funid (fn_name SpinLockMainHdr.incr.{g+1}),
        some (msk_real (msk_scp scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ»)
            (fntyp SAny.t.{g} SAny.t.{g}) (incr_sfun («Σ» := «Σ»)))))]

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
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

@[rocq_alias SpinLockMainI.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias SpinLockMainI.smod]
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

@[rocq_alias SpinLockMainI.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (smod («Σ» := «Σ»))

end SpinLockMainI

end

end CRIS
