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

/-! # Concrete increment client module

Lean port of `concurrent/incr/ClientI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace ClientI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias ClientI.scopes]
def scopes : List String := []

@[rocq_alias ClientI.thread]
def thread (arg : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») IncrHdr.incr.{g+1} arg ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») IncrHdr.incr.{g+1} arg ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias ClientI.main]
def main (_ : Any.t.{g+1}) : itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ptrRaw <- ccallU (E := crisE.{g+1} «Σ») MemHdr.alloc.{g+1} [Vint 1] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  bofsRaw <- ((pargs [Tptr] [ptrRaw])?) ;;
  let bofs := bofsRaw.down
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1} [Vptr bofs, Vint 0] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  tid1 <- Sch.spawn (E := crisE.{g+1} «Σ»)
    (fn_name ClientHdr.thread.{g+1}, ClientHdr.ptr_arg_sany bofs) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  tid2 <- Sch.spawn (E := crisE.{g+1} «Σ»)
    (fn_name ClientHdr.thread.{g+1}, ClientHdr.ptr_arg_sany bofs) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Sch.join (E := crisE.{g+1} «Σ») tid1 ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Sch.join (E := crisE.{g+1} «Σ») tid2 ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  vRaw <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1} [Vptr bofs] ;;
  v <- ((pargs [Tint] [vRaw])?) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,g+1} val.{g+1})
    (coreE.IO (O := Z.{g+2}) (I := ULift.{g+2,g+1} val.{g+1})
      "OUT" (zOfInt v.down : Z.{g+2})) ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
    (Any.upcast (T := ImpUnit.{g+1}) (ULift.up ()))

def thread_sfun (arg : SAny.t.{g}) : itree (crisE.{g+1} «Σ») SAny.t.{g} :=
  xs <- unwrapU (E := crisE.{g+1} «Σ») (X := List val.{g})
    (SAny.downcast (T := List val.{g}) arg) ;;
  r <- thread («Σ» := «Σ») (xs.map ClientHdr.val_lift) ;;
  Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g})
    (ClientHdr.ret_sany (ClientHdr.val_shrink r))

@[rocq_alias ClientI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name ClientHdr.thread.{g+1}),
        some (msk_real (msk_scp scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ»)
            (fntyp SAny.t.{g} SAny.t.{g}) (thread_sfun («Σ» := «Σ»))))),
     (fname.entry,
        some (msk_real (msk_scp scopes msk_true),
          (none, main («Σ» := «Σ»))))]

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

@[rocq_alias ClientI.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias ClientI.smod]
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

@[rocq_alias ClientI.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (smod («Σ» := «Σ»))

end ClientI

end

end CRIS
