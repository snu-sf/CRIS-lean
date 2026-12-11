/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.EliminationStack.StackHeader
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemHeader
public import CRIS.Library.Scheduler.SchHeader
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete elimination stack module

Lean port of `concurrent/elimination_stack/StackI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace StackI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias StackI.scopes]
def scopes : List String := []

@[rocq_alias StackI.new_stack]
def new_stack (_ : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  stack <- ccallU (E := crisE.{g+1} «Σ») MemHdr.alloc.{g+1} [Vint 2] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  stackPtr <- ((pargs [Tptr] [stack])?) ;;
  let b := stackPtr.down.1
  let ofs := stackPtr.down.2
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
    [Vptr (b, 0), Vint 0] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
    [Vptr (b, 1), Vint 0] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) stack

@[rocq_alias StackI._push]
def _push (args : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») (Unit ⊕ val.{g+1}) :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  parsed <- ((pargs [Tptr, Tuntyped] args)?) ;;
  let stackb := parsed.1.down.1
  let stackofs := parsed.1.down.2
  let v := parsed.2
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  head_old <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1}
    [Vptr (stackb, stackofs)] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  head_new <- ccallU (E := crisE.{g+1} «Σ») MemHdr.alloc.{g+1} [Vint 2] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  head_new_ptr <- ((pargs [Tptr] [head_new])?) ;;
  let head_newb := head_new_ptr.down.1
  let head_newofs := head_new_ptr.down.2
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
    [Vptr (head_newb, head_newofs), v] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
    [Vptr (head_newb, head_newofs + 1), head_old] ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ret <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cas.{g+1}
    [Vptr (stackb, stackofs), head_old, Vptr (head_newb, head_newofs)] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  cmp <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cmp.{g+1} [ret, head_old] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  match cmp with
  | Vint 0 =>
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      offer <- ccallU (E := crisE.{g+1} «Σ») MemHdr.alloc.{g+1} [Vint 2] ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      offerPtr <- ((pargs [Tptr] [offer])?) ;;
      let offerb := offerPtr.down.1
      let offerofs := offerPtr.down.2
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
        [Vptr (offerb, offerofs), v] ;;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
        [Vptr (offerb, offerofs + 1), Vint 0] ;;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
        [Vptr (stackb, stackofs + 1), Vptr (offerb, offerofs)] ;;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
        [Vptr (stackb, stackofs + 1), Vint 0] ;;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      ret <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cas.{g+1}
        [Vptr (offerb, offerofs + 1), Vint 0, Vint 2] ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      cmpret <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cmp.{g+1} [Vint 0, ret] ;;
      match cmpret with
      | Vint 0 =>
          Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1}) (Sum.inr Vundef)
      | Vint 1 =>
          Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1}) (Sum.inl ())
      | _ => triggerUB (E := crisE.{g+1} «Σ») (A := Unit ⊕ val.{g+1})
  | Vint 1 =>
      Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1}) (Sum.inr Vundef)
  | _ => triggerUB (E := crisE.{g+1} «Σ») (A := Unit ⊕ val.{g+1})

@[rocq_alias StackI._pop]
def _pop (args : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») (Unit ⊕ val.{g+1}) :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  stackPtr <- ((pargs [Tptr] args)?) ;;
  let stackb := stackPtr.down.1
  let stackofs := stackPtr.down.2
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  head_old <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1}
    [Vptr (stackb, stackofs)] ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  match head_old with
  | Vint 0 =>
      Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1}) (Sum.inr Vundef)
  | Vptr (head_oldb, head_oldofs) =>
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      head_old_data <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1}
        [Vptr (head_oldb, head_oldofs + 1)] ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      ret <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cas.{g+1}
        [Vptr (stackb, stackofs), head_old, head_old_data] ;;
      Sch.yield (E := crisE.{g+1} «Σ») ;;;
      cmp <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cmp.{g+1} [ret, head_old] ;;
      match cmp with
      | Vint 0 =>
          Sch.yield (E := crisE.{g+1} «Σ») ;;;
          offer <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1}
            [Vptr (stackb, stackofs + 1)] ;;
          match offer with
          | Vint 0 =>
              Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1}) (Sum.inl ())
          | Vptr (offerb, offerofs) =>
              Sch.yield (E := crisE.{g+1} «Σ») ;;;
              ret <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cas.{g+1}
                [Vptr (offerb, offerofs + 1), Vint 0, Vint 1] ;;
              Sch.yield (E := crisE.{g+1} «Σ») ;;;
              cmp <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cmp.{g+1}
                [ret, Vint 0] ;;
              Sch.yield (E := crisE.{g+1} «Σ») ;;;
              match cmp with
              | Vint 0 =>
                  Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1})
                    (Sum.inl ())
              | Vint 1 =>
                  Sch.yield (E := crisE.{g+1} «Σ») ;;;
                  ret <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1}
                    [Vptr (offerb, offerofs)] ;;
                  Sch.yield (E := crisE.{g+1} «Σ») ;;;
                  Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1})
                    (Sum.inr ret)
              | _ => triggerUB (E := crisE.{g+1} «Σ») (A := Unit ⊕ val.{g+1})
          | _ => triggerUB (E := crisE.{g+1} «Σ») (A := Unit ⊕ val.{g+1})
      | Vint 1 =>
          Sch.yield (E := crisE.{g+1} «Σ») ;;;
          ret <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1}
            [Vptr (head_oldb, head_oldofs)] ;;
          Sch.yield (E := crisE.{g+1} «Σ») ;;;
          Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ val.{g+1}) (Sum.inr ret)
      | _ => triggerUB (E := crisE.{g+1} «Σ») (A := Unit ⊕ val.{g+1})
  | _ => triggerUB (E := crisE.{g+1} «Σ») (A := Unit ⊕ val.{g+1})

@[rocq_alias StackI.push]
def push (args : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  iterC (E := crisE.{g+1} «Σ») (R := val.{g+1}) (I := Unit)
    (fun _ => _push («Σ» := «Σ») args) ()

@[rocq_alias StackI.pop]
def pop (args : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  iterC (E := crisE.{g+1} «Σ») (R := val.{g+1}) (I := Unit)
    (fun _ => _pop («Σ» := «Σ») args) ()

@[rocq_alias StackI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name StackHdr.new_stack.{g+1}),
        some (msk_real (msk_scp scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») StackHdr.new_stack.{g+1}
            (new_stack («Σ» := «Σ»))))),
     (fname.funid (fn_name StackHdr.push.{g+1}),
        some (msk_real (msk_scp scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») StackHdr.push.{g+1}
            (push («Σ» := «Σ»))))),
     (fname.funid (fn_name StackHdr.pop.{g+1}),
        some (msk_real (msk_scp scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») StackHdr.pop.{g+1}
            (pop («Σ» := «Σ»)))))]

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

@[rocq_alias StackI.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias StackI.Mod]
def Mod : SMod.t.{g+1} «Σ» :=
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

@[rocq_alias StackI.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (Mod («Σ» := «Σ»))

end StackI

end

end CRIS
