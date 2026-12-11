/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.SMod
public import CRIS.Lib.ITreelib
public import CRIS.IrisCompat.Std.Mapset
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Scheduler function signature header

Lean port of `library/scheduler/SchHeader.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

/-- Lean representation of Coq's `unit` when used in scheduler `Any.t` payloads. -/
abbrev SchUnit.{g} : Type (g+1) := ULift.{g+1,0} Unit

/-- Lean representation of Coq's `nat` when used in scheduler `Any.t` payloads. -/
abbrev SchNat.{g} : Type (g+1) := ULift.{g+1,0} Nat

/-- Lifted payload for Coq's `option bool` core choices. -/
abbrev SchOptBool.{g} : Type (g+1) := ULift.{g+1,0} (Option Bool)

namespace SchHdr

@[rocq_alias SchHdr._spawn]
def _spawn.{g} : fnsig_t (String × SAny.t.{g}) SchUnit.{g} :=
  fnsig "Sch._spawn" (fntyp (String × SAny.t.{g}) SchUnit.{g})

@[rocq_alias SchHdr.spawn]
def spawn.{g} : fnsig_t (String × SAny.t.{g}) SchNat.{g} :=
  fnsig "Sch.spawn" (fntyp (String × SAny.t.{g}) SchNat.{g})

@[rocq_alias SchHdr.yield]
def yield.{g} : fnsig_t SchUnit.{g} SchUnit.{g} :=
  fnsig "Sch.yield" (fntyp SchUnit.{g} SchUnit.{g})

@[rocq_alias SchHdr.join]
def join.{g} : fnsig_t SchNat.{g} (Option SAny.t.{g}) :=
  fnsig "Sch.join" (fntyp SchNat.{g} (Option SAny.t.{g}))

@[rocq_alias SchHdr.exports]
def exports : GSet String :=
  LawfulSet.ofList [fn_name spawn.{0}, fn_name yield.{0}, fn_name join.{0}]

end SchHdr

@[rocq_alias SCH]
def SCH : String := "sch"

attribute [irreducible] SCH

/-! ## Wrapping fspecs -/

section FSpec

variable {E : iEvent.{g}} [coreE.{g} -< E]

@[rocq_alias sfunN]
def sfunN {A R : Type g} (ft : fntyp_t A R) (body : A → itree E R) :
    SAny.t.{g} → itree E SAny.t.{g} :=
  fun varg =>
    x <- unwrapN (E := E) (X := A) (SAny.downcast (T := A) varg) ;;
    vret <- body x ;;
    Ret (E := E) (R := SAny.t.{g}) (SAny.upcast vret)

@[rocq_alias sfunU]
def sfunU {A R : Type g} (ft : fntyp_t A R) (body : A → itree E R) :
    SAny.t.{g} → itree E SAny.t.{g} :=
  fun varg =>
    x <- unwrapU (E := E) (X := A) (SAny.downcast (T := A) varg) ;;
    vret <- body x ;;
    Ret (E := E) (R := SAny.t.{g}) (SAny.upcast vret)

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}

@[rocq_alias interp_cond]
def interp_cond (s : Sigma (fun n : Nat => GTerm.t α n)) : iProp «Σ» :=
  match s with
  | Sigma.mk n p => GTermSem.t (β := β) n p

end FSpec

namespace Sch

section Sch

variable {E : iEvent.{g+1}} [coreE.{g+1} -< E] [callE.{g+1} -< E]

@[rocq_alias Sch.spawn]
def spawn (fnarg : String × SAny.t.{g}) : itree E Nat :=
  tid <- ccallU (E := E) SchHdr.spawn.{g} fnarg ;;
  Ret (E := E) (R := Nat) tid.down

@[rocq_alias Sch.choose_optbool]
def choose_optbool : itree E SchOptBool.{g+1} :=
  trigger (E := coreE.{g+1}) (F := E) SchOptBool.{g+1}
    (coreE.Choose SchOptBool.{g+1})

def yieldArg : Any.t.{g+1} :=
  Any.upcast (T := SchUnit.{g}) (ULift.up ())

def yieldCall : itree E Any.t.{g+1} :=
  trigger (E := callE.{g+1}) (F := E) Any.t.{g+1}
    (callE.Call (fn_name SchHdr.yield.{g}) yieldArg)

/-- Cooperative scheduler yield loop. -/
@[rocq_alias Sch.yield]
def yield : itree E Unit :=
  Seal.sealing SCH
    (iterC (E := E) (R := Unit) (I := Unit)
      (fun _ =>
        b <- choose_optbool (E := E) ;;
        match b.down with
        | none => Ret (E := E) (R := Unit ⊕ Unit) (Sum.inr ())
        | some false => Ret (E := E) (R := Unit ⊕ Unit) (Sum.inl ())
        | some true =>
            yieldCall (E := E) ;;;
            Ret (E := E) (R := Unit ⊕ Unit) (Sum.inl ()))
      ())

@[rocq_alias Sch.terminate]
def terminate : itree E Unit :=
  Seal.sealing SCH
    (iterC (E := E) (R := Unit) (I := Unit)
      (fun _ =>
        yieldCall (E := E) ;;;
        Ret (E := E) (R := Unit ⊕ Unit) (Sum.inl ()))
      ())

@[rocq_alias Sch.join]
def join (tid : Nat) : itree E SAny.t.{g} :=
  ors <- ccallU (E := E) SchHdr.join.{g} (ULift.up tid) ;;
  unwrapU (E := E) (X := SAny.t.{g}) ors

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [agE.{g+1} «Σ» -< E]

def namespaceGuarantee (N : Namespace) : itree E Unit :=
  trigger (E := agE.{g+1} «Σ») (F := E) EventUnit.{g+1}
    (agE.Guarantee (winv (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset)))) ;;;
  Ret (E := E) (R := Unit) ()

def namespaceAssume (N : Namespace) : itree E Unit :=
  trigger (E := agE.{g+1} «Σ») (F := E) EventUnit.{g+1}
    (agE.Assume (winv (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset)))) ;;;
  Ret (E := E) (R := Unit) ()

@[rocq_alias Sch.yield_namespace]
def yield_namespace (N : Option Namespace) : itree E Unit :=
  match N with
  | some N =>
      iterC (E := E) (R := Unit) (I := Unit)
        (fun _ =>
          b <- choose_optbool (E := E) ;;
          match b.down with
          | none => Ret (E := E) (R := Unit ⊕ Unit) (Sum.inr ())
          | some false => Ret (E := E) (R := Unit ⊕ Unit) (Sum.inl ())
          | some true =>
              namespaceGuarantee (E := E) («Σ» := «Σ») (α := α) (β := β) N ;;;
              yieldCall (E := E) ;;;
              namespaceAssume (E := E) («Σ» := «Σ») (α := α) (β := β) N ;;;
              Ret (E := E) (R := Unit ⊕ Unit) (Sum.inl ()))
        ()
  | none => yield (E := E)

end Sch

end Sch

@[inherit_doc Sch.yield]
scoped notation "𝒴" => Sch.yield

/-! ## Yield unfold lemmas and combinators -/

section yield_unfold

variable {E : iEvent.{g+1}} [coreE.{g+1} -< E] [callE.{g+1} -< E]

@[rocq_alias yield_unfold]
theorem yield_unfold :
    (Sch.yield (E := E)) =
      Tau (b <- Sch.choose_optbool (E := E) ;;
        match b.down with
        | none => Ret (E := E) (R := Unit) ()
        | some false => Sch.yield (E := E)
        | some true =>
            Sch.yieldCall (E := E) ;;;
            Sch.yield (E := E)) := by
  unfold Sch.yield
  rw [Seal.sealing_eq, unfold_iterC]
  apply congrArg Tau
  rw [itreeS.bind_bind]
  congr
  funext b
  cases b with
  | up ob =>
      cases ob with
      | none =>
          simp [Sch.choose_optbool, Sch.yieldCall, ITree.on_left, itreeS.bind_ret_l]
      | some bb =>
          cases bb
          · simp [Sch.choose_optbool, Sch.yieldCall, ITree.on_left, itreeS.bind_ret_l]
            rw [unfold_iterC]
            rw [itreeS.bind_bind]
            rfl
          · rw [itreeS.bind_bind]
            simp [Sch.choose_optbool, Sch.yieldCall, ITree.on_left, itreeS.bind_ret_l]
            rw [unfold_iterC]
            rw [itreeS.bind_bind]
            rfl

end yield_unfold

section yield

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]

@[rocq_alias option_Guarantee]
def option_Guarantee (N : Option Namespace) : itree (crisE.{g+1} «Σ») Unit :=
  match N with
  | some N =>
      trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
        (agE.Guarantee (winv (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset)))) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
  | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()

@[rocq_alias option_Assume]
def option_Assume (N : Option Namespace) : itree (crisE.{g+1} «Σ») Unit :=
  match N with
  | some N =>
      trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
        (agE.Assume (winv (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset)))) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
  | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()

@[rocq_alias yield_namespace_yield]
theorem yield_namespace_yield :
    Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α) (β := β) none =
      Sch.yield (E := crisE.{g+1} «Σ») := by
  rfl

@[rocq_alias yield_namespace_unfold]
theorem yield_namespace_unfold (N : Option Namespace) :
    Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α) (β := β) N =
      Tau (b <- Sch.choose_optbool (E := crisE.{g+1} «Σ») ;;
        match b.down with
        | none => Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
        | some false =>
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
              (β := β) N
        | some true =>
            option_Guarantee («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yieldCall (E := crisE.{g+1} «Σ») ;;;
            option_Assume («Σ» := «Σ») (α := α) (β := β) N ;;;
            Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
              (β := β) N) := by
  cases N with
  | none =>
      conv_lhs =>
        rw [yield_namespace_yield, yield_unfold]
      simp [Sch.yield_namespace, option_Guarantee, option_Assume, itreeS.bind_ret_l]
  | some N =>
      simp [Sch.yield_namespace]
      rw [unfold_iterC]
      apply congrArg Tau
      rw [itreeS.bind_bind]
      congr
      funext b
      cases b with
      | up ob =>
          cases ob with
          | none =>
              simp [Sch.choose_optbool, Sch.namespaceGuarantee, Sch.namespaceAssume,
                Sch.yieldCall, ITree.on_left, itreeS.bind_ret_l]
          | some bb =>
              cases bb
              · simp [Sch.choose_optbool, Sch.namespaceGuarantee, Sch.namespaceAssume,
                  Sch.yieldCall, ITree.on_left, itreeS.bind_ret_l]
                rw [unfold_iterC]
                rw [itreeS.bind_bind]
                rw [itreeS.bind_bind]
                simp [itreeS.bind_ret_l, itreeS.bind_bind]
                congr
              · rw [itreeS.bind_bind]
                rw [itreeS.bind_bind]
                rw [itreeS.bind_bind]
                simp [Sch.choose_optbool, Sch.namespaceGuarantee, Sch.namespaceAssume,
                  option_Guarantee, option_Assume, Sch.yieldCall, ITree.on_left,
                  itreeS.bind_ret_l]
                rw [unfold_iterC]
                rw [itreeS.bind_bind]
                rw [itreeS.bind_bind]
                simp [itreeS.bind_ret_l, itreeS.bind_bind]
                congr

end yield

@[rocq_alias yield_iter]
def yield_iter {E : iEvent.{g+1}} [coreE.{g+1} -< E] [callE.{g+1} -< E] {I : Type u}
    {R : Type v} (body : I → itree E (I ⊕ R)) (arg : I) : itree E R :=
  ret <- ITree.iter (fun arg : I => Sch.yield (E := E) ;;; body arg) arg ;;
  Sch.yield (E := E) ;;;
  Ret (E := E) (R := R) ret

@[rocq_alias unfold_yield_iter]
theorem unfold_yield_iter {E : iEvent.{g+1}} [coreE.{g+1} -< E] [callE.{g+1} -< E]
    {I : Type u} {R : Type v} (body : I → itree E (I ⊕ R)) (arg : I) :
    yield_iter (E := E) body arg =
      Sch.yield (E := E) ;;;
      ret <- body arg ;;
      match ret with
      | Sum.inl i => Tau (yield_iter (E := E) body i)
      | Sum.inr ret =>
          Sch.yield (E := E) ;;;
          Ret (E := E) (R := R) ret := by
  unfold yield_iter
  rw [itreeS.unfold_iter]
  rw [itreeS.bind_bind]
  rw [itreeS.bind_bind]
  congr
  funext _
  congr
  funext ret
  cases ret with
  | inl i => simp [ITree.on_left, itreeS.bind_tau]
  | inr ret => simp [ITree.on_left, itreeS.bind_ret_l]

@[rocq_alias yield_namespace_iter]
def yield_namespace_iter {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
    {β : GATIntp.t (iProp «Σ») α} [subHG Γ «Σ»] [invGS Γ «Σ» α] {I : Type u}
    {R : Type v} (N : Option Namespace) (body : I → itree (crisE.{g+1} «Σ») (I ⊕ R))
    (arg : I) : itree (crisE.{g+1} «Σ») R :=
  ret <- ITree.iter (fun arg : I =>
    Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α) (β := β)
      N ;;; body arg) arg ;;
  Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α) (β := β)
    N ;;;
  Ret (E := crisE.{g+1} «Σ») (R := R) ret

@[rocq_alias unfold_yield_namespace_iter]
theorem unfold_yield_namespace_iter {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
    {α : GAT.t.{g+2}} {β : GATIntp.t (iProp «Σ») α} [subHG Γ «Σ»]
    [invGS Γ «Σ» α] {I : Type u} {R : Type v} (N : Option Namespace)
    (body : I → itree (crisE.{g+1} «Σ») (I ⊕ R)) (arg : I) :
    yield_namespace_iter («Σ» := «Σ») (α := α) (β := β) N body arg =
      Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α) (β := β)
        N ;;;
      ret <- body arg ;;
      match ret with
      | Sum.inl i =>
          Tau (yield_namespace_iter («Σ» := «Σ») (α := α) (β := β)
            N body i)
      | Sum.inr ret =>
          Sch.yield_namespace (E := crisE.{g+1} «Σ») («Σ» := «Σ») (α := α)
            (β := β) N ;;;
          Ret (E := crisE.{g+1} «Σ») (R := R) ret := by
  unfold yield_namespace_iter
  rw [itreeS.unfold_iter]
  rw [itreeS.bind_bind]
  rw [itreeS.bind_bind]
  congr
  funext _
  congr
  funext ret
  cases ret with
  | inl i => simp [ITree.on_left, itreeS.bind_tau]
  | inr ret => simp [ITree.on_left, itreeS.bind_ret_l]

end
end CRIS
