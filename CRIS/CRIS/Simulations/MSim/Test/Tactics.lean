/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.SimNotations

@[expose] public section

/-! # Branch tests for combined MSim tactics -/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open itreeS
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option linter.unusedTactic false

section Simplification

-- Pins `cSimpl_copset`: Coq `(E \ E') ∪ E'` branch.
example (E E' : CoPset) (SUB : E' ⊆ E) : (E \ E') ∪ E' = E := by
  cSimpl_copset

-- Pins `cSimpl_copset`: Coq `(E ∪ E') \ E'` branch.
example (E E' : CoPset) (SUB : E ## E') : (E ∪ E') \ E' = E := by
  cSimpl_copset

-- Pins `cSimpl_copset`: Coq `E \ E` branch.
example (E : CoPset) : E \ E = ∅ := by
  cSimpl_copset

-- Pins `cSimpl_copset`: Coq `∅ ∪ E` branch.
example (E : CoPset) : ∅ ∪ E = E := by
  cSimpl_copset

-- Pins `cSimpl_copset`: Coq `E ∪ ∅` branch.
example (E : CoPset) : E ∪ ∅ = E := by
  cSimpl_copset

-- Pins `cSimpl_des`: Coq unit-hypothesis branch.
example (u : Unit) : True := by
  cSimpl_des

-- Pins `cSimpl_des`: Coq pair-equality inversion branch.
example (a b c d : Nat) (H : (a, b) = (c, d)) : a = c := by
  cSimpl_des

-- Pins `cSimpl`: Coq `Any.downcast _ = Some _` branch.
example (a : Any.t.{0}) (n : Nat) (H : Any.downcast a = some n) :
    a = Any.upcast n := by
  cSimpl

-- Pins `cSimpl`: Coq `Any.upcast _ = Any.upcast _` branch.
example (n m : Nat) (H : Any.upcast n = Any.upcast m) : n = m := by
  cSimpl

-- Pins `cSimpl`: Coq `SAny.downcast _ = Some _` branch.
example (a : SAny.t.{0}) (n : Nat) (H : SAny.downcast a = some n) :
    a = SAny.upcast n := by
  cSimpl

-- Pins `cSimpl`: Coq `SAny.upcast _ = SAny.upcast _` branch.
example (n m : Nat) (H : SAny.upcast n = SAny.upcast m) : n = m := by
  cSimpl

-- Pins `cSimpl`: Coq `Some _ = Some _` branch.
example (n m : Nat) (H : some n = some m) : n = m := by
  cSimpl

end Simplification

section IsimWrappers

universe g rs rt

variable {sigma : GRA.{g+1}}
variable [stateGS sigma]
variable (ctx : contextuality)
variable (fls : GMap fname (Option (fbody.{g} sigma)))
variable (flt : GMap fname (Option (fbody.{g} sigma)))
variable (Ist : iProp sigma)
variable (grel : isim_rel.{g,rs,rt} sigma)
variable {Rs : Type rs} {Rt : Type rt}
variable (RR : retr_type.{g,rs,rt} sigma Rs Rt)
variable (ps pt : Bool)
variable (iS : itree (crisE.{g} sigma) Rs)
variable (iT : itree (crisE.{g} sigma) Rt)

-- Pins `iwcase`: Coq `isim` arm through `cStepS`.
example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true pt iS iT ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (Tau iS) iT := by
  iintro H
  cStepS
  iexact H

-- Pins `cStepsS`: recursive wrapper over the selected `isim` source-step arm.
example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true pt iS iT ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (Tau (Tau iS)) iT := by
  iintro H
  cStepsS
  iexact H

-- Pins `cStepT`: target wrapper over the selected `isim` target-step arm.
example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps true iS iT ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt iS (Tau iT) := by
  iintro H
  cStepT
  iexact H

variable (rS : Rs) (rT : Rt)

-- Pins `cStep`: synchronized return wrapper.
example :
    RR rS rT ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt
      (Ret (E := crisE.{g} sigma) rS)
      (Ret (E := crisE.{g} sigma) rT) := by
  iintro H
  cStep
  iexact H

variable {X Y : Type (g+1)}
variable (x : X) (y : Y)
variable (kS : X → itree (crisE.{g} sigma) Rs)
variable (kT : Y → itree (crisE.{g} sigma) Rt)

-- Pins `cForceS p`: selected `isim` source-force arm with explicit witness.
example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true pt (kS x) iT ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (msim_choose_src (X := X) kS) iT := by
  iintro H
  cForceS x
  iexact H

-- Pins `cForceT p`: selected `isim` target-force arm with explicit witness.
example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps true iS (kT y) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt iS (msim_take_tgt (X := Y) kT) := by
  iintro H
  cForceT y
  iexact H

-- Pins `cByCoind`: selected `isim` coinduction-progress wrapper.
example :
    grel Rs Rt RR false false iS iT ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true true iS iT := by
  iintro CIH
  cByCoind CIH

variable {Qs : Type rs} {Qt : Type rt}
variable (QQ : retr_type.{g,rs,rt} sigma Qs Qt)
variable (iSQ : itree (crisE.{g} sigma) Qs)
variable (iTQ : itree (crisE.{g} sigma) Qt)
variable (kSQ : Qs → itree (crisE.{g} sigma) Rs)
variable (kTQ : Qt → itree (crisE.{g} sigma) Rt)

-- Pins `cBind RR [hyps]`: selected `isim` bind wrapper.
example :
    iprop(isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
        grel QQ ps pt iSQ iTQ ∗
      (∀ rS0 rT0,
        QQ rS0 rT0 -∗
          isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
            grel RR false false (kSQ rS0) (kTQ rT0))) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (x <- iSQ ;; kSQ x) (x <- iTQ ;; kTQ x) := by
  iintro H
  icases H with ⟨Hsim, Hcont⟩
  cBind QQ [Hsim] as (rS0 rT0) Hqq
  iapply Hcont
  iexact Hqq

end IsimWrappers

section WsimCoindWrappers

universe rs rt

variable {Γ : HRA.{2}}
variable {sigma : GRA.{2}}
variable {α : GAT.t.{2}} {β : GATIntp.t (iProp sigma) α} {τ : TypG.t.{2}}
variable [subHG Γ sigma] [invGS Γ sigma α] [crisG Γ sigma α β τ]
variable [stateGS sigma]

variable (fls : GMap fname (Option (fbody.{1} sigma)))
variable (flt : GMap fname (Option (fbody.{1} sigma)))
variable (Ist : iProp sigma)
variable (grel : isim_rel.{1,rs,rt} sigma)
variable {Rs : Type rs} {Rt : Type rt}
variable (RR : retr_type.{1,rs,rt} sigma Rs Rt)
variable (iS : itree (crisE.{1} sigma) Rs)
variable (iT : itree (crisE.{1} sigma) Rt)

local notation "W" Ep:arg ps:arg pt:arg src:arg tgt:arg =>
  wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep grel Rs Rt RR ps pt src tgt

local notation "E0" => ((∅, ∅) : CoPset × CoPset)

-- Pins `cByCoind`: selected `wsim` arm and world-invariant framing.
example :
    iprop(winv (Γ := Γ) (α := α) (β := β) E0 -∗
      grel Rs Rt RR false false iS iT) ⊢
    W E0 true true iS iT := by
  iintro CIH
  cByCoind CIH

-- Pins executable `cCoind ... with _ _`: stop proof mode, pack two states,
-- select `wsim_coind`, and restore the original state binders.
example (rS : Rs) (rT : Rt) :
    RR rS rT ⊢
    W E0 false false
      (Ret (E := crisE.{1} sigma) rS)
      (Ret (E := crisE.{1} sigma) rT) := by
  iintro HRR
  cCoind CIH g LEg with rS rT
  have CIHcheck := CIH rS rT
  clear CIHcheck
  istart
  iintro HRR
  cStep
  iexact HRR

end WsimCoindWrappers

/- Lower-level `wsim` branch coverage also lives in `Test/WTactics.lean`. -/

/- Parser/quotation smoke coverage for the remaining wrapper spellings. -/
macro "ctactics_surface_syntax" : tactic =>
  `(tactic|
    (try cStep as (_)
     try cStepsT
     try cForcesS
     try cForcesT
     try cInlineS
     try cInlineT
     try cCall [] as (_) HIST
     try cSpawn as (_)
     try cYield [] HIST
     try cBind (fun _ _ => iprop(True)) as (_ _) Hqq
     try cIst HIST with []
     try cCoind CIH g LEg
     try (cCoind CIH g LEg with x y)
     try cCoind CIH g LEg with (x y)))

example : True := by
  ctactics_surface_syntax
  trivial

end CRIS
