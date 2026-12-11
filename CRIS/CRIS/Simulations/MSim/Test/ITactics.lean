/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.ITactics

@[expose] public section

/-! # Smoke tests for MSim Iris tactics -/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open itreeS
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

section Smoke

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

example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true pt (iS) (iT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (Tau iS) (iT) := by
  iintro H
  istep_s
  iexact H

example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true pt (iS) (iT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (Tau (Tau iS)) (iT) := by
  iintro H
  isteps_s
  iexact H

example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps true (iS) (iT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (Tau iT) := by
  iintro H
  istep_t
  iexact H

example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps true (iS) (iT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (Tau (Tau iT)) := by
  iintro H
  isteps_t
  iexact H

variable (rS : Rs) (rT : Rt)

example :
    RR (rS) (rT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt
      (Ret (E := crisE.{g} sigma) rS)
      (Ret (E := crisE.{g} sigma) rT) := by
  iintro H
  istep
  iexact H

variable {X Y : Type (g+1)}
variable (x : X) (y : Y)
variable (kS : X → itree (crisE.{g} sigma) Rs)
variable (kT : Y → itree (crisE.{g} sigma) Rt)

example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true pt (kS x) (iT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (msim_choose_src (X := X) kS) (iT) := by
  iintro H
  iforce_s x
  iexact H

example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps true (iS) (kT y) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (msim_take_tgt (X := Y) kT) := by
  iintro H
  iforce_t y
  iexact H

variable (P : iProp sigma)
variable (ks : EventUnit.{g} → itree (crisE.{g} sigma) Rs)
variable (kt : EventUnit.{g} → itree (crisE.{g} sigma) Rt)

example :
    iprop(P -∗ isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true pt (ks PUnit.unit) iT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (msim_assume_src P ks) (iT) := by
  iintro H
  istep_s
  iapply H
  iexact ASM

example :
    iprop(P ∗ isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true pt (ks PUnit.unit) iT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (msim_guarantee_src P ks) (iT) := by
  iintro H
  iforce_s
  iexact H

example :
    iprop(P -∗ isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps true iS (kt PUnit.unit)) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (msim_guarantee_tgt P kt) := by
  iintro H
  istep_t
  iapply H
  iexact GRT

example :
    iprop(P ∗ isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps true iS (kt PUnit.unit)) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (msim_assume_tgt P kt) := by
  iintro H
  iforce_t
  iexact H

variable (fn : String) (arg : Any.t.{g})
variable (kNS : EventNat.{g} → itree (crisE.{g} sigma) Rs)
variable (kNT : EventNat.{g} → itree (crisE.{g} sigma) Rt)

example :
    iprop(∀ (tid : EventNat.{g}),
      isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
        grel RR true true (kNS tid) (kNT tid)) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt
      (msim_spawn_src (fn := fn) (varg := arg) kNS)
      (msim_spawn_tgt (fn := fn) (varg := arg) kNT) := by
  iintro H
  ispawn as (tid)
  ispecialize H $$ %tid
  iexact H

example :
    grel Rs Rt RR false false (iS) (iT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR true true (iS) (iT) := by
  iintro CIH
  iby_coind CIH

variable {Qs : Type rs} {Qt : Type rt}
variable (QQ : retr_type.{g,rs,rt} sigma Qs Qt)
variable (iSQ : itree (crisE.{g} sigma) Qs)
variable (iTQ : itree (crisE.{g} sigma) Qt)
variable (kSQ : Qs → itree (crisE.{g} sigma) Rs)
variable (kTQ : Qt → itree (crisE.{g} sigma) Rt)

example :
    iprop(isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
        grel QQ ps pt (iSQ) (iTQ) ∗
      (∀ rS0 rT0,
        QQ rS0 rT0 -∗
          isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
            grel RR false false (kSQ rS0) (kTQ rT0))) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (x <- iSQ ;; kSQ x) (x <- iTQ ;; kTQ x) := by
  iintro H
  icases H with ⟨Hsim, Hcont⟩
  ibind QQ [Hsim] as (rS0 rT0) Hqq
  iapply Hcont
  iexact Hqq

/- The remaining forms are parser/quotation smoke tests.  The executable
examples above exercise the goal-shape dispatchers. -/
macro "itactics_surface_syntax" : tactic =>
  `(tactic|
    (try istep as (_)
     try iforce_s
     try iforce_t
     try iforces_s
     try iforces_t
     try iinline_s
     try iinline_t
     try icall [] as (_) HIST
     try iyield [] HIST
     try ibind (fun _ _ => iprop(True)) as (_ _) Hqq
     try iIst HIST with []))

end Smoke

end CRIS
