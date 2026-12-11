/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.SimNotations

@[expose] public section

/-! # State-resource tests for the combined MSim tactics -/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open itreeS
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

universe rs rt

section ISim

variable {«Σ» : GRA.{1}} [stateGS «Σ»]
variable (ctx : contextuality)
variable (fls : GMap fname (Option (fbody.{0} «Σ»)))
variable (flt : GMap fname (Option (fbody.{0} «Σ»)))
variable (Ist : iProp «Σ»)
variable (grel : isim_rel.{0,rs,rt} «Σ»)
variable {Rs : Type rs} {Rt : Type rt}
variable (RR : retr_type.{0,rs,rt} «Σ» Rs Rt)
variable (ps pt : Bool)
variable (iS : itree (crisE.{0} «Σ») Rs)
variable (iT : itree (crisE.{0} «Σ») Rt)
variable (k : key) (v v' : Any.t.{0})
variable (kGetS : Any.t.{0} → itree (crisE.{0} «Σ») Rs)
variable (kPutS : EventUnit.{0} → itree (crisE.{0} «Σ») Rs)
variable (kGetT : Any.t.{0} → itree (crisE.{0} «Σ») Rt)
variable (kPutT : EventUnit.{0} → itree (crisE.{0} «Σ») Rt)

example :
    iprop((k ↦src v) ∗
      ((k ↦src v) -∗
        isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
          grel RR true pt (kGetS v) iT)) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (msim_sget_src k kGetS) iT := by
  iintro ⟨H, CONT⟩
  cGetS H
  iapply CONT
  iexact H

example :
    iprop((k ↦src v) ∗
      ((k ↦src v') -∗
        isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
          grel RR true pt (kPutS PUnit.unit) iT)) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (msim_sput_src k v' kPutS) iT := by
  iintro ⟨H, CONT⟩
  cPutS H
  iapply CONT
  iexact H

example :
    iprop((k ↦tgt v) ∗
      ((k ↦tgt v) -∗
        isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
          grel RR ps true iS (kGetT v))) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt iS (msim_sget_tgt k kGetT) := by
  iintro ⟨H, CONT⟩
  cGetT H
  iapply CONT
  iexact H

example :
    iprop((k ↦tgt v) ∗
      ((k ↦tgt v') -∗
        isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
          grel RR ps true iS (kPutT PUnit.unit))) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt iS (msim_sput_tgt k v' kPutT) := by
  iintro ⟨H, CONT⟩
  cPutT H
  iapply CONT
  iexact H

end ISim

section WSim

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}}
variable {α : GAT.t.{1}} {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]
variable (fls : GMap fname (Option (fbody.{0} «Σ»)))
variable (flt : GMap fname (Option (fbody.{0} «Σ»)))
variable (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset)
variable (grel : isim_rel.{0,rs,rt} «Σ»)
variable {Rs : Type rs} {Rt : Type rt}
variable (RR : retr_type.{0,rs,rt} «Σ» Rs Rt)
variable (ps pt : Bool)
variable (iS : itree (crisE.{0} «Σ») Rs)
variable (iT : itree (crisE.{0} «Σ») Rt)
variable (k : key) (v v' : Any.t.{0})
variable (kGetS : Any.t.{0} → itree (crisE.{0} «Σ») Rs)
variable (kPutS : EventUnit.{0} → itree (crisE.{0} «Σ») Rs)
variable (kGetT : Any.t.{0} → itree (crisE.{0} «Σ») Rt)
variable (kPutT : EventUnit.{0} → itree (crisE.{0} «Σ») Rt)

example :
    iprop((k ↦src v) ∗
      ((k ↦src v) -∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep
          grel Rs Rt RR true pt (kGetS v) iT)) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep
      grel Rs Rt RR ps pt (msim_sget_src k kGetS) iT := by
  iintro ⟨H, CONT⟩
  cGetS H
  iapply CONT
  iexact H

example :
    iprop((k ↦src v) ∗
      ((k ↦src v') -∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep
          grel Rs Rt RR true pt (kPutS PUnit.unit) iT)) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep
      grel Rs Rt RR ps pt (msim_sput_src k v' kPutS) iT := by
  iintro ⟨H, CONT⟩
  cPutS H
  iapply CONT
  iexact H

example :
    iprop((k ↦tgt v) ∗
      ((k ↦tgt v) -∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep
          grel Rs Rt RR ps true iS (kGetT v))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep
      grel Rs Rt RR ps pt iS (msim_sget_tgt k kGetT) := by
  iintro ⟨H, CONT⟩
  cGetT H
  iapply CONT
  iexact H

example :
    iprop((k ↦tgt v) ∗
      ((k ↦tgt v') -∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep
          grel Rs Rt RR ps true iS (kPutT PUnit.unit))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep
      grel Rs Rt RR ps pt iS (msim_sput_tgt k v' kPutT) := by
  iintro ⟨H, CONT⟩
  cPutT H
  iapply CONT
  iexact H

end WSim

end CRIS
