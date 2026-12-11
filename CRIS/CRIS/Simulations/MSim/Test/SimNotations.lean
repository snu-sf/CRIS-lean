/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.SimNotations

@[expose] public section

/-! # Tests for MSim pretty-printing notations -/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open itreeS
open scoped itreeS.ITreeNotations
open scoped CRIS
open scoped PartialMap

set_option linter.unusedVariables false

section Maps

variable (m1 m2 : GMap Nat (Option Nat))

/-- info: m1 +# m2 : GMap ℕ (Option ℕ) -/
#guard_msgs in #check m1 +# m2

/-- info: {[1 # 2 ; 3 # 4]} : GMap ℕ (Option ℕ) -/
#guard_msgs in #check ({[1 # 2 ; 3 # 4]} : GMap Nat (Option Nat))

variable {sigma : GRA.{2}}
variable (f1 f2 : fspec.{1} sigma)

/-- info: {[(fname.entry) @ (f1) ; (fname.funid "f") @ (f2)]} : GMap fname (fspec_rel sigma) -/
#guard_msgs in
#check ({[fname.entry @ f1 ; (fname.funid "f") @ f2]} : GMap fname (fspec_rel sigma))

end Maps

section ISimDisplay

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
variable (P : iProp sigma)

/-- trace: sigma : GRA
inst✝ : stateGS sigma
ctx : contextuality
fls flt : GMap fname (Option (fbody sigma))
Ist : iProp sigma
grel : isim_rel sigma
Rs : Type rs
Rt : Type rt
RR : retr_type sigma Rs Rt
ps pt : Bool
iS : itree (crisE sigma) Rs
iT : itree (crisE sigma) Rt
P : iProp sigma
⊢ 
  ∗H : isim ctx fls flt Ist grel RR ps pt iS iT
  ⊢∗
  ⊢isim
  iS

  iT
  { RR } -/
#guard_msgs (whitespace := lax) in
example :
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (iT) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (iT) := by
  iintro H
  trace_state
  iexact H

/-- trace: sigma : GRA
inst✝ : stateGS sigma
ctx : contextuality
fls flt : GMap fname (Option (fbody sigma))
Ist : iProp sigma
grel : isim_rel sigma
Rs : Type rs
Rt : Type rt
RR : retr_type sigma Rs Rt
ps pt : Bool
iS : itree (crisE sigma) Rs
iT : itree (crisE sigma) Rt
P : iProp sigma
⊢ 
  □HT : True
  ⊢□
  ∗H : isim ctx fls flt Ist grel RR ps pt iS iT
  ⊢∗
  ⊢isim
  iS

  iT
  { RR } -/
#guard_msgs (whitespace := lax) in
example :
    iprop(⌜True⌝ ∗ isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (iT)) ⊢
    isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (iT) := by
  iintro ⟨#HT, H⟩
  trace_state
  iexact H

/-- trace: sigma : GRA
inst✝ : stateGS sigma
ctx : contextuality
fls flt : GMap fname (Option (fbody sigma))
Ist : iProp sigma
grel : isim_rel sigma
Rs : Type rs
Rt : Type rt
RR : retr_type sigma Rs Rt
ps pt : Bool
iS : itree (crisE sigma) Rs
iT : itree (crisE sigma) Rt
P : iProp sigma
⊢ 
  ∗H : P ∗ isim ctx fls flt Ist grel RR ps pt iS iT
  ⊢∗
  ⊢isim
  P ∗ ISIM -/
#guard_msgs in
example :
    iprop(P ∗ isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (iT)) ⊢
    iprop(P ∗ isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (iT)) := by
  iintro H
  trace_state
  iexact H

/-- trace: sigma : GRA
inst✝ : stateGS sigma
ctx : contextuality
fls flt : GMap fname (Option (fbody sigma))
Ist : iProp sigma
grel : isim_rel sigma
Rs : Type rs
Rt : Type rt
RR : retr_type sigma Rs Rt
ps pt : Bool
iS : itree (crisE sigma) Rs
iT : itree (crisE sigma) Rt
P : iProp sigma
⊢ 
  ∗H : P -∗ isim ctx fls flt Ist grel RR ps pt iS iT
  ⊢∗
  ⊢isim
  P -∗ ISIM -/
#guard_msgs in
example :
    iprop(P -∗ isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (iT)) ⊢
    iprop(P -∗ isim (ctx := ctx) (fl_src := fls) (fl_tgt := flt) (Ist := Ist)
      grel RR ps pt (iS) (iT)) := by
  iintro H
  trace_state
  iexact H

end ISimDisplay

section WSimDisplay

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
variable (ps pt : Bool)
variable (iS : itree (crisE.{1} sigma) Rs)
variable (iT : itree (crisE.{1} sigma) Rt)
variable (Ew E : CoPset)
variable (P : iProp sigma)

/-- trace: Γ : HRA
sigma : GRA
α : GAT.t
β : GATIntp.t (iProp sigma) α
τ : TypG.t
inst✝³ : subHG Γ sigma
inst✝² : invGS Γ sigma α
inst✝¹ : crisG Γ sigma α β τ
inst✝ : stateGS sigma
fls flt : GMap fname (Option (fbody sigma))
Ist : iProp sigma
grel : isim_rel sigma
Rs : Type rs
Rt : Type rt
RR : retr_type sigma Rs Rt
ps pt : Bool
iS : itree (crisE sigma) Rs
iT : itree (crisE sigma) Rt
Ew E : CoPset
P : iProp sigma
⊢ 
  ∗H : wsim fls flt Ist (Ew, E) grel Rs Rt RR ps pt iS iT
  ⊢∗
  ⊢params
  Ew E grel ps pt
  ⊢wsim
  iS

  iT
  { RR } -/
#guard_msgs (whitespace := lax) in
example :
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (Ew, E) grel Rs Rt RR ps pt
      (iS) (iT) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (Ew, E) grel Rs Rt RR ps pt
      (iS) (iT) := by
  iintro H
  trace_state
  iexact H

/-- trace: Γ : HRA
sigma : GRA
α : GAT.t
β : GATIntp.t (iProp sigma) α
τ : TypG.t
inst✝³ : subHG Γ sigma
inst✝² : invGS Γ sigma α
inst✝¹ : crisG Γ sigma α β τ
inst✝ : stateGS sigma
fls flt : GMap fname (Option (fbody sigma))
Ist : iProp sigma
grel : isim_rel sigma
Rs : Type rs
Rt : Type rt
RR : retr_type sigma Rs Rt
ps pt : Bool
iS : itree (crisE sigma) Rs
iT : itree (crisE sigma) Rt
Ew E : CoPset
P : iProp sigma
⊢ 
  ∗H : wsim fls flt Ist (∅, ∅) ibot Rs Rt RR false false iS iT
  ⊢∗
  ⊢params
  ∅ ∅ ibot false false
  ⊢wsim
  iS

  iT
  { RR } -/
#guard_msgs (whitespace := lax) in
example :
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist ((∅ : CoPset), (∅ : CoPset))
      (ibot («Σ» := sigma)) Rs Rt RR false false (iS) (iT) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist ((∅ : CoPset), (∅ : CoPset))
      (ibot («Σ» := sigma)) Rs Rt RR false false (iS) (iT) := by
  iintro H
  trace_state
  iexact H

/-- trace: Γ : HRA
sigma : GRA
α : GAT.t
β : GATIntp.t (iProp sigma) α
τ : TypG.t
inst✝³ : subHG Γ sigma
inst✝² : invGS Γ sigma α
inst✝¹ : crisG Γ sigma α β τ
inst✝ : stateGS sigma
fls flt : GMap fname (Option (fbody sigma))
Ist : iProp sigma
grel : isim_rel sigma
Rs : Type rs
Rt : Type rt
RR : retr_type sigma Rs Rt
ps pt : Bool
iS : itree (crisE sigma) Rs
iT : itree (crisE sigma) Rt
Ew E : CoPset
P : iProp sigma
⊢ 
  ∗H : P ∗ wsim fls flt Ist (Ew, E) grel Rs Rt RR ps pt iS iT
  ⊢∗
  ⊢wsim
  P ∗ WSIM -/
#guard_msgs in
example :
    iprop(P ∗ wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (Ew, E) grel
      Rs Rt RR ps pt (iS) (iT)) ⊢
    iprop(P ∗ wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (Ew, E) grel
      Rs Rt RR ps pt (iS) (iT)) := by
  iintro H
  trace_state
  iexact H

/-- trace: Γ : HRA
sigma : GRA
α : GAT.t
β : GATIntp.t (iProp sigma) α
τ : TypG.t
inst✝³ : subHG Γ sigma
inst✝² : invGS Γ sigma α
inst✝¹ : crisG Γ sigma α β τ
inst✝ : stateGS sigma
fls flt : GMap fname (Option (fbody sigma))
Ist : iProp sigma
grel : isim_rel sigma
Rs : Type rs
Rt : Type rt
RR : retr_type sigma Rs Rt
ps pt : Bool
iS : itree (crisE sigma) Rs
iT : itree (crisE sigma) Rt
Ew E : CoPset
P : iProp sigma
⊢ 
  ∗H : P -∗ wsim fls flt Ist (Ew, E) grel Rs Rt RR ps pt iS iT
  ⊢∗
  ⊢wsim
  P -∗ WSIM -/
#guard_msgs in
example :
    iprop(P -∗ wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (Ew, E) grel
      Rs Rt RR ps pt (iS) (iT)) ⊢
    iprop(P -∗ wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (Ew, E) grel
      Rs Rt RR ps pt (iS) (iT)) := by
  iintro H
  trace_state
  iexact H

end WSimDisplay

end CRIS
