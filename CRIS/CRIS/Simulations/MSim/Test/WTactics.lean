/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.WTactics

@[expose] public section

/-! # Branch tests for MSim world-invariant tactics -/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open itreeS
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

section Helpers

-- Pins `state_lookup_simpl`: Coq insert lookup branch.
example (st : GMap key (Option (Any.t.{1}))) (k : key) (v : Any.t.{1}) :
    PartialMap.get? (PartialMap.insert st k (some v)) k = some (some v) := by
  state_lookup_simpl st k Hnod

-- Pins `simpl_set`: Coq right-empty union branch.
example (E : CoPset) : E ∪ ∅ = E := by
  simpl_set

-- Pins `simpl_set`: Coq left-empty union branch.
example (E : CoPset) : ∅ ∪ E = E := by
  simpl_set

-- Pins `simpl_set`: Coq self-difference branch.
example (E : CoPset) : E \ E = ∅ := by
  simpl_set

end Helpers

section Smoke

universe rs rt u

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
variable (P : iProp sigma)
variable (ks : EventUnit.{1} → itree (crisE.{1} sigma) Rs)
variable (kt : EventUnit.{1} → itree (crisE.{1} sigma) Rt)

local notation "W" Ep:arg ps:arg pt:arg src:arg tgt:arg =>
  wsim (Γ := Γ) (α := α) (β := β) fls flt Ist Ep grel Rs Rt RR ps pt src tgt

local notation "E0" => ((∅, ∅) : CoPset × CoPset)
local notation "WINV0" =>
  winv (Γ := Γ) (α := α) (β := β) E0
local notation "WPS0" =>
  WP_space (Γ := Γ) (α := α) (β := β) (P := WINV0)
local notation "WPR0" =>
  WP_remainder (Γ := Γ) (α := α) (β := β) (P := WINV0)

-- Pins `_wstep_s`: Coq tau source branch.
example :
    W ((∅, ∅) : CoPset × CoPset) true pt iS iT ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt (Tau iS) iT := by
  iintro H
  wstep_s
  iexact H

-- Pins `wsteps_s`: recursive wrapper over the Coq tau source branch.
example :
    W ((∅, ∅) : CoPset × CoPset) true pt iS iT ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt (Tau (Tau iS)) iT := by
  iintro H
  wsteps_s
  iexact H

variable {X Y : Type 2}
variable (x : X) (y : Y)
variable (kS : X → itree (crisE.{1} sigma) Rs)
variable (kT : Y → itree (crisE.{1} sigma) Rt)

-- Pins `_wstep_s`: Coq source `Take (FSpec ...)` branch.
example (fsp : fspec.{1} sigma)
    (kFS : FSpec.{1} sigma (fspec_to_rel fsp) → itree (crisE.{1} sigma) Rs) :
    iprop(∀ (x : fsp.«meta»),
      W ((∅, ∅) : CoPset × CoPset) true pt
        (kFS (FSpec_mk (fsp.precond x) (fsp.postcond x)
          (fspec_to_rel_satisfy fsp x)))
        iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_take_src
        (X := FSpec.{1} sigma (fspec_to_rel fsp))
        (fun x => kFS x))
      iT := by
  iintro H
  wstep_s
  iapply H

-- Pins `_wstep_s`: Coq generic source `Take _` branch.
example :
    iprop(∀ (x : X), W ((∅, ∅) : CoPset × CoPset) true pt (kS x) iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_take_src (X := X) kS) iT := by
  iintro H
  wstep_s
  iapply H

-- Pins `_wstep_s`: Coq source `Assume ?P` WP sub-branch.
example :
    iprop(WPR0 -∗ W (WPS0, WPS0) true pt (ks PUnit.unit) iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_assume_src WINV0 ks)
      iT := by
  iintro H
  wstep_s
  iapply H

-- Pins `_wstep_s`: Coq source `Assume ?P` fallback branch.
example :
    iprop(P -∗ W ((∅, ∅) : CoPset × CoPset) true pt (ks PUnit.unit) iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_assume_src P ks) iT := by
  iintro H
  wstep_s
  iapply H

variable (a : GRAUR sigma)

-- Pins `_wstep_s`: Coq source `AssumeRes _` branch.
example :
    iprop(Own a -∗ W ((∅, ∅) : CoPset × CoPset) true pt (ks PUnit.unit) iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_assume_res_src a ks) iT := by
  iintro H
  wstep_s
  iapply H

-- Pins `_wstep_s`: Coq source pure `assume _` branch.
example :
    iprop(⌜True⌝ -∗ W ((∅, ∅) : CoPset × CoPset) true pt (ks PUnit.unit) iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (assume (E := crisE.{1} sigma) True ;;;
      ks PUnit.unit)
      iT := by
  iintro H
  wstep_s
  iapply H

variable (k : key) (v : Any.t.{1})
variable (kAnyS : Any.t.{1} → itree (crisE.{1} sigma) Rs)
variable (kAnyT : Any.t.{1} → itree (crisE.{1} sigma) Rt)

-- Pins `_wstep_s`: Coq source `SPut` branch.
example :
    iprop(∃ v0 : Any.t.{1}, (k ↦src v0) ∗ ((k ↦src v) -∗
      W ((∅, ∅) : CoPset × CoPset) true pt (ks PUnit.unit) iT)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_sput_src k v ks) iT := by
  iintro H
  wstep_s
  iexact H

-- Pins `_wstep_s`: Coq source `SGet` branch.
example :
    iprop(∃ v0 : Any.t.{1}, (k ↦src v0) ∗ ((k ↦src v0) -∗
      W ((∅, ∅) : CoPset × CoPset) true pt (kAnyS v0) iT)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_sget_src k kAnyS) iT := by
  iintro H
  wstep_s
  iexact H

-- Pins `_wstep_t`: Coq tau target branch.
example :
    W ((∅, ∅) : CoPset × CoPset) ps true iS iT ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt iS (Tau iT) := by
  iintro H
  wstep_t
  iexact H

-- Pins `wsteps_t`: recursive wrapper over the Coq tau target branch.
example :
    W ((∅, ∅) : CoPset × CoPset) ps true iS iT ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt iS (Tau (Tau iT)) := by
  iintro H
  wsteps_t
  iexact H

-- Pins `_wstep_t`: Coq target `Choose (FSpec ...)` branch.
example (fsp : fspec.{1} sigma)
    (kFT : FSpec.{1} sigma (fspec_to_rel fsp) → itree (crisE.{1} sigma) Rt) :
    iprop(∀ (x : fsp.«meta»),
      W ((∅, ∅) : CoPset × CoPset) ps true iS
        (kFT (FSpec_mk (fsp.precond x) (fsp.postcond x)
          (fspec_to_rel_satisfy fsp x)))) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS
      (msim_choose_tgt
        (X := FSpec.{1} sigma (fspec_to_rel fsp))
        (fun x => kFT x)) := by
  iintro H
  wstep_t
  iapply H

-- Pins `_wstep_t`: Coq generic target `Choose _` branch.
example :
    iprop(∀ (y : Y), W ((∅, ∅) : CoPset × CoPset) ps true iS (kT y)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS (msim_choose_tgt (X := Y) kT) := by
  iintro H
  wstep_t
  iapply H

-- Pins `_wstep_t`: Coq target `Guarantee ?P` WP sub-branch.
example :
    iprop(WPR0 -∗ W (WPS0, WPS0) ps true iS (kt PUnit.unit)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt iS
      (msim_guarantee_tgt WINV0 kt) := by
  iintro H
  wstep_t
  iapply H

-- Pins `_wstep_t`: Coq target `Guarantee ?P` fallback branch.
example :
    iprop(P -∗ W ((∅, ∅) : CoPset × CoPset) ps true iS (kt PUnit.unit)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS (msim_guarantee_tgt P kt) := by
  iintro H
  wstep_t
  iapply H

-- Pins `_wstep_t`: Coq target pure `guarantee _` branch.
example :
    iprop(⌜True⌝ -∗ W ((∅, ∅) : CoPset × CoPset) ps true iS (kt PUnit.unit)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt iS
      (guarantee (E := crisE.{1} sigma) True ;;;
      kt PUnit.unit) := by
  iintro H
  wstep_t
  iapply H

-- Pins `_wstep_t`: Coq target `SGet` branch.
example :
    iprop(∃ v0 : Any.t.{1}, (k ↦tgt v0) ∗ ((k ↦tgt v0) -∗
      W ((∅, ∅) : CoPset × CoPset) ps true iS (kAnyT v0))) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS (msim_sget_tgt k kAnyT) := by
  iintro H
  wstep_t
  iexact H

-- Pins `_wstep_t`: Coq target `SPut` branch.
example :
    iprop(∃ v0 : Any.t.{1}, (k ↦tgt v0) ∗ ((k ↦tgt v) -∗
      W ((∅, ∅) : CoPset × CoPset) ps true iS (kt PUnit.unit))) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS (msim_sput_tgt k v kt) := by
  iintro H
  wstep_t
  iexact H

variable (rS : Rs) (rT : Rt)

-- Pins `_wstep`: Coq synchronized `Ret` branch.
example :
    RR rS rT ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (Ret (E := crisE.{1} sigma) rS)
      (Ret (E := crisE.{1} sigma) rT) := by
  iintro H
  wstep
  iexact H

variable (fn : String)
variable {I O : Type 2} (argI : I)
variable (kIOS : O → itree (crisE.{1} sigma) Rs)
variable (kIOT : O → itree (crisE.{1} sigma) Rt)

-- Pins `_wstep`: Coq synchronized `IO` branch.
example :
    iprop(∀ (ret : O),
      W ((∅, ∅) : CoPset × CoPset) true true (kIOS ret) (kIOT ret)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_io_src (I := I) (O := O) (fn := fn) (varg := argI) kIOS)
      (msim_io_tgt (I := I) (O := O) (fn := fn) (varg := argI) kIOT) := by
  iintro H
  wstep as (ret)
  iapply H

variable (kNS : EventNat.{1} → itree (crisE.{1} sigma) Rs)
variable (kNT : EventNat.{1} → itree (crisE.{1} sigma) Rt)

-- Pins `_wstep`: Coq synchronized `GetTid` branch.
example :
    iprop(∀ (tid : EventNat.{1}),
      W ((∅, ∅) : CoPset × CoPset) true true (kNS tid) (kNT tid)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_gettid_src kNS) (msim_gettid_tgt kNT) := by
  iintro H
  wstep as (tid)
  iapply H

variable (arg : Any.t.{1})

-- Pins `_wstep`: Coq synchronized `Spawn` branch.
example :
    iprop(∀ (tid : EventNat.{1}),
      W ((∅, ∅) : CoPset × CoPset) true true (kNS tid) (kNT tid)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_spawn_src (fn := fn) (varg := arg) kNS)
      (msim_spawn_tgt (fn := fn) (varg := arg) kNT) := by
  iintro H
  wstep as (tid)
  iapply H

-- Pins `wspawn`: Coq wrapper around synchronized spawn.
example :
    iprop(∀ (tid : EventNat.{1}),
      W ((∅, ∅) : CoPset × CoPset) true true (kNS tid) (kNT tid)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_spawn_src (fn := fn) (varg := arg) kNS)
      (msim_spawn_tgt (fn := fn) (varg := arg) kNT) := by
  iintro H
  wspawn as (tid)
  iapply H

-- Pins `_wforce_s`: Coq source `Choose (FSpec ...)` branch.
example (fsp : fspec.{1} sigma)
    (kFS : FSpec.{1} sigma (fspec_to_rel fsp) → itree (crisE.{1} sigma) Rs)
    (x : fsp.«meta») :
    W ((∅, ∅) : CoPset × CoPset) true pt
      (kFS (FSpec_mk (fsp.precond x) (fsp.postcond x)
        (fspec_to_rel_satisfy fsp x))) iT ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_choose_src
        (X := FSpec.{1} sigma (fspec_to_rel fsp))
        (fun x => kFS x))
      iT := by
  iintro H
  wforce_s x
  iexact H

-- Pins `_wforce_s`: Coq generic source `Choose ?T` branch.
example :
    W ((∅, ∅) : CoPset × CoPset) true pt (kS x) iT ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_choose_src (X := X) kS) iT := by
  iintro H
  wforce_s x
  iexact H

-- Pins `_wforce_s`: Coq source `Guarantee ?P` WP sub-branch.
example :
    iprop(WPR0 ∗ W (∅ \ WPS0, ∅ \ WPS0) true pt (ks PUnit.unit) iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_guarantee_src WINV0 ks)
      iT := by
  iintro H
  wforce_s
  iexact H

-- Pins `_wforce_s`: Coq source `Guarantee ?P` fallback branch.
example :
    iprop(P ∗ W ((∅, ∅) : CoPset × CoPset) true pt (ks PUnit.unit) iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_guarantee_src P ks) iT := by
  iintro H
  wforce_s
  iexact H

variable {ZU : Type u} (oz : Option ZU) (z : ZU)
variable (kZU : ZU → itree (crisE.{1} sigma) Rs)

-- Pins `_wforce_s`: Coq source `unwrapN _` branch.
example :
    iprop(⌜oz = some z⌝ ∗
      W ((∅, ∅) : CoPset × CoPset) ps pt (kZU z) iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (z' <- unwrapN (E := crisE.{1} sigma) oz ;; kZU z') iT := by
  iintro H
  wforce_s z
  iexact H

-- Pins `_wforce_s`: Coq source pure `guarantee _` branch.
example :
    iprop(⌜True⌝ ∗ W ((∅, ∅) : CoPset × CoPset) true pt (ks PUnit.unit) iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (guarantee (E := crisE.{1} sigma) True ;;;
      ks PUnit.unit)
      iT := by
  iintro H
  wforce_s
  iexact H

-- Pins `_wforce_t`: Coq target `Take (FSpec ...)` branch.
example (fsp : fspec.{1} sigma)
    (kFT : FSpec.{1} sigma (fspec_to_rel fsp) → itree (crisE.{1} sigma) Rt)
    (x : fsp.«meta») :
    W ((∅, ∅) : CoPset × CoPset) ps true iS
      (kFT (FSpec_mk (fsp.precond x) (fsp.postcond x)
        (fspec_to_rel_satisfy fsp x))) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS
      (msim_take_tgt
        (X := FSpec.{1} sigma (fspec_to_rel fsp))
        (fun x => kFT x)) := by
  iintro H
  wforce_t x
  iexact H

-- Pins `_wforce_t`: Coq generic target `Take _` branch.
example :
    W ((∅, ∅) : CoPset × CoPset) ps true iS (kT y) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS (msim_take_tgt (X := Y) kT) := by
  iintro H
  wforce_t y
  iexact H

-- Pins `_wforce_t`: Coq target `Assume ?P` WP sub-branch.
example :
    iprop(WPR0 ∗ W (∅ \ WPS0, ∅ \ WPS0) ps true iS (kt PUnit.unit)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt iS
      (msim_assume_tgt WINV0 kt) := by
  iintro H
  wforce_t
  iexact H

-- Pins `_wforce_t`: Coq target `Assume ?P` fallback branch.
example :
    iprop(P ∗ W ((∅, ∅) : CoPset × CoPset) ps true iS (kt PUnit.unit)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS (msim_assume_tgt P kt) := by
  iintro H
  wforce_t
  iexact H

-- Pins `_wforce_t`: Coq target `AssumeRes _` branch.
example :
    iprop(Own a ∗ W ((∅, ∅) : CoPset × CoPset) ps true iS (kt PUnit.unit)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS (msim_assume_res_tgt a kt) := by
  iintro H
  wforce_t
  iexact H

-- Pins `_wforce_t`: Coq target pure `assume _` branch.
example :
    iprop(⌜True⌝ ∗ W ((∅, ∅) : CoPset × CoPset) ps true iS (kt PUnit.unit)) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt iS
      (assume (E := crisE.{1} sigma) True ;;;
      kt PUnit.unit) := by
  iintro H
  wforce_t
  iexact H

variable {Z : Type 1} (pre post : Z → iProp sigma) (z0 : Z)
variable (pp : iProp sigma → iProp sigma → Prop)

-- Pins `_wforce_t`: Coq target `RealUpdate (idx_to_rel ?P ?Q)` branch.
example :
    iprop(pre z0 ∗
      (post z0 -∗ W ((∅, ∅) : CoPset × CoPset) ps true iS (kt PUnit.unit))) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt iS
      (RealUpdate.{1} («Σ» := sigma) (idx_to_rel pre post) ;;;
      kt PUnit.unit) := by
  iintro H
  wforce_t z0
  iexact H

-- Pins `_wforce_t`: Coq target generic `RealUpdate _` branch.
example :
    iprop(∃ post' : iProp sigma, ⌜pp P post'⌝ ∗ P ∗
      (post' -∗ W ((∅, ∅) : CoPset × CoPset) ps true iS (kt PUnit.unit))) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt iS
      (RealUpdate.{1} («Σ» := sigma) pp ;;;
      kt PUnit.unit) := by
  iintro H
  wforce_t
  iexact H

-- Pins `wforces_s`: repeated source forcing wrapper.
example :
    W ((∅, ∅) : CoPset × CoPset) true pt (kS x) iT ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_choose_src (X := X) (fun _ => msim_choose_src (X := X) kS))
      iT := by
  iintro H
  wforce_s x
  wforce_s x
  iexact H

-- Pins `wforces_t`: repeated target forcing wrapper.
example :
    W ((∅, ∅) : CoPset × CoPset) ps true iS (kT y) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      iS
      (msim_take_tgt (X := Y) (fun _ => msim_take_tgt (X := Y) kT)) := by
  iintro H
  wforce_t y
  wforce_t y
  iexact H

-- Pins `wcall`: Coq call wrapper.
example (kCallS kCallT : Any.t.{1} → itree (crisE.{1} sigma) Rs)
    (kCallT' : Any.t.{1} → itree (crisE.{1} sigma) Rt) :
    iprop(Ist ∗
      (∀ ret, Ist -∗ W ((∅, ∅) : CoPset × CoPset) true true
        (kCallS ret) (kCallT' ret))) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_call_src (fn := fn) (varg := arg) kCallS)
      (msim_call_tgt (fn := fn) (varg := arg) kCallT') := by
  iintro H
  icases H with ⟨HIST, HCONT⟩
  wcall [HIST] as (ret) HIST
  ihave H := HCONT $$ %ret
  iapply H
  iexact HIST

-- Pins `wyield`: Coq yield wrapper.
example (tid : Nat) :
    iprop(Ist ∗ (Ist -∗ W ((∅, ∅) : CoPset × CoPset) true true
      (ks PUnit.unit) (kt PUnit.unit))) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (msim_yield_src (tid := tid) ks)
      (msim_yield_tgt (tid := tid) kt) := by
  iintro H
  icases H with ⟨HIST, HCONT⟩
  wyield [HIST] HIST
  iapply HCONT
  iexact HIST

-- Pins `wby_coind`: Coq coinduction wrapper.
example :
    iprop(winv (Γ := Γ) (α := α) (β := β) ((∅, ∅) : CoPset × CoPset) -∗
      grel Rs Rt RR false false iS iT) ⊢
    W ((∅, ∅) : CoPset × CoPset) true true iS iT := by
  iintro CIH
  wby_coind CIH

variable {Qs : Type rs} {Qt : Type rt}
variable (QQ : retr_type.{1,rs,rt} sigma Qs Qt)
variable (iSQ : itree (crisE.{1} sigma) Qs)
variable (iTQ : itree (crisE.{1} sigma) Qt)
variable (kSQ : Qs → itree (crisE.{1} sigma) Rs)
variable (kTQ : Qt → itree (crisE.{1} sigma) Rt)

-- Pins `wbind` with an explicit hypothesis list.
example :
    iprop(wsim (Γ := Γ) (α := α) (β := β) fls flt Ist
        ((∅, ∅) : CoPset × CoPset) grel Qs Qt QQ ps pt iSQ iTQ ∗
      (∀ rS0 rT0,
        QQ rS0 rT0 -∗
          W ((∅, ∅) : CoPset × CoPset) false false
            (kSQ rS0) (kTQ rT0))) ⊢
    W ((∅, ∅) : CoPset × CoPset) ps pt
      (x <- iSQ ;; kSQ x) (x <- iTQ ;; kTQ x) := by
  iintro H
  icases H with ⟨Hsim, Hcont⟩
  wbind QQ [Hsim] as (rS0 rT0) Hqq

/- The remaining wrapper forms are parser/quotation smoke coverage.  The
examples above exercise the branchful goal-shape dispatchers. -/
macro "wtactics_surface_syntax" : tactic =>
  `(tactic|
    (try wforces_s
     try wforces_t
     try winline_s
     try winline_t
     try wcall [] as (_) HIST
     try wyield [] HIST
     try wbind QQ as (_ _) Hqq
     try wIst HIST with []))

end Smoke

end CRIS
