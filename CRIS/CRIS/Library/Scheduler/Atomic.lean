/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.SchTactics
public import CRIS.IrisSystem.Atomic
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Scheduler atomic-update helpers

Lean port of the definition layer of `library/scheduler/Atomic.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ]

namespace Atomic

@[rocq_alias Atomic.fspec_winv]
instance fspec_winv (P : iProp «Σ») (E : CoPset) :
    «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E, E) ∗ P) :
        iProp «Σ») where
  space := E
  remainder := P
  iff := by
    isplit <;> iintro H <;> iexact H

end Atomic

@[rocq_alias atomic_fun]
def atomic_fun {X X2 : Type (g+2)}
    (P : Namespace → X → iProp «Σ»)
    (body : Namespace → X → itree (crisE.{g+1} «Σ») (Any.t.{g+1} × X2))
    (Q : Namespace → X → X2 → Any.t.{g+1} → iProp «Σ») :
    itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  nx <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») (Namespace × X)
    (coreE.Take (Namespace × X)) ;;
  let N := nx.1
  let x := nx.2
  trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
    (agE.Assume (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      ((↑N : CoPset), (↑N : CoPset)) ∗ P N x) : iProp «Σ»)) ;;;
  retx2 <- body N x ;;
  let ret := retx2.1
  let x2 := retx2.2
  trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
    (agE.Guarantee (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      ((↑N : CoPset), (↑N : CoPset)) ∗ Q N x x2 ret) : iProp «Σ»)) ;;;
  Ret (E := crisE.{g+1} «Σ») ret

attribute [irreducible] atomic_fun

syntax:20 "{{{" "∀∀" ident "," term "}}}" term
  "{{{" "∀∀" ident "," "RET" ident "," term "}}}" "@" ident : term
syntax:20 "{{{" term "}}}" term
  "{{{" "∀∀" ident "," "RET" ident "," term "}}}" "@" ident : term
syntax:20 "{{{" "∀∀" ident "," term "}}}" term
  "{{{" "RET" ident "," term "}}}" "@" ident : term
syntax:20 "{{{" "∀∀" ident "," term "}}}" term
  "{{{" "∀∀" ident "," term "}}}" "@" ident : term
syntax:20 "{{{" "∀∀" ident "," term "}}}" term
  "{{{" term "}}}" "@" ident : term
syntax:20 "{{{" term "}}}" term
  "{{{" "∀∀" ident "," term "}}}" "@" ident : term
syntax:20 "{{{" term "}}}" term
  "{{{" "RET" ident "," term "}}}" "@" ident : term
syntax:20 "{{{" term "}}}" term
  "{{{" term "}}}" "@" ident : term

macro_rules
  | `({{{ ∀∀ $x:ident, $P:term }}} $body:term
        {{{ ∀∀ $x2:ident, RET $ret:ident, $Q:term }}} @ $N:ident) =>
      `(atomic_fun
        (fun $N:ident $x:ident => $P)
        (fun $N:ident $x:ident => $body)
        (fun $N:ident $x:ident $x2:ident $ret:ident => $Q))
  | `({{{ $P:term }}} $body:term
        {{{ ∀∀ $x2:ident, RET $ret:ident, $Q:term }}} @ $N:ident) =>
      `(atomic_fun
        (fun $N:ident _ => $P)
        (fun $N:ident _ => $body)
        (fun $N:ident _ $x2:ident $ret:ident => $Q))
  | `({{{ ∀∀ $x:ident, $P:term }}} $body:term
        {{{ RET $ret:ident, $Q:term }}} @ $N:ident) =>
      `(atomic_fun
        (fun $N:ident $x:ident => $P)
        (fun $N:ident $x:ident => $body)
        (fun $N:ident $x:ident _ $ret:ident => $Q))
  | `({{{ ∀∀ $x:ident, $P:term }}} $body:term
        {{{ ∀∀ $x2:ident, $Q:term }}} @ $N:ident) =>
      `(atomic_fun
        (fun $N:ident $x:ident => $P)
        (fun $N:ident $x:ident => $body)
        (fun $N:ident $x:ident $x2:ident _ => $Q))
  | `({{{ ∀∀ $x:ident, $P:term }}} $body:term
        {{{ $Q:term }}} @ $N:ident) =>
      `(atomic_fun
        (fun $N:ident $x:ident => $P)
        (fun $N:ident $x:ident => $body)
        (fun $N:ident $x:ident _ _ => $Q))
  | `({{{ $P:term }}} $body:term {{{ ∀∀ $x2:ident, $Q:term }}} @ $N:ident) =>
      `(atomic_fun
        (fun $N:ident _ => $P)
        (fun $N:ident _ => $body)
        (fun $N:ident _ $x2:ident _ => $Q))
  | `({{{ $P:term }}} $body:term {{{ RET $ret:ident, $Q:term }}} @ $N:ident) =>
      `(atomic_fun
        (fun $N:ident _ => $P)
        (fun $N:ident _ => $body)
        (fun $N:ident _ _ $ret:ident => $Q))
  | `({{{ $P:term }}} $body:term {{{ $Q:term }}} @ $N:ident) =>
      `(atomic_fun
        (fun $N:ident _ => $P)
        (fun $N:ident _ => $body)
        (fun $N:ident _ _ _ => $Q))

@[rocq_alias atomic_try]
def atomic_try {X : Type (g+2)}
    (αP : X → iProp «Σ»)
    (αQ : X → Any.t.{g+1} → iProp «Σ») :
    itree (crisE.{g+1} «Σ») (EventUnit.{g+1} ⊕ (Any.t.{g+1} × X)) :=
  x2 <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X) ;;
  trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
    (agE.Assume (αP x2)) ;;;
  ret <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (EventUnit.{g+1} ⊕ Any.t.{g+1})
    (coreE.Choose (EventUnit.{g+1} ⊕ Any.t.{g+1})) ;;
  match ret with
  | Sum.inl _ =>
      trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
        (agE.Guarantee (αP x2)) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := EventUnit.{g+1} ⊕ (Any.t.{g+1} × X))
        (Sum.inl PUnit.unit)
  | Sum.inr ret =>
      trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
        (agE.Guarantee (αQ x2 ret)) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := EventUnit.{g+1} ⊕ (Any.t.{g+1} × X))
        (Sum.inr (ret, x2))

@[rocq_alias atomic_update_sem]
def atomic_update_sem {X2 : Type (g+2)} (N : Namespace)
    (αP : X2 → iProp «Σ») (αQ : X2 → Any.t.{g+1} → iProp «Σ») :
    itree (crisE.{g+1} «Σ») (Any.t.{g+1} × X2) :=
  yield_namespace_iter (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (some N)
    (fun _ : EventUnit.{g+1} => atomic_try (X := X2) αP αQ)
    PUnit.unit

syntax:20 "<<{" "∀∀" ident "," term "," "∃∃" ident "," term "}>>" "@" term : term
syntax:20 "<<{" "∀∀" ident "," term "," term "}>>" "@" term : term
syntax:20 "<<{" term "," "∃∃" ident "," term "}>>" "@" term : term
syntax:20 "<<{" term "," term "}>>" "@" term : term

macro_rules
  | `(<<{ ∀∀ $x:ident, $αP:term, ∃∃ $ret:ident, $αQ:term }>> @ $N:term) =>
      `(atomic_update_sem $N
        (fun $x:ident => $αP)
        (fun $x:ident $ret:ident => $αQ))
  | `(<<{ ∀∀ $x:ident, $αP:term, $αQ:term }>> @ $N:term) =>
      `(atomic_update_sem $N
        (fun $x:ident => $αP)
        (fun $x:ident _ => $αQ))
  | `(<<{ $αP:term, ∃∃ $ret:ident, $αQ:term }>> @ $N:term) =>
      `(atomic_update_sem $N
        (fun _ => $αP)
        (fun _ $ret:ident => $αQ))
  | `(<<{ $αP:term, $αQ:term }>> @ $N:term) =>
      `(atomic_update_sem $N
        (fun _ => $αP)
        (fun _ _ => $αQ))

@[rocq_alias unfold_atomic_update_sem]
theorem unfold_atomic_update_sem {X2 : Type (g+2)} (N : Namespace)
    (αP : X2 → iProp «Σ») (αQ : X2 → Any.t.{g+1} → iProp «Σ») :
    atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N αP αQ =
      Sch.yield_namespace (E := crisE.{g+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (some N) ;;;
      x2 <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X2
        (coreE.Take X2) ;;
      trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
        (agE.Assume (αP x2)) ;;;
      ret <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (EventUnit.{g+1} ⊕ Any.t.{g+1})
        (coreE.Choose (EventUnit.{g+1} ⊕ Any.t.{g+1})) ;;
      match ret with
      | Sum.inl _ =>
          trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
            (agE.Guarantee (αP x2)) ;;;
          Tau (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            N αP αQ)
      | Sum.inr ret =>
          trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
            (agE.Guarantee (αQ x2 ret)) ;;;
          Sch.yield_namespace (E := crisE.{g+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (some N) ;;;
          Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1} × X2) (ret, x2) := by
  conv_lhs =>
    unfold atomic_update_sem
  rw [unfold_yield_namespace_iter]
  unfold atomic_try
  simp only [itreeS.bind_bind]
  congr
  funext u
  cases u
  congr
  funext x2
  congr
  funext u
  cases u
  congr
  funext ret
  cases ret
  · rw [itreeS.bind_bind]
    simp only [itreeS.bind_ret_l]
    rfl
  · rw [itreeS.bind_bind]
    simp only [itreeS.bind_ret_l]

end


noncomputable section

universe u

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ]

private theorem msim_assume_src_eq_vis.{r}
    {R : Type r} (P : iProp «Σ»)
    (k : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R) :
    msim_assume_src P k =
      Vis (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
        EventUnit.{u+1} (agE.Assume P)) k := by
  unfold msim_assume_src itreeS.trigger ITree.trigger
  rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]

private theorem msim_guarantee_tgt_eq_vis.{r}
    {R : Type r} (P : iProp «Σ»)
    (k : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R) :
    msim_guarantee_tgt P k =
      Vis (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
        EventUnit.{u+1} (agE.Guarantee P)) k := by
  unfold msim_guarantee_tgt itreeS.trigger ITree.trigger
  rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]

private theorem bind_trigger_eq_msim_guarantee_tgt.{r}
    {R : Type r} (P : iProp «Σ»)
    (k : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R) :
    (x <- trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
      EventUnit.{u+1} (agE.Guarantee P) ;;
    k x) =
      msim_guarantee_tgt P k := by
  unfold msim_guarantee_tgt
  congr with x

local instance (priority := default + 25) wsimStepS_assume_src_WP_winv_sep.{rs, rt}
    [hstate : stateGS «Σ»]
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»} {Ep : CoPset × CoPset}
    {g : isim_rel.{u+1,rs,rt} «Σ»} {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t} {ps pt : Bool}
    {i_t : itree (crisE.{u+1} «Σ») R_t}
    (Ewp : CoPset) (P : iProp «Σ»)
    (k_s : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R_s) :
    WSimStepS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        (msim_assume_src
          (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (Ewp, Ewp) ∗ P) : iProp «Σ»)
          k_s)
        i_t)
      (iprop(P -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ep.1 ∪ Ewp, Ep.2 ∪ Ewp) g R_s R_t RR true pt
          (k_s PUnit.unit) i_t)) where
  proof := by
    exact wsim_assume_src_WP (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt)
      (P := iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (Ewp, Ewp) ∗ P))
      (i := Atomic.fspec_winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        P Ewp)
      k_s i_t

abbrev wsimForceS_guarantee_src_WP_winv_sep.{rs, rt}
    [hstate : stateGS «Σ»]
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»} {g : isim_rel.{u+1,rs,rt} «Σ»}
    {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t} {ps pt : Bool}
    {i_t : itree (crisE.{u+1} «Σ») R_t}
    (Ewp Ew E : CoPset) (HsubEw : Ewp ⊆ Ew) (HsubE : Ewp ⊆ E)
    (P : iProp «Σ»)
    (k_s : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R_s) :
    WSimForceS
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E) g
        R_s R_t RR ps pt
        (msim_guarantee_src
          (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (Ewp, Ewp) ∗ P) : iProp «Σ»)
          k_s)
        i_t)
      (iprop(P ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ew \ Ewp, E \ Ewp) g R_s R_t RR true pt
          (k_s PUnit.unit) i_t)) where
  proof := by
    exact wsim_guarantee_src_WP (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (g := g) (RR := RR) (ps := ps) (pt := pt)
      (P := iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (Ewp, Ewp) ∗ P))
      (i := Atomic.fspec_winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        P Ewp)
      k_s i_t Ew E HsubEw HsubE

abbrev wsimForceT_assume_tgt_WP_winv_sep.{rs, rt}
    [hstate : stateGS «Σ»]
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»} {g : isim_rel.{u+1,rs,rt} «Σ»}
    {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t} {ps pt : Bool}
    {i_s : itree (crisE.{u+1} «Σ») R_s}
    (Ewp Ew E : CoPset) (HsubEw : Ewp ⊆ Ew) (HsubE : Ewp ⊆ E)
    (P : iProp «Σ»)
    (k_t : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R_t) :
    WSimForceT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E) g
        R_s R_t RR ps pt i_s
        (msim_assume_tgt
          (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (Ewp, Ewp) ∗ P) : iProp «Σ»)
          k_t))
      (iprop(P ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ew \ Ewp, E \ Ewp) g R_s R_t RR ps true i_s
          (k_t PUnit.unit))) where
  proof := by
    exact wsim_assume_tgt_WP (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (g := g) (RR := RR) (ps := ps) (pt := pt)
      (P := iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (Ewp, Ewp) ∗ P))
      (i := Atomic.fspec_winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        P Ewp)
      i_s k_t Ew E HsubEw HsubE

local instance (priority := default + 25) wsimStepT_guarantee_tgt_WP_winv_sep.{rs, rt}
    [hstate : stateGS «Σ»]
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»} {Ep : CoPset × CoPset}
    {g : isim_rel.{u+1,rs,rt} «Σ»} {R_s : Type rs} {R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t} {ps pt : Bool}
    {i_s : itree (crisE.{u+1} «Σ») R_s}
    (Ewp : CoPset) (P : iProp «Σ»)
    (k_t : EventUnit.{u+1} → itree (crisE.{u+1} «Σ») R_t) :
    WSimStepT
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
        i_s
        (msim_guarantee_tgt
          (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (Ewp, Ewp) ∗ P) : iProp «Σ»)
          k_t))
      (iprop(P -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          (Ep.1 ∪ Ewp, Ep.2 ∪ Ewp) g R_s R_t RR ps true i_s
          (k_t PUnit.unit))) where
  proof := by
    exact wsim_guarantee_tgt_WP (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt)
      (P := iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (Ewp, Ewp) ∗ P))
      (i := Atomic.fspec_winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        P Ewp)
      i_s k_t

@[rocq_alias atomic_fun_src]
theorem atomic_fun_src.{rt} [hstate : stateGS «Σ»]
    {X X2 : Type (u+2)}
    (P : Namespace → X → iProp «Σ»)
    (body : Namespace → X → itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X2))
    (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (fls flt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (E1 E2 : CoPset)
    (g : isim_rel.{u+1,u+2,rt} «Σ») {R_t : Type rt}
    (RR : retr_type.{u+1,u+2,rt} «Σ» Any.t.{u+1} R_t)
    (ps pt : Bool)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (itt : itree (crisE.{u+1} «Σ») R_t) :
    ⊢@{iProp «Σ»} iprop(
      (∀ N x,
        P N x -∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist
          (E1 ∪ ↑N, E2 ∪ ↑N) g (Any.t.{u+1} × X2) R_t
          (fun rets rett =>
            iprop(o=> winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (E1 ∪ ↑N, E2 ∪ ↑N) ∗
                Q N x rets.2 rets.1 ∗ RR rets.1 rett))
          true pt
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s (body N x)))
          itt) -∗
      wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E1, E2) g
        Any.t.{u+1} R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P body Q)))
        itt) := by
  iintro SIM
  unfold atomic_fun
  cNormS
  split
  · cStepsS
    iintro %nx
    cNormS
    split
    · rw [← msim_assume_src_eq_vis]
      iapply (WSimStepS.proof (self :=
        wsimStepS_assume_src_WP_winv_sep
          (Ewp := (↑nx.1 : CoPset)) (P := P nx.1 nx.2) _))
      iintro ASM
      ihave SIM := SIM $$ %nx.1 %nx.2 ASM
      let QQ : retr_type.{u+1,u+2,rt} «Σ» (Any.t.{u+1} × X2) R_t :=
        fun rets rett =>
          iprop(o=> winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (E1 ∪ ↑nx.1, E2 ∪ ↑nx.1) ∗
              Q nx.1 nx.2 rets.2 rets.1 ∗ RR rets.1 rett)
      rw (occs := .pos [2]) [← itreeS.bind_ret_r itt]
      cNormS
      wbind QQ [SIM] as (retx2_s ret_t) Hret
      rcases retx2_s with ⟨ret_s, x2_s⟩
      ieval (dsimp [QQ]) in Hret
      icases Hret with ⟨Hupd, HQ, HRR⟩
      iapply wsim_own_upd
      iunfold own_bupd in Hupd
      iunfold own_bupd
      iintro O
      imod Hupd $$ O with ⟨O, W'⟩
      imodintro
      isplitl [O]
      · iexact O
      · iapply wsim_fold
        isplitl [W']
        · iexact W'
        · iapply (wsim_guarantee_src_WP (Γ := Γ) (α := α) (β := β)
            (fl_s := fls) (fl_t := flt) (Ist := Ist)
            (R_s := Any.t.{u+1}) (R_t := R_t) (g := g) (RR := RR)
            (ps := false) (pt := false)
            (P := iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              ((↑nx.1 : CoPset), (↑nx.1 : CoPset)) ∗
              Q nx.1 nx.2 x2_s ret_s))
            (i := Atomic.fspec_winv (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (P := Q nx.1 nx.2 x2_s ret_s)
              (↑nx.1 : CoPset))
            (Ew := E1 ∪ ↑nx.1) (E := E2 ∪ ↑nx.1)
            (HsubEw := Iris.Std.LawfulSet.union_subseteq_r)
            (HsubE := Iris.Std.LawfulSet.union_subseteq_r))
          iframe
          try cStep
          try iframe
    · cStepsS
      iintro %bad
      exact False.elim bad.down.down
  · cStepsS
    iintro %bad
    exact False.elim bad.down.down

@[rocq_alias atomic_fun_tgt]
theorem atomic_fun_tgt.{rs, rt} [hstate : stateGS «Σ»]
    {X X2 : Type (u+2)}
    (x_t : X) (N : Namespace)
    (P : Namespace → X → iProp «Σ»)
    (body : Namespace → X → itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X2))
    (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (fls flt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ») (E : CoPset)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
    (ps pt : Bool)
    (its : itree (crisE.{u+1} «Σ») R_s)
    (msk_t : emask.{u+1} «Σ») (sp_t : specmap.{u+1} «Σ»)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (Ht : ∀ T : Type (u+2),
      msk_t T (subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») T
        (coreE.Take T)) = true)
    (Ha : ∀ P : iProp «Σ»,
      msk_t EventUnit.{u+1}
        (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
          EventUnit.{u+1} (agE.Assume P)) = true)
    (HN : (↑N : CoPset) ⊆ E) :
    ⊢@{iProp «Σ»} iprop(
      P N x_t -∗
      wsim (Γ := Γ) (α := α) (β := β) fls flt Ist
        (E \ ↑N, E \ ↑N) g R_s R_t RR ps true
        its
        (retx2 <- SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (body N x_t)) ;;
          trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
            (agE.Guarantee (iprop(winv (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset)) ∗
              Q N x_t retx2.2 retx2.1) : iProp «Σ»)) ;;;
          ktr_t retx2.1) -∗
      wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g
        R_s R_t RR ps pt its
        (ret <- SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P body Q)) ;;
          ktr_t ret)) := by
  iintro HP Sim
  unfold atomic_fun
  cNormT
  rw [Ht]
  simp only [Bool.true_or, Bool.cond_true]
  cForceT (N, x_t)
  rw [Ha]
  simp only [Bool.true_or, Bool.cond_true]
  cStepsT
  iapply (WSimForceT.proof (self :=
    wsimForceT_assume_tgt_WP_winv_sep
      (Ewp := (↑N : CoPset)) (Ew := E) (E := E) HN HN
      (P := P N x_t) _))
  isplitl [HP]
  · iexact HP
  · cNormT
    simp only [itreeS.trigger, ITree.trigger]
    simp only [SRed.vis_agE, SRed.ret]
    simp only [SBRed.vis, SB.msk_default, subevent_ag_cris_eq, Bool.or_true,
      Bool.cond_true, SBRed.ret, itreeS.bind_ret_l, itreeS.bind_vis]
    iexact Sim

private theorem wsim_bind_src_ret.{rs, rt}
    [hstate : stateGS «Σ»]
    {fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»))}
    {Ist : iProp «Σ»} {Ep : CoPset × CoPset}
    {g : isim_rel.{u+1,rs,rt} «Σ»}
    {R_s : Type rs} {Q_t R_t : Type rt}
    {RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t} {ps pt : Bool}
    (QQ : retr_type.{u+1,rs,rt} «Σ» R_s Q_t)
    (i_s : itree (crisE.{u+1} «Σ») R_s)
    (i_t : itree (crisE.{u+1} «Σ») Q_t)
    (k_t : Q_t → itree (crisE.{u+1} «Σ») R_t) :
    iprop(
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
        R_s Q_t QQ ps pt i_s i_t ∗
      (∀ r_s r_t, QQ r_s r_t -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          ((∅, ∅) : CoPset × CoPset) g R_s R_t RR false false
          (Ret (E := crisE.{u+1} «Σ») r_s) (k_t r_t))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
      R_s R_t RR ps pt i_s (r_t <- i_t ;; k_t r_t) := by
  simpa only [itreeS.bind_ret_r] using
    (wsim_bind (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
      (R_s := R_s) (R_t := R_t) (Ep := Ep) (g := g) (RR := RR)
      (ps := ps) (pt := pt) QQ i_s i_t
      (fun r_s => Ret (E := crisE.{u+1} «Σ») r_s) k_t)

@[rocq_alias lais_triple_tgt_sem]
theorem lais_triple_tgt_sem.{rs} [hstate : stateGS «Σ»]
    {X X2 : Type (u+2)}
    (N : Namespace)
    (P : Namespace → X → iProp «Σ»)
    (body : Namespace → X → itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X2))
    (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (fls flt : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ») (E : CoPset)
    (g : isim_rel.{u+1,rs,u+2} «Σ») {R_s : Type rs}
    (RR : retr_type.{u+1,rs,u+2} «Σ» R_s Any.t.{u+1})
    (ps pt : Bool)
    (its : itree (crisE.{u+1} «Σ») R_s)
    (msk_t : emask.{u+1} «Σ») (sp_t : specmap.{u+1} «Σ»)
    (Ht : ∀ T : Type (u+2),
      msk_t T (subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») T
        (coreE.Take T)) = true)
    (Ha : ∀ P : iProp «Σ»,
      msk_t EventUnit.{u+1}
        (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
          EventUnit.{u+1} (agE.Assume P)) = true)
    (HN : (↑N : CoPset) ⊆ E) :
    ⊢@{iProp «Σ»} iprop(
      (∃ x_t, P N x_t ∗
        wsim (Γ := Γ) (α := α) (β := β) fls flt Ist
          (E \ ↑N, E \ ↑N) g R_s (Any.t.{u+1} × X2)
          (fun ret_s ret_t =>
            iprop(Q N x_t ret_t.2 ret_t.1 -∗ RR ret_s ret_t.1))
          ps true its
          (SB.sandbox msk_t
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (body N x_t)))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g
        R_s Any.t.{u+1} RR ps pt its
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P body Q)))) := by
  iintro H
  icases H with ⟨%x_t, HP, Sim⟩
  rw [← itreeS.bind_ret_r (SB.sandbox msk_t
    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
      (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P body Q)))]
  iapply (atomic_fun_tgt (Γ := Γ) (α := α) (β := β)
    (x_t := x_t) (N := N) (P := P) (body := body) (Q := Q)
    (fls := fls) (flt := flt) (Ist := Ist) (E := E)
    (g := g) (RR := RR) (ps := ps) (pt := pt)
    (its := its) (msk_t := msk_t) (sp_t := sp_t)
    (ktr_t := fun ret => Ret (E := crisE.{u+1} «Σ») ret)
    (Ht := Ht) (Ha := Ha) (HN := HN)) $$ HP
  let QQ : retr_type.{u+1,rs,u+2} «Σ» R_s (Any.t.{u+1} × X2) :=
    fun ret_s ret_t =>
      iprop(Q N x_t ret_t.2 ret_t.1 -∗ RR ret_s ret_t.1)
  iapply (wsim_bind_src_ret (Γ := Γ) (α := α) (β := β) QQ)
  isplitl [Sim]
  · iexact Sim
  · iintro %ret_src %ret_tgt HQ
    rcases ret_tgt with ⟨ret_t, x2_t⟩
    cStepsT
    iintro GRT
    icases GRT with ⟨WINV, GRT⟩
    ispecialize HQ $$ GRT
    cStep
    iframe

@[rocq_alias atomic_i_funsem]
theorem atomic_i_funsem.{rs, rt}
    [hstate : stateGS «Σ»] [hsch : schGS Γ «Σ» α]
    {X X2 : Type (u+2)}
    (P : Namespace → X → iProp «Σ»)
    (αP : Namespace → X → X2 → iProp «Σ»)
    (αQ : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (N : Namespace) (x_t : X)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool) (E : CoPset) (mtid stid : Nat)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) =
        fsp_some (fspec_to_rel
          (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E)))
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HN : (↑N : CoPset) ⊆ E) :
    ⊢@{iProp «Σ»} iprop(
      Ist ∗
      SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid ∗
      P N x_t ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (X_pub_s := EventUnit.{u+1}) (X_pub_t := X2)
          n (E \ (↑N : CoPset)) (E \ (↑N : CoPset)) ∅
          (fun _ : EventUnit.{u+1} => iprop(emp))
          (fun x2_t => αP N x_t x2_t)
          (fun x2_t ret => αQ N x_t x2_t ret)
          (fun _ _ => iprop(emp))
          (fun _ x2_t _ ret => iprop(
            Ist -∗
            SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              mtid stid -∗
            Q N x_t x2_t ret -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
              (E, E) g R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
              (ktr_t ret)))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        (E, E) g R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              P
              (fun N x => atomic_update_sem (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) N
                (fun x2 => αP N x x2)
                (fun x2 ret => αQ N x x2 ret))
              Q)) >>= ktr_t)) := by
  iintro H
  icases H with ⟨IST, hTid, HP, HAU⟩
  icases HAU with ⟨%n, hAU⟩
  iapply (atomic_fun_tgt (Γ := Γ) (α := α) (β := β)
    (x_t := x_t) (N := N) (P := P)
    (body := fun N x => atomic_update_sem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) N
      (fun x2 => αP N x x2)
      (fun x2 ret => αQ N x x2 ret))
    (Q := Q) (fls := fl_s) (flt := fl_t) (Ist := Ist) (E := E)
    (g := g) (RR := RR) (ps := ps) (pt := pt)
    (its := SB.sandbox msk_s
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
        (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
    (msk_t := msk_t) (sp_t := sp_t) (ktr_t := ktr_t)
    (Ht := fun T => Himg.1 T) (Ha := fun P => Himg.2.2.1 P) (HN := HN)) $$ HP
  iapply wsim_reset
  cCoind CIH g2 Hg2 with (n)
  istart
  iintro Hloop
  icases Hloop with ⟨⟨IST, hTid⟩, hAU⟩
  rw [unfold_atomic_update_sem]
  cNormT
  simp only [← itreeS.bind_trigger]
  iapply (wsim_yield_namespace_i_N (Γ := Γ) (α := α) (β := β) (τ := τ)
    E N mtid stid (g := g2) (RR := RR)
    (k_s := ktr_s)
    (k_t := fun _ : Unit =>
      SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (x2 <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X2
            (coreE.Take X2) ;;
          trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
            (agE.Assume (αP N x_t x2)) ;;;
          ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
            (EventUnit.{u+1} ⊕ Any.t.{u+1})
            (coreE.Choose (EventUnit.{u+1} ⊕ Any.t.{u+1})) ;;
          match ret with
          | Sum.inl _ =>
              trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Guarantee (αP N x_t x2)) ;;;
              Tau (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                N (fun x2 => αP N x_t x2)
                  (fun x2 ret => αQ N x_t x2 ret))
          | Sum.inr ret =>
              trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Guarantee (αQ N x_t x2 ret)) ;;;
              Sch.yield_namespace (E := crisE.{u+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (some N) ;;;
              Ret (ret, x2))) >>=
      fun retx2 =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) ((↑N : CoPset), (↑N : CoPset)) ∗
            Q N x_t retx2.2 retx2.1) : iProp «Σ»)) ;;;
        ktr_t retx2.1)
    msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN)
  isplitl [IST]
  · iexact IST
  · isplitl [hTid]
    · iexact hTid
    · iintro IST hTid
      rw [SRed.bind, SRed.core, SBRed.bind]
      let ev_take : crisE.{u+1} «Σ» X2 :=
        subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X2 (coreE.Take X2)
      have Hmsk_take :
          (msk_t X2 ev_take || SB.msk_default X2 ev_take) = true := by
        have Hmt : msk_t X2 ev_take = true := by
          simpa [ev_take] using Himg.1 X2
        simp [Hmt]
      letI : CMaskPass msk_t ev_take := ⟨Hmsk_take⟩
      ihave hAAcc := aupd_aacc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n (E \ (↑N : CoPset)) (E \ (↑N : CoPset)) ∅
        (fun _ : EventUnit.{u+1} => iprop(emp))
        (fun x2_t => αP N x_t x2_t)
        (fun x2_t ret => αQ N x_t x2_t ret)
        (fun _ _ => iprop(emp))
        (fun _ x2_t _ ret => iprop(
          Ist -∗
          SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            mtid stid -∗
          Q N x_t x2_t ret -∗
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
            (E, E) g R_s R_t RR true true
            (SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
            (ktr_t ret))) $$ hAU
      iunfold atomicAcc in hAAcc
      imod hAAcc with hAU
      ihave hAU := hAU $$ %PUnit.unit
      imod hAU $$ [$] with ⟨%x2_t, Pre, hAU⟩
      cForceT x2_t
      let ev_assume : crisE.{u+1} «Σ» EventUnit.{u+1} :=
        subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Assume (αP N x_t x2_t))
      have Hmsk_assume :
          (msk_t EventUnit.{u+1} ev_assume ||
            SB.msk_default EventUnit.{u+1} ev_assume) = true := by
        have Hmt : msk_t EventUnit.{u+1} ev_assume = true := by
          simpa [ev_assume] using Himg.2.2.1 (αP N x_t x2_t)
        simp [Hmt]
      letI : CMaskPass msk_t ev_assume := ⟨Hmsk_assume⟩
      have Hmsk_assume_direct :
          (msk_t EventUnit.{u+1}
                (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                  EventUnit.{u+1} (agE.Assume (αP N x_t x2_t))) ||
            SB.msk_default EventUnit.{u+1}
                (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                  EventUnit.{u+1} (agE.Assume (αP N x_t x2_t)))) = true := by
        simpa [ev_assume] using Hmsk_assume
      simp only [Himg.2.2.1]
      cForceT
      isplitl [Pre]
      · iexact Pre
      · cNormT
        iapply wsim_choose_tgt
        iintro %ret
        rcases ret with _ | ret
        · cNormT
          iapply wsim_guarantee_tgt
          iintro GRT
          rw [SRed.tau, SBRed.tau, itreeS.bind_tau]
          iapply wsim_tau_tgt
          ihave Habort := BI.and_elim_l $$ hAU
          imod Habort $$ GRT with ⟨_, hAU⟩
          iapply wsim_progress
          iintro WINV
          simp only [← itreeS.bind_trigger]
          iapply (CIH n)
          isplitl [IST hTid hAU]
          · isplitl [IST hTid]
            · isplitl [IST]
              · iexact IST
              · iexact hTid
            · iexact hAU
          · iexact WINV
        · cNormT
          iapply wsim_guarantee_tgt
          iintro GRT
          ihave Hcommit := BI.and_elim_r $$ hAU
          ihave Hcommit := Hcommit $$ %ret
          imod Hcommit $$ GRT with ⟨%_ret_s, _Hemp, Hpost⟩
          imod Hpost with Hpost
          cNormT
          simp only [← itreeS.bind_trigger]
          iapply (wsim_yield_namespace_i_N (Γ := Γ) (α := α) (β := β) (τ := τ)
            E N mtid stid (g := g2) (RR := RR)
            (k_s := ktr_s)
            (k_t := fun _ : Unit =>
              SB.sandbox msk_t
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                  (Ret (E := crisE.{u+1} «Σ») (ret, x2_t))) >>=
              fun retx2 =>
                trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                  EventUnit.{u+1}
                  (agE.Guarantee (iprop(winv (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset)) ∗
                    Q N x_t retx2.2 retx2.1) : iProp «Σ»)) ;;;
                ktr_t retx2.1)
            msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN)
          isplitl [IST]
          · iexact IST
          · isplitl [hTid]
            · iexact hTid
            · iintro IST1 hTid1
              cNormT
              rw [bind_trigger_eq_msim_guarantee_tgt]
              iapply (WSimStepT.proof (self :=
                wsimStepT_guarantee_tgt_WP_winv_sep
                  (Ewp := (↑N : CoPset)) (P := Q N x_t x2_t ret) _))
              iintro Hq
              have hMaskUnion : E \ (↑N : CoPset) ∪ (↑N : CoPset) = E := by
                set_solver
              rw [hMaskUnion]
              iapply (wsim_mono_knowledge (Γ := Γ) (α := α) (β := β)
                (g := g2) (g0 := g) (RR := RR)
                (i_s := SB.sandbox msk_s
                  (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                    (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
                (i_t := ktr_t ret))
              · intro Rs Rt RR ps pt i_s i_t
                iintro H
                imodintro
                iapply Hg2
                iexact H
              · ihave Hsim := Hpost $$ IST1
                ihave Hsim := Hsim $$ hTid1
                iapply Hsim
                iexact Hq

@[rocq_alias atomic_i_sem]
theorem atomic_i_sem.{rs, rt}
    [hstate : stateGS «Σ»] [hsch : schGS Γ «Σ» α]
    {X : Type (u+2)}
    (αP : X → iProp «Σ»)
    (αQ : X → Any.t.{u+1} → iProp «Σ»)
    (N : Namespace)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool) (E : CoPset) (mtid stid : Nat)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} × X → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) =
        fsp_some (fspec_to_rel
          (SchA.yield_spec (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E)))
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HN : (↑N : CoPset) ⊆ E) :
    ⊢@{iProp «Σ»} iprop(
      Ist ∗
      SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (X_pub_s := EventUnit.{u+1}) (X_pub_t := X)
          n (E \ (↑N : CoPset)) (E \ (↑N : CoPset)) ∅
          (fun _ : EventUnit.{u+1} => iprop(emp))
          αP αQ
          (fun _ _ => iprop(emp))
          (fun _ x2_t _ ret => iprop(
            Ist -∗
            SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              mtid stid -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
              (E \ (↑N : CoPset), E \ (↑N : CoPset)) g
              R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
              (ktr_t (ret, x2_t))))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        (E \ (↑N : CoPset), E \ (↑N : CoPset)) g
        R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              N αP αQ)) >>= ktr_t)) := by
  iintro H
  icases H with ⟨IST, hTid, HAU⟩
  icases HAU with ⟨%n, hAU⟩
  iapply wsim_reset
  cCoind CIH g2 Hg2 with (n)
  istart
  iintro Hloop
  icases Hloop with ⟨⟨IST, hTid⟩, hAU⟩
  rw [unfold_atomic_update_sem]
  cNormT
  simp only [← itreeS.bind_trigger]
  iapply (wsim_yield_namespace_i_N (Γ := Γ) (α := α) (β := β) (τ := τ)
    E N mtid stid (g := g2) (RR := RR)
    (k_s := ktr_s)
    (k_t := fun _ : Unit =>
      SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (x2 <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Take X) ;;
          trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
            (agE.Assume (αP x2)) ;;;
          ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
            (EventUnit.{u+1} ⊕ Any.t.{u+1})
            (coreE.Choose (EventUnit.{u+1} ⊕ Any.t.{u+1})) ;;
          match ret with
          | Sum.inl _ =>
              trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
                (agE.Guarantee (αP x2)) ;;;
              Tau (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                N αP αQ)
          | Sum.inr ret =>
              trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
                (agE.Guarantee (αQ x2 ret)) ;;;
              Sch.yield_namespace (E := crisE.{u+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (some N) ;;;
              Ret (ret, x2))) >>= ktr_t)
    msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN)
  isplitl [IST]
  · iexact IST
  · isplitl [hTid]
    · iexact hTid
    · iintro IST hTid
      rw [SRed.bind, SRed.core, SBRed.bind]
      let ev_take : crisE.{u+1} «Σ» X :=
        subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Take X)
      have Hmsk_take :
          (msk_t X ev_take || SB.msk_default X ev_take) = true := by
        have Hmt : msk_t X ev_take = true := by
          simpa [ev_take] using Himg.1 X
        simp [Hmt]
      letI : CMaskPass msk_t ev_take := ⟨Hmsk_take⟩
      ihave hAAcc := aupd_aacc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n (E \ (↑N : CoPset)) (E \ (↑N : CoPset)) ∅
        (fun _ : EventUnit.{u+1} => iprop(emp)) αP αQ
        (fun _ _ => iprop(emp))
        (fun _ x2_t _ ret => iprop(
          Ist -∗
          SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            mtid stid -∗
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
            (E \ (↑N : CoPset), E \ (↑N : CoPset)) g R_s R_t RR true true
            (SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
            (ktr_t (ret, x2_t)))) $$ hAU
      iunfold atomicAcc in hAAcc
      imod hAAcc with hAU
      ihave hAU := hAU $$ %PUnit.unit
      imod hAU $$ [$] with ⟨%x2_t, Pre, hAU⟩
      cForceT x2_t
      let ev_assume : crisE.{u+1} «Σ» EventUnit.{u+1} :=
        subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Assume (αP x2_t))
      have Hmsk_assume :
          (msk_t EventUnit.{u+1} ev_assume ||
            SB.msk_default EventUnit.{u+1} ev_assume) = true := by
        have Hmt : msk_t EventUnit.{u+1} ev_assume = true := by
          simpa [ev_assume] using Himg.2.2.1 (αP x2_t)
        simp [Hmt]
      letI : CMaskPass msk_t ev_assume := ⟨Hmsk_assume⟩
      have Hmsk_assume_direct :
          (msk_t EventUnit.{u+1}
                (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                  EventUnit.{u+1} (agE.Assume (αP x2_t))) ||
            SB.msk_default EventUnit.{u+1}
                (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                  EventUnit.{u+1} (agE.Assume (αP x2_t)))) = true := by
        simpa [ev_assume] using Hmsk_assume
      simp only [Himg.2.2.1]
      cForceT
      isplitl [Pre]
      · iexact Pre
      · cNormT
        iapply wsim_choose_tgt
        iintro %ret
        rcases ret with _ | ret
        · cNormT
          iapply wsim_guarantee_tgt
          iintro GRT
          rw [SRed.tau, SBRed.tau, itreeS.bind_tau]
          iapply wsim_tau_tgt
          ihave Habort := BI.and_elim_l $$ hAU
          imod Habort $$ GRT with ⟨_, hAU⟩
          iapply wsim_progress
          iintro WINV
          iapply (CIH n)
          isplitl [IST hTid hAU]
          · isplitl [IST hTid]
            · isplitl [IST]
              · iexact IST
              · iexact hTid
            · iexact hAU
          · iexact WINV
        · cNormT
          iapply wsim_guarantee_tgt
          iintro GRT
          ihave Hcommit := BI.and_elim_r $$ hAU
          ihave Hcommit := Hcommit $$ %ret
          imod Hcommit $$ GRT with ⟨%_ret_s, _Hemp, Hpost⟩
          imod Hpost with Hpost
          cNormT
          iapply (wsim_yield_namespace_i_N (Γ := Γ) (α := α) (β := β) (τ := τ)
            E N mtid stid (g := g2) (RR := RR)
            (k_s := ktr_s)
            (k_t := fun _ : Unit =>
              SB.sandbox msk_t
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                  (Ret (E := crisE.{u+1} «Σ») (ret, x2_t))) >>= ktr_t)
            msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN)
          isplitl [IST]
          · iexact IST
          · isplitl [hTid]
            · iexact hTid
            · iintro IST1 hTid1
              cNormT
              iapply (wsim_mono_knowledge (Γ := Γ) (α := α) (β := β)
                (g := g2) (g0 := g)
                (RR := RR) (i_s := SB.sandbox msk_s
                  (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                    (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
                (i_t := ktr_t (ret, x2_t)))
              · intro Rs Rt RR ps pt i_s i_t
                iintro H
                imodintro
                iapply Hg2
                iexact H
              · ihave Hsim := Hpost $$ IST1
                iapply Hsim
                iexact hTid1

@[rocq_alias atomic_N_funsem]
theorem atomic_N_funsem.{rs, rt}
    [hstate : stateGS «Σ»]
    {X X2 : Type (u+2)}
    (P : Namespace → X → iProp «Σ»)
    (αP : Namespace → X → X2 → iProp «Σ»)
    (αQ : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (N N_t : Namespace)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HN : (↑N_t : CoPset) ⊆ (↑N : CoPset)) :
    ⊢@{iProp «Σ»} iprop(
      Ist ∗
      (∃ x_t, P N_t x_t ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (X_pub_s := EventUnit.{u+1}) (X_pub_t := X2)
          n ((↑N : CoPset) \ (↑N_t : CoPset))
            ((↑N : CoPset) \ (↑N_t : CoPset)) ∅
          (fun _ : EventUnit.{u+1} => iprop(emp))
          (fun x2_t => αP N_t x_t x2_t)
          (fun x2_t ret => αQ N_t x_t x2_t ret)
          (fun _ _ => iprop(emp))
          (fun _ x2_t _ ret => iprop(
            Ist -∗
            Q N_t x_t x2_t ret -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
              ((↑N : CoPset), (↑N : CoPset)) g R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) (some N))) >>= ktr_s)
              (ktr_t ret))))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        ((↑N : CoPset), (↑N : CoPset)) g R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) (some N))) >>= ktr_s)
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              P
              (fun N x => atomic_update_sem (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) N
                (fun x2 => αP N x x2)
                (fun x2 ret => αQ N x x2 ret))
              Q)) >>= ktr_t)) := by
  iintro H
  icases H with ⟨IST, %x_t, HP, HAU⟩
  icases HAU with ⟨%n, hAU⟩
  iapply (atomic_fun_tgt (Γ := Γ) (α := α) (β := β)
    (x_t := x_t) (N := N_t) (P := P)
    (body := fun N x => atomic_update_sem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) N
      (fun x2 => αP N x x2)
      (fun x2 ret => αQ N x x2 ret))
    (Q := Q) (fls := fl_s) (flt := fl_t) (Ist := Ist) (E := (↑N : CoPset))
    (g := g) (RR := RR) (ps := ps) (pt := pt)
    (its := SB.sandbox msk_s
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
        (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
          (α := α) (β := β) (some N))) >>= ktr_s)
    (msk_t := msk_t) (sp_t := sp_t) (ktr_t := ktr_t)
    (Ht := fun T => Himg.1 T) (Ha := fun P => Himg.2.2.1 P) (HN := HN)) $$ HP
  iapply wsim_reset
  cCoind CIH g2 Hg2 with (n)
  istart
  iintro Hloop
  icases Hloop with ⟨IST, hAU⟩
  rw [unfold_atomic_update_sem]
  cNormT
  simp only [← itreeS.bind_trigger]
  iapply (wsim_yield_namespace_N_N (Γ := Γ) (α := α) (β := β)
    N N_t ((↑N : CoPset) \ (↑N_t : CoPset)) (g := g2) (RR := RR)
    (k_s := ktr_s)
    (k_t := fun _ : Unit =>
      SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (x2 <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X2
            (coreE.Take X2) ;;
          trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
            (agE.Assume (αP N_t x_t x2)) ;;;
          ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
            (EventUnit.{u+1} ⊕ Any.t.{u+1})
            (coreE.Choose (EventUnit.{u+1} ⊕ Any.t.{u+1})) ;;
          match ret with
          | Sum.inl _ =>
              trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
                (agE.Guarantee (αP N_t x_t x2)) ;;;
              Tau (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                N_t (fun x2 => αP N_t x_t x2)
                  (fun x2 ret => αQ N_t x_t x2 ret))
          | Sum.inr ret =>
              trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
                (agE.Guarantee (αQ N_t x_t x2 ret)) ;;;
              Sch.yield_namespace (E := crisE.{u+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (some N_t) ;;;
              Ret (ret, x2))) >>=
      fun retx2 =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) ((↑N_t : CoPset), (↑N_t : CoPset)) ∗
            Q N_t x_t retx2.2 retx2.1) : iProp «Σ»)) ;;;
        ktr_t retx2.1)
    msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN rfl)
  isplitl [IST]
  · iexact IST
  · iintro IST
    rw [SRed.bind, SRed.core, SBRed.bind]
    let ev_take : crisE.{u+1} «Σ» X2 :=
      subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X2 (coreE.Take X2)
    have Hmsk_take :
        (msk_t X2 ev_take || SB.msk_default X2 ev_take) = true := by
      have Hmt : msk_t X2 ev_take = true := by
        simpa [ev_take] using Himg.1 X2
      simp [Hmt]
    letI : CMaskPass msk_t ev_take := ⟨Hmsk_take⟩
    ihave hAAcc := aupd_aacc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n ((↑N : CoPset) \ (↑N_t : CoPset))
        ((↑N : CoPset) \ (↑N_t : CoPset)) ∅
      (fun _ : EventUnit.{u+1} => iprop(emp))
      (fun x2_t => αP N_t x_t x2_t)
      (fun x2_t ret => αQ N_t x_t x2_t ret)
      (fun _ _ => iprop(emp))
      (fun _ x2_t _ ret => iprop(
        Ist -∗
        Q N_t x_t x2_t ret -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          ((↑N : CoPset), (↑N : CoPset)) g R_s R_t RR true true
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) (some N))) >>= ktr_s)
          (ktr_t ret))) $$ hAU
    iunfold atomicAcc in hAAcc
    imod hAAcc with hAU
    ihave hAU := hAU $$ %PUnit.unit
    imod hAU $$ [$] with ⟨%x2_t, Pre, hAU⟩
    cForceT x2_t
    let ev_assume : crisE.{u+1} «Σ» EventUnit.{u+1} :=
      subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.Assume (αP N_t x_t x2_t))
    have Hmsk_assume :
        (msk_t EventUnit.{u+1} ev_assume ||
          SB.msk_default EventUnit.{u+1} ev_assume) = true := by
      have Hmt : msk_t EventUnit.{u+1} ev_assume = true := by
        simpa [ev_assume] using Himg.2.2.1 (αP N_t x_t x2_t)
      simp [Hmt]
    letI : CMaskPass msk_t ev_assume := ⟨Hmsk_assume⟩
    have Hmsk_assume_direct :
        (msk_t EventUnit.{u+1}
              (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Assume (αP N_t x_t x2_t))) ||
          SB.msk_default EventUnit.{u+1}
              (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Assume (αP N_t x_t x2_t)))) = true := by
      simpa [ev_assume] using Hmsk_assume
    simp only [Himg.2.2.1]
    cForceT
    isplitl [Pre]
    · iexact Pre
    · cNormT
      iapply wsim_choose_tgt
      iintro %ret
      rcases ret with _ | ret
      · cNormT
        iapply wsim_guarantee_tgt
        iintro GRT
        rw [SRed.tau, SBRed.tau, itreeS.bind_tau]
        iapply wsim_tau_tgt
        ihave Habort := BI.and_elim_l $$ hAU
        imod Habort $$ GRT with ⟨_, hAU⟩
        iapply wsim_progress
        iintro WINV
        simp only [← itreeS.bind_trigger]
        iapply (CIH n)
        isplitl [IST hAU]
        · isplitl [IST]
          · iexact IST
          · iexact hAU
        · iexact WINV
      · cNormT
        iapply wsim_guarantee_tgt
        iintro GRT
        ihave Hcommit := BI.and_elim_r $$ hAU
        ihave Hcommit := Hcommit $$ %ret
        imod Hcommit $$ GRT with ⟨%_ret_s, _Hemp, Hpost⟩
        imod Hpost with Hpost
        cNormT
        simp only [← itreeS.bind_trigger]
        iapply (wsim_yield_namespace_N_N (Γ := Γ) (α := α) (β := β)
          N N_t ((↑N : CoPset) \ (↑N_t : CoPset))
          (g := g2) (RR := RR)
          (k_s := ktr_s)
          (k_t := fun _ : Unit =>
            SB.sandbox msk_t
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                (Ret (E := crisE.{u+1} «Σ») (ret, x2_t))) >>=
            fun retx2 =>
              trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1}
                (agE.Guarantee (iprop(winv (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) ((↑N_t : CoPset), (↑N_t : CoPset)) ∗
                  Q N_t x_t retx2.2 retx2.1) : iProp «Σ»)) ;;;
              ktr_t retx2.1)
          msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN rfl)
        isplitl [IST]
        · iexact IST
        · iintro IST1
          cNormT
          rw [bind_trigger_eq_msim_guarantee_tgt]
          iapply (WSimStepT.proof (self :=
            wsimStepT_guarantee_tgt_WP_winv_sep
              (Ewp := (↑N_t : CoPset)) (P := Q N_t x_t x2_t ret) _))
          iintro Hq
          have hMaskUnion :
              (↑N : CoPset) \ (↑N_t : CoPset) ∪ (↑N_t : CoPset) =
                (↑N : CoPset) := by
            set_solver
          rw [hMaskUnion]
          iapply (wsim_mono_knowledge (Γ := Γ) (α := α) (β := β)
            (g := g2) (g0 := g)
            (RR := RR) (i_s := SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) (some N))) >>= ktr_s)
            (i_t := ktr_t ret))
          · intro Rs Rt RR ps pt i_s i_t
            iintro H
            imodintro
            iapply Hg2
            iexact H
          · ihave Hsim := Hpost $$ IST1
            iapply Hsim
            iexact Hq

@[rocq_alias atomic_N_sem]
theorem atomic_N_sem.{rs, rt}
    [hstate : stateGS «Σ»]
    {X : Type (u+2)}
    (αP : X → iProp «Σ»)
    (αQ : X → Any.t.{u+1} → iProp «Σ»)
    (N N_s : Namespace)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} × X → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HN : (↑N : CoPset) ⊆ (↑N_s : CoPset)) :
    ⊢@{iProp «Σ»} iprop(
      Ist ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (X_pub_s := EventUnit.{u+1}) (X_pub_t := X)
          n ((↑N_s : CoPset) \ (↑N : CoPset))
            ((↑N_s : CoPset) \ (↑N : CoPset)) ∅
          (fun _ : EventUnit.{u+1} => iprop(emp))
          αP αQ
          (fun _ _ => iprop(emp))
          (fun _ x2_t _ ret => iprop(
            Ist -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
              ((↑N_s : CoPset) \ (↑N : CoPset),
                (↑N_s : CoPset) \ (↑N : CoPset))
              g R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) (some N_s))) >>= ktr_s)
              (ktr_t (ret, x2_t))))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        ((↑N_s : CoPset) \ (↑N : CoPset),
          (↑N_s : CoPset) \ (↑N : CoPset))
        g R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) (some N_s))) >>= ktr_s)
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              N αP αQ)) >>= ktr_t)) := by
  iintro H
  icases H with ⟨IST, HAU⟩
  icases HAU with ⟨%n, hAU⟩
  iapply wsim_reset
  cCoind CIH g2 Hg2 with (n)
  istart
  iintro Hloop
  icases Hloop with ⟨IST, hAU⟩
  rw [unfold_atomic_update_sem]
  cNormT
  simp only [← itreeS.bind_trigger]
  iapply (wsim_yield_namespace_N_N (Γ := Γ) (α := α) (β := β)
    N_s N ((↑N_s : CoPset) \ (↑N : CoPset)) (g := g2) (RR := RR)
    (k_s := ktr_s)
    (k_t := fun _ : Unit =>
      SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (x2 <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
            (coreE.Take X) ;;
          trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
            (agE.Assume (αP x2)) ;;;
          ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
            (EventUnit.{u+1} ⊕ Any.t.{u+1})
            (coreE.Choose (EventUnit.{u+1} ⊕ Any.t.{u+1})) ;;
          match ret with
          | Sum.inl _ =>
              trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
                (agE.Guarantee (αP x2)) ;;;
              Tau (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                N αP αQ)
          | Sum.inr ret =>
              trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
                (agE.Guarantee (αQ x2 ret)) ;;;
              Sch.yield_namespace (E := crisE.{u+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (some N) ;;;
              Ret (ret, x2))) >>= ktr_t)
    msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN rfl)
  isplitl [IST]
  · iexact IST
  · iintro IST
    rw [SRed.bind, SRed.core, SBRed.bind]
    let ev_take : crisE.{u+1} «Σ» X :=
      subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Take X)
    have Hmsk_take :
        (msk_t X ev_take || SB.msk_default X ev_take) = true := by
      have Hmt : msk_t X ev_take = true := by
        simpa [ev_take] using Himg.1 X
      simp [Hmt]
    letI : CMaskPass msk_t ev_take := ⟨Hmsk_take⟩
    ihave hAAcc := aupd_aacc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n ((↑N_s : CoPset) \ (↑N : CoPset))
        ((↑N_s : CoPset) \ (↑N : CoPset)) ∅
      (fun _ : EventUnit.{u+1} => iprop(emp)) αP αQ
      (fun _ _ => iprop(emp))
      (fun _ x2_t _ ret => iprop(
        Ist -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          ((↑N_s : CoPset) \ (↑N : CoPset),
            (↑N_s : CoPset) \ (↑N : CoPset))
          g R_s R_t RR true true
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) (some N_s))) >>= ktr_s)
          (ktr_t (ret, x2_t)))) $$ hAU
    iunfold atomicAcc in hAAcc
    imod hAAcc with hAU
    ihave hAU := hAU $$ %PUnit.unit
    imod hAU $$ [$] with ⟨%x2_t, Pre, hAU⟩
    cForceT x2_t
    let ev_assume : crisE.{u+1} «Σ» EventUnit.{u+1} :=
      subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.Assume (αP x2_t))
    have Hmsk_assume :
        (msk_t EventUnit.{u+1} ev_assume ||
          SB.msk_default EventUnit.{u+1} ev_assume) = true := by
      have Hmt : msk_t EventUnit.{u+1} ev_assume = true := by
        simpa [ev_assume] using Himg.2.2.1 (αP x2_t)
      simp [Hmt]
    letI : CMaskPass msk_t ev_assume := ⟨Hmsk_assume⟩
    have Hmsk_assume_direct :
        (msk_t EventUnit.{u+1}
              (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Assume (αP x2_t))) ||
          SB.msk_default EventUnit.{u+1}
              (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                EventUnit.{u+1} (agE.Assume (αP x2_t)))) = true := by
      simpa [ev_assume] using Hmsk_assume
    simp only [Himg.2.2.1]
    cForceT
    isplitl [Pre]
    · iexact Pre
    · cNormT
      iapply wsim_choose_tgt
      iintro %ret
      rcases ret with _ | ret
      · cNormT
        iapply wsim_guarantee_tgt
        iintro GRT
        rw [SRed.tau, SBRed.tau, itreeS.bind_tau]
        iapply wsim_tau_tgt
        ihave Habort := BI.and_elim_l $$ hAU
        imod Habort $$ GRT with ⟨_, hAU⟩
        iapply wsim_progress
        iintro WINV
        iapply (CIH n)
        isplitl [IST hAU]
        · isplitl [IST]
          · iexact IST
          · iexact hAU
        · iexact WINV
      · cNormT
        iapply wsim_guarantee_tgt
        iintro GRT
        ihave Hcommit := BI.and_elim_r $$ hAU
        ihave Hcommit := Hcommit $$ %ret
        imod Hcommit $$ GRT with ⟨%_ret_s, _Hemp, Hpost⟩
        imod Hpost with Hpost
        cNormT
        iapply (wsim_yield_namespace_N_N (Γ := Γ) (α := α) (β := β)
          N_s N ((↑N_s : CoPset) \ (↑N : CoPset))
          (g := g2) (RR := RR)
          (k_s := ktr_s)
          (k_t := fun _ : Unit =>
            SB.sandbox msk_t
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                (Ret (E := crisE.{u+1} «Σ») (ret, x2_t))) >>= ktr_t)
          msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN rfl)
        isplitl [IST]
        · iexact IST
        · iintro IST1
          cNormT
          iapply (wsim_mono_knowledge (Γ := Γ) (α := α) (β := β)
            (g := g2) (g0 := g)
            (RR := RR) (i_s := SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) (some N_s))) >>= ktr_s)
            (i_t := ktr_t (ret, x2_t)))
          · intro Rs Rt RR ps pt i_s i_t
            iintro H
            imodintro
            iapply Hg2
            iexact H
          · ihave Hsim := Hpost $$ IST1
            iexact Hsim

private theorem inv_elim_no_close [BI PROP] {X : Type} {p : Bool}
    (Pinv : PROP) {Pin : PROP} {Pout : X → PROP} {Q : PROP} {Q' : X → PROP}
    {φ : Prop} [h : ElimInv φ X Pinv Pin Pout false none Q Q'] (hφ : φ)
    {e : PROP} (hin : (emp : PROP) ⊢ Pin) (hbody : ∀ x, e ∗ Pout x ⊢ Q' x) :
    e ∗ □?p Pinv ⊢ Q := by
  refine .trans (sep_mono_right intuitionisticallyIf_elim) ?_
  refine .trans sep_comm.mp <| .trans (sep_mono_right ?_) (h.elim_inv hφ)
  refine .trans emp_sep.mpr <| sep_mono hin <| forall_intro fun x => wand_intro ?_
  exact .trans (sep_mono_right sep_emp.mp) (hbody x)

@[rocq_alias atomic_N_inv_sem]
theorem atomic_N_inv_sem.{rs, rt}
    [hstate : stateGS «Σ»]
    {X : Type (u+2)} {n : level}
    (I : GTerm.t α n)
    (αP αQ : X → iProp «Σ»)
    (N N_s N_inv : Namespace)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} × X → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HN : (↑N : CoPset) ⊆ (↑N_s : CoPset))
    (HNinv : (↑N_inv : CoPset) ⊆ (↑N_s : CoPset) \ (↑N : CoPset)) :
    ⊢@{iProp «Σ»} iprop(
      inv «Σ» α (Γ := Γ) (n := n) N_inv I ∗
      Ist ∗
      (∃ x_t, αP x_t ∗
        (∀ ret,
          αQ x_t -∗
          Ist -∗
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
            ((↑N_s : CoPset) \ (↑N : CoPset),
              (↑N_s : CoPset) \ (↑N : CoPset))
            g R_s R_t RR true true
            (SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) (some N_s))) >>= ktr_s)
            (ktr_t (ret, x_t)))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        ((↑N_s : CoPset) \ (↑N : CoPset),
          (↑N_s : CoPset) \ (↑N : CoPset))
        g R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) (some N_s))) >>= ktr_s)
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              N
              (fun x => iprop(GTermSem.t (β := β) n I ∗ αP x))
              (fun x _ => iprop(GTermSem.t (β := β) n I ∗ αQ x)))) >>= ktr_t)) := by
  iintro H
  icases H with ⟨#Hinv, IST, %x_t, HP, Hcont⟩
  let P2 : iProp «Σ» := iprop(αP x_t ∗
    (∀ ret,
      αQ x_t -∗
      Ist -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        ((↑N_s : CoPset) \ (↑N : CoPset),
          (↑N_s : CoPset) \ (↑N : CoPset))
        g R_s R_t RR true true
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) (some N_s))) >>= ktr_s)
        (ktr_t (ret, x_t))))
  have hAAcc :
      iprop(inv «Σ» α (Γ := Γ) (n := n) N_inv I ∧ P2) ⊢
      atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (n + 1) ((↑N_s : CoPset) \ (↑N : CoPset))
        ((↑N_s : CoPset) \ (↑N : CoPset)) ∅
        (fun _ : EventUnit.{u+1} => iprop(emp))
        (fun x => iprop(GTermSem.t (β := β) n I ∗ αP x))
        P2
        (fun x _ => iprop(GTermSem.t (β := β) n I ∗ αQ x))
        (fun _ _ => iprop(emp))
        (fun _ x_t _ ret => iprop(
          Ist -∗
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
            ((↑N_s : CoPset) \ (↑N : CoPset),
              (↑N_s : CoPset) \ (↑N : CoPset))
            g R_s R_t RR true true
            (SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) (some N_s))) >>= ktr_s)
            (ktr_t (ret, x_t)))) := by
    iintro H
    icases H with ⟨#Hinv, HP2⟩
    iapply (inv_elim_no_close
              (PROP := iProp «Σ») (X := Unit) (p := false)
      (Pinv := inv «Σ» α (Γ := Γ) (n := n) N_inv I)
      (Pout := fun _ : Unit => (GTermSem.t (β := β) n I : iProp «Σ»))
      (e := P2)
      (Q := atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (n + 1) ((↑N_s : CoPset) \ (↑N : CoPset))
        ((↑N_s : CoPset) \ (↑N : CoPset)) ∅
        (fun _ : EventUnit.{u+1} => iprop(emp))
        (fun x => iprop(GTermSem.t (β := β) n I ∗ αP x))
        P2
        (fun x _ => iprop(GTermSem.t (β := β) n I ∗ αQ x))
        (fun _ _ => iprop(emp))
        (fun _ x_t _ ret => iprop(
          Ist -∗
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
            ((↑N_s : CoPset) \ (↑N : CoPset),
              (↑N_s : CoPset) \ (↑N : CoPset))
            g R_s R_t RR true true
            (SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                  (α := α) (β := β) (some N_s))) >>= ktr_s)
            (ktr_t (ret, x_t)))))
      (Q' := fun _ : Unit =>
        atomicAcc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (n + 1) ((↑N_s : CoPset) \ (↑N : CoPset))
          (((↑N_s : CoPset) \ (↑N : CoPset)) \ (↑N_inv : CoPset)) ∅
          (fun _ : EventUnit.{u+1} => iprop(emp))
          (fun x => iprop(GTermSem.t (β := β) n I ∗ αP x))
          (iprop(GTermSem.t (β := β) n I ∗ (emp -∗ P2)) : iProp «Σ»)
          (fun x _ => iprop(GTermSem.t (β := β) n I ∗ αQ x))
          (fun _ _ => iprop(emp))
          (fun _ x_t _ ret => iprop(GTermSem.t (β := β) n I ∗
            (emp -∗ Ist -∗
              wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
                ((↑N_s : CoPset) \ (↑N : CoPset),
                  (↑N_s : CoPset) \ (↑N : CoPset))
                g R_s R_t RR true true
                (SB.sandbox msk_s
                  (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                    (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                      (α := α) (β := β) (some N_s))) >>= ktr_s)
                (ktr_t (ret, x_t))))))
      (φ := ((n < n + 1 ∧
          (↑N_inv : CoPset) ⊆ ((↑N_s : CoPset) \ (↑N : CoPset)) ∧
          ((↑N_s : CoPset) \ (↑N : CoPset)) ⊆
            ((↑N_s : CoPset) \ (↑N : CoPset))) ∧ True))
      (by
        exact ⟨⟨Nat.lt_succ_self n, HNinv, Iris.Std.LawfulSet.subset_refl⟩, trivial⟩)
      (hin := BIBase.Entails.rfl)
      (hbody := by
        intro u0
        cases u0
        iintro H
        icases H with ⟨HP2, HI⟩
        icases HP2 with ⟨HP, Hcont⟩
        iapply (aacc_intro (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (n := n + 1) (Ew := (↑N_s : CoPset) \ (↑N : CoPset))
          (Eo := ((↑N_s : CoPset) \ (↑N : CoPset)) \ (↑N_inv : CoPset))
          (Ei := ∅)
          (αP_s := fun _ : EventUnit.{u+1} => iprop(emp))
          (αP_t := fun x => iprop(GTermSem.t (β := β) n I ∗ αP x))
          (P := (iprop(GTermSem.t (β := β) n I ∗ (emp -∗ P2)) : iProp «Σ»))
          (αQ_t := fun x _ => iprop(GTermSem.t (β := β) n I ∗ αQ x))
          (αQ_s := fun _ _ => iprop(emp))
          (Q := fun _ x_t _ ret => iprop(GTermSem.t (β := β) n I ∗
            (emp -∗ Ist -∗
              wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
                ((↑N_s : CoPset) \ (↑N : CoPset),
                  (↑N_s : CoPset) \ (↑N : CoPset))
                g R_s R_t RR true true
                (SB.sandbox msk_s
                  (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                    (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                      (α := α) (β := β) (some N_s))) >>= ktr_s)
                (ktr_t (ret, x_t)))))
          (HSub := by set_solver))
        iintro %_ _Hemp
        iapply own_bupd_intro
        iexists x_t
        isplitl [HI HP]
        · isplitl [HI]
          · iexact HI
          · iexact HP
        · isplit
          · iintro Hpre
            icases Hpre with ⟨HI, HP⟩
            iapply (uPred_fupd_intro (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (n + 1) ((↑N_s : CoPset) \ (↑N : CoPset))
              (((↑N_s : CoPset) \ (↑N : CoPset)) \ (↑N_inv : CoPset))
              (iprop(emp ∗ GTermSem.t (β := β) n I ∗ (emp -∗ P2)) : iProp «Σ»))
            isplitl []
            · iemp_intro
            · isplitl [HI]
              · iexact HI
              · iintro _Hemp
                dsimp [P2]
                isplitl [HP]
                · iexact HP
                · iexact Hcont
          · iintro %ret Hpost
            icases Hpost with ⟨HI, HQ⟩
            iapply own_bupd_intro
            iexists Sch.yieldArg
            isplitl []
            · iemp_intro
            · iapply (uPred_fupd_intro (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (n + 1) ((↑N_s : CoPset) \ (↑N : CoPset))
                (((↑N_s : CoPset) \ (↑N : CoPset)) \ (↑N_inv : CoPset))
                (iprop(GTermSem.t (β := β) n I ∗
                  (emp -∗ Ist -∗
                    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
                      ((↑N_s : CoPset) \ (↑N : CoPset),
                        (↑N_s : CoPset) \ (↑N : CoPset))
                      g R_s R_t RR true true
                      (SB.sandbox msk_s
                        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                            (α := α) (β := β) (some N_s))) >>= ktr_s)
                      (ktr_t (ret, x_t)))) : iProp «Σ»))
              isplitl [HI]
              · iexact HI
              · iintro _Hemp IST0
                ihave Hsim := Hcont $$ %ret
                ihave Hsim := Hsim $$ HQ
                iapply Hsim
                iexact IST0))
    isplitl [HP2]
    · iexact HP2
    · iexact Hinv
  iapply (atomic_N_sem (Γ := Γ) (α := α) (β := β)
    (αP := fun x => iprop(GTermSem.t (β := β) n I ∗ αP x))
    (αQ := fun x _ => iprop(GTermSem.t (β := β) n I ∗ αQ x))
    (N := N) (N_s := N_s) (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (ps := ps) (pt := pt) (g := g) (RR := RR)
    (ktr_s := ktr_s) (ktr_t := ktr_t) (msk_s := msk_s) (msk_t := msk_t)
    (sp_s := sp_s) (sp_t := sp_t)
    (Hsps := Hsps) (Hspt := Hspt) (Himg := Himg) (Hcall := Hcall) (HN := HN))
  isplitl [IST]
  · iexact IST
  · iexists (n + 1)
    iapply (aupd_intro (Γ := Γ) (α := α) (β := β)
      (X_pub_s := EventUnit.{u+1}) (X_pub_t := X)
      (n := n + 1)
      (P := inv «Σ» α (Γ := Γ) (n := n) N_inv I) (P2 := P2)
      (αP_s := fun _ : EventUnit.{u+1} => iprop(emp))
      (αP_t := fun x => iprop(GTermSem.t (β := β) n I ∗ αP x))
      (αQ_t := fun x _ => iprop(GTermSem.t (β := β) n I ∗ αQ x))
      (αQ_s := fun _ _ => iprop(emp))
      (Ew := (↑N_s : CoPset) \ (↑N : CoPset))
      (Eo := (↑N_s : CoPset) \ (↑N : CoPset)) (Ei := ∅)
      (Q := fun _ x_t _ ret => iprop(
        Ist -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
          ((↑N_s : CoPset) \ (↑N : CoPset),
            (↑N_s : CoPset) \ (↑N : CoPset))
          g R_s R_t RR true true
          (SB.sandbox msk_s
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
              (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                (α := α) (β := β) (some N_s))) >>= ktr_s)
          (ktr_t (ret, x_t))))
      hAAcc)
    isplit
    · iexact Hinv
    · dsimp [P2]
      isplitl [HP]
      · iexact HP
      · iexact Hcont

@[rocq_alias atomic_sem_funsem]
theorem atomic_sem_funsem.{rs, rt}
    [hstate : stateGS «Σ»]
    {X_s X X2 : Type (u+2)}
    (αP_s : X_s → iProp «Σ»)
    (αQ_s : X_s → Any.t.{u+1} → iProp «Σ»)
    (P : Namespace → X → iProp «Σ»)
    (αP : Namespace → X → X2 → iProp «Σ»)
    (αQ : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (N N_s : Namespace)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
    (ktr_s : Any.t.{u+1} × X_s → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HN : (↑N : CoPset) ⊆ (↑N_s : CoPset)) :
    ⊢@{iProp «Σ»} iprop(
      Ist -∗
      (∃ x_t, P N x_t ∗
        ∃ n : Nat,
          atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (X_pub_s := X_s) (X_pub_t := X2)
            n ((↑N_s : CoPset) \ (↑N : CoPset))
              ((↑N_s : CoPset) \ (↑N : CoPset)) ∅
            αP_s
            (fun x2_t => αP N x_t x2_t)
            (fun x2_t ret => αQ N x_t x2_t ret)
            αQ_s
            (fun x_s x2_t ret_s ret => iprop(
              Ist -∗
              Q N x_t x2_t ret -∗
              wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
                ((↑N_s : CoPset), (↑N_s : CoPset)) g R_s R_t RR true true
                (SB.sandbox msk_s
                  (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                    (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                      (α := α) (β := β) (some N_s))) ;;;
                ktr_s (ret_s, x_s))
                (ktr_t ret)))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        ((↑N_s : CoPset), (↑N_s : CoPset)) g R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              N_s αP_s αQ_s)) >>= ktr_s)
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              P
              (fun N x => atomic_update_sem (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) N
                (fun x2 => αP N x x2)
                (fun x2 ret => αQ N x x2 ret))
              Q)) >>= ktr_t)) := by
  iintro IST H
  icases H with ⟨%x_t, HP, %n, hAU⟩
  iapply (atomic_fun_tgt (Γ := Γ) (α := α) (β := β)
    (x_t := x_t) (N := N) (P := P)
    (body := fun N x => atomic_update_sem (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) N
      (fun x2 => αP N x x2)
      (fun x2 ret => αQ N x x2 ret))
    (Q := Q) (fls := fl_s) (flt := fl_t) (Ist := Ist) (E := (↑N_s : CoPset))
    (g := g) (RR := RR) (ps := ps) (pt := pt)
    (its := SB.sandbox msk_s
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
        (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          N_s αP_s αQ_s)) >>= ktr_s)
    (msk_t := msk_t) (sp_t := sp_t) (ktr_t := ktr_t)
    (Ht := fun T => Himg.1 T) (Ha := fun P => Himg.2.2.1 P) (HN := HN)) $$ HP
  iapply wsim_reset
  cCoind CIH g2 Hg2 with (n)
  istart
  iintro Hloop
  icases Hloop with ⟨IST, hAU⟩
  rw [unfold_atomic_update_sem (N := N) (αP := fun x2 => αP N x_t x2)
    (αQ := fun x2 ret => αQ N x_t x2 ret)]
  rw [unfold_atomic_update_sem (N := N_s) (αP := αP_s) (αQ := αQ_s)]
  cNormS
  cNormT
  simp only [← itreeS.bind_trigger]
  let sourceRest : itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X_s) :=
    x_s <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X_s
      (coreE.Take X_s) ;;
    trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
      (agE.Assume (αP_s x_s)) ;;;
    ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (EventUnit.{u+1} ⊕ Any.t.{u+1})
      (coreE.Choose (EventUnit.{u+1} ⊕ Any.t.{u+1})) ;;
    match ret with
    | Sum.inl _ =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (αP_s x_s)) ;;;
        Tau (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          N_s αP_s αQ_s)
    | Sum.inr ret =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (αQ_s x_s ret)) ;;;
        Sch.yield_namespace (E := crisE.{u+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (some N_s) ;;;
        Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} × X_s) (ret, x_s)
  let targetRest : itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X2) :=
    x2 <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X2
      (coreE.Take X2) ;;
    trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
      (agE.Assume (αP N x_t x2)) ;;;
    ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (EventUnit.{u+1} ⊕ Any.t.{u+1})
      (coreE.Choose (EventUnit.{u+1} ⊕ Any.t.{u+1})) ;;
    match ret with
    | Sum.inl _ =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (αP N x_t x2)) ;;;
        Tau (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          N (fun x2 => αP N x_t x2) (fun x2 ret => αQ N x_t x2 ret))
    | Sum.inr ret =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (αQ N x_t x2 ret)) ;;;
        Sch.yield_namespace (E := crisE.{u+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (some N) ;;;
        Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} × X2) (ret, x2)
  iapply (wsim_yield_namespace_N_N (Γ := Γ) (α := α) (β := β)
    N_s N ((↑N_s : CoPset) \ (↑N : CoPset)) (g := g2) (RR := RR)
    (k_s := fun _ : Unit =>
      SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s sourceRest) >>= ktr_s)
    (k_t := fun _ : Unit =>
      SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t targetRest) >>=
      fun retx2 =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) ((↑N : CoPset), (↑N : CoPset)) ∗
            Q N x_t retx2.2 retx2.1) : iProp «Σ»)) ;;;
        ktr_t retx2.1)
    msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN rfl)
  isplitl [IST]
  · iexact IST
  · iintro IST
    iapply (wsim_yield_namespace_src (Γ := Γ) (α := α) (β := β)
      (some N_s) msk_s sp_s)
    rw [SRed.bind, SRed.core, SBRed.bind]
    let ev_take_src : crisE.{u+1} «Σ» X_s :=
      subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X_s (coreE.Take X_s)
    cases Hmsk_take_src :
        (msk_s X_s ev_take_src || SB.msk_default X_s ev_take_src) with
    | false =>
        letI : CProgNormS (SB.sandbox msk_s
              (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X_s
                (coreE.Take X_s)))
            (msim_take_src (X := EventProp.{u+1} False)
              (fun v : EventProp.{u+1} False => False.elim v.down.down)) := ⟨by
          unfold itreeS.trigger ITree.trigger
          rw [SBRed.vis, Hmsk_take_src]
          simp only [Bool.cond_false]
          unfold itreeS.vis msim_take_src itreeS.trigger ITree.trigger
          simp [itreeS.bind_vis, itreeS.bind_ret_l]
        ⟩
        rw [this.eq]
        simp only [itreeS.bind_bind, msim_take_src]
        cNormS
        iapply wsim_take_src
        iintro %bad
        exact False.elim bad.down.down
    | true =>
        letI : CMaskPass msk_s ev_take_src := ⟨Hmsk_take_src⟩
        cStepS
        iintro %x_s
        simp only [← itreeS.bind_trigger]
        rw [SRed.bind, SRed.ag, SBRed.bind]
        let ev_assume_src : crisE.{u+1} «Σ» EventUnit.{u+1} :=
          subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
            (agE.Assume (αP_s x_s))
        cases Hmsk_assume_src :
            (msk_s EventUnit.{u+1} ev_assume_src ||
              SB.msk_default EventUnit.{u+1} ev_assume_src) with
        | false =>
            letI : CProgNormS (SB.sandbox msk_s
                  (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                    EventUnit.{u+1} (agE.Assume (αP_s x_s))))
                (msim_take_src (X := EventProp.{u+1} False)
                  (fun v : EventProp.{u+1} False => False.elim v.down.down)) := ⟨by
              unfold itreeS.trigger ITree.trigger
              rw [SBRed.vis, Hmsk_assume_src]
              simp only [Bool.cond_false]
              unfold itreeS.vis msim_take_src itreeS.trigger ITree.trigger
              simp [itreeS.bind_vis, itreeS.bind_ret_l]
            ⟩
            rw [this.eq]
            simp only [itreeS.bind_bind, msim_take_src]
            cNormS
            iapply wsim_take_src
            iintro %bad
            exact False.elim bad.down.down
        | true =>
            letI : CMaskPass msk_s ev_assume_src := ⟨Hmsk_assume_src⟩
            cStepS
            iintro Hpre
            rw [SRed.bind, SRed.core, SBRed.bind]
            let ev_take_tgt : crisE.{u+1} «Σ» X2 :=
              subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X2
                (coreE.Take X2)
            have Hmsk_take_tgt :
                (msk_t X2 ev_take_tgt || SB.msk_default X2 ev_take_tgt) = true := by
              have Hmt : msk_t X2 ev_take_tgt = true := by
                simpa [ev_take_tgt] using Himg.1 X2
              simp [Hmt]
            letI : CMaskPass msk_t ev_take_tgt := ⟨Hmsk_take_tgt⟩
            ihave hAAcc := aupd_aacc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              n ((↑N_s : CoPset) \ (↑N : CoPset))
                ((↑N_s : CoPset) \ (↑N : CoPset)) ∅
              αP_s
              (fun x2_t => αP N x_t x2_t)
              (fun x2_t ret => αQ N x_t x2_t ret)
              αQ_s
              (fun x_s x2_t ret_s ret => iprop(
                Ist -∗
                Q N x_t x2_t ret -∗
                wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
                  ((↑N_s : CoPset), (↑N_s : CoPset)) g R_s R_t RR true true
                  (SB.sandbox msk_s
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                      (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) (some N_s))) ;;;
                  ktr_s (ret_s, x_s))
                  (ktr_t ret))) $$ hAU
            iunfold atomicAcc in hAAcc
            imod hAAcc with hAU
            ihave hAU := hAU $$ %x_s
            imod hAU $$ Hpre with ⟨%x2_t, Pre, hAU⟩
            cForceT x2_t
            let ev_assume_tgt : crisE.{u+1} «Σ» EventUnit.{u+1} :=
              subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
                (agE.Assume (αP N x_t x2_t))
            have Hmsk_assume_tgt :
                (msk_t EventUnit.{u+1} ev_assume_tgt ||
                  SB.msk_default EventUnit.{u+1} ev_assume_tgt) = true := by
              have Hmt : msk_t EventUnit.{u+1} ev_assume_tgt = true := by
                simpa [ev_assume_tgt] using Himg.2.2.1 (αP N x_t x2_t)
              simp [Hmt]
            letI : CMaskPass msk_t ev_assume_tgt := ⟨Hmsk_assume_tgt⟩
            have Hmsk_assume_tgt_direct :
                (msk_t EventUnit.{u+1}
                      (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                        EventUnit.{u+1} (agE.Assume (αP N x_t x2_t))) ||
                  SB.msk_default EventUnit.{u+1}
                      (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                        EventUnit.{u+1} (agE.Assume (αP N x_t x2_t)))) = true := by
              simpa [ev_assume_tgt] using Hmsk_assume_tgt
            simp only [Himg.2.2.1]
            cForceT
            isplitl [Pre]
            · iexact Pre
            · cNormT
              iapply wsim_choose_tgt
              iintro %ret
              rcases ret with _ | ret
              · cNormT
                iapply wsim_guarantee_tgt
                iintro GRT
                ihave Habort := BI.and_elim_l $$ hAU
                imod Habort $$ GRT with ⟨HpreBack, hAU⟩
                cForceS (Sum.inl PUnit.unit : EventUnit.{u+1} ⊕ Any.t.{u+1})
                cForceS
                isplitl [HpreBack]
                · iexact HpreBack
                · cNormS
                  iapply wsim_tau_src
                  cNormT
                  iapply wsim_tau_tgt
                  iapply wsim_progress
                  iintro WINV
                  simp only [← itreeS.bind_trigger]
                  iapply (CIH n)
                  isplitl [IST hAU]
                  · isplitl [IST]
                    · iexact IST
                    · iexact hAU
                  · iexact WINV
              · cNormT
                iapply wsim_guarantee_tgt
                iintro GRT
                ihave Hcommit := BI.and_elim_r $$ hAU
                ihave Hcommit := Hcommit $$ %ret
                imod Hcommit $$ GRT with ⟨%ret_s, HpostSrc, Hpost⟩
                imod Hpost with Hpost
                cForceS (Sum.inr ret_s : EventUnit.{u+1} ⊕ Any.t.{u+1})
                cForceS
                isplitl [HpostSrc]
                · iexact HpostSrc
                · cNormS
                  rw [SRed.bind, SBRed.bind, SRed.ret, SBRed.ret,
                    itreeS.bind_bind, itreeS.bind_ret_l]
                  simp only [← itreeS.bind_trigger]
                  iapply (wsim_yield_namespace_N_N (Γ := Γ) (α := α) (β := β)
                    N_s N ((↑N_s : CoPset) \ (↑N : CoPset))
                    (g := g2) (RR := RR)
                    (k_s := fun _ : Unit => ktr_s (ret_s, x_s))
                    (k_t := fun _ : Unit =>
                      SB.sandbox msk_t
                        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                          (Ret (E := crisE.{u+1} «Σ») (ret, x2_t))) >>=
                      fun retx2 =>
                        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                          EventUnit.{u+1}
                          (agE.Guarantee (iprop(winv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset)) ∗
                            Q N x_t retx2.2 retx2.1) : iProp «Σ»)) ;;;
                        ktr_t retx2.1)
                    msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN rfl)
                  isplitl [IST]
                  · iexact IST
                  · iintro IST1
                    cNormT
                    rw [bind_trigger_eq_msim_guarantee_tgt]
                    iapply (WSimStepT.proof (self :=
                      wsimStepT_guarantee_tgt_WP_winv_sep
                        (Ewp := (↑N : CoPset)) (P := Q N x_t x2_t ret) _))
                    iintro Hq
                    have hMaskUnion :
                        ((↑N_s : CoPset) \ (↑N : CoPset)) ∪ (↑N : CoPset) =
                          (↑N_s : CoPset) := by
                      set_solver
                    rw [hMaskUnion]
                    iapply (wsim_mono_knowledge (Γ := Γ) (α := α) (β := β)
                      (g := g2) (g0 := g) (RR := RR)
                      (i_s := SB.sandbox msk_s
                        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                            (α := α) (β := β) (some N_s))) ;;;
                        ktr_s (ret_s, x_s))
                      (i_t := ktr_t ret))
                    · intro Rs Rt RR ps pt i_s i_t
                      iintro H
                      imodintro
                      iapply Hg2
                      iexact H
                    · ihave Hsim := Hpost $$ IST1
                      iapply Hsim
                      iexact Hq

@[rocq_alias atomic_sem_sem]
theorem atomic_sem_sem.{rs, rt}
    [hstate : stateGS «Σ»]
    {X_s X_t : Type (u+2)}
    (N_s N_t : Namespace)
    (αP_s : X_s → iProp «Σ»)
    (αQ_s : X_s → Any.t.{u+1} → iProp «Σ»)
    (αP : X_t → iProp «Σ»)
    (αQ : X_t → Any.t.{u+1} → iProp «Σ»)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool) (E : CoPset)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
    (ktr_s : Any.t.{u+1} × X_s → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} × X_t → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ»)
    (sp_s sp_t : specmap.{u+1} «Σ»)
    (Hsps :
      PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Hspt :
      PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (Himg : img_msk msk_t)
    (Hcall :
      msk_t Any.t.{u+1}
        (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HN : (↑N_t : CoPset) ⊆ (↑N_s : CoPset))
    (HE : E = (↑N_s : CoPset) \ (↑N_t : CoPset)) :
    ⊢@{iProp «Σ»} iprop(
      Ist ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (X_pub_s := X_s) (X_pub_t := X_t)
          n E E ∅ αP_s αP αQ αQ_s
          (fun x_s x2_t ret_s ret => iprop(
            Ist -∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E)
              g R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) (some N_s))) ;;;
              ktr_s (ret_s, x_s))
              (ktr_t (ret, x2_t))))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E)
        g R_s R_t RR ps pt
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              N_s αP_s αQ_s)) >>= ktr_s)
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              N_t αP αQ)) >>= ktr_t)) := by
  iintro H
  icases H with ⟨IST, %n, hAU⟩
  iapply wsim_reset
  cCoind CIH g2 Hg2 with (n)
  istart
  iintro Hloop
  icases Hloop with ⟨IST, hAU⟩
  rw [unfold_atomic_update_sem (N := N_t) (αP := αP) (αQ := αQ)]
  rw [unfold_atomic_update_sem (N := N_s) (αP := αP_s) (αQ := αQ_s)]
  cNormS
  cNormT
  simp only [← itreeS.bind_trigger]
  let sourceRest : itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X_s) :=
    x_s <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X_s
      (coreE.Take X_s) ;;
    trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
      (agE.Assume (αP_s x_s)) ;;;
    ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (EventUnit.{u+1} ⊕ Any.t.{u+1})
      (coreE.Choose (EventUnit.{u+1} ⊕ Any.t.{u+1})) ;;
    match ret with
    | Sum.inl _ =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (αP_s x_s)) ;;;
        Tau (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          N_s αP_s αQ_s)
    | Sum.inr ret =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (αQ_s x_s ret)) ;;;
        Sch.yield_namespace (E := crisE.{u+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (some N_s) ;;;
        Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} × X_s) (ret, x_s)
  let targetRest : itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X_t) :=
    x2 <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X_t
      (coreE.Take X_t) ;;
    trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
      (agE.Assume (αP x2)) ;;;
    ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (EventUnit.{u+1} ⊕ Any.t.{u+1})
      (coreE.Choose (EventUnit.{u+1} ⊕ Any.t.{u+1})) ;;
    match ret with
    | Sum.inl _ =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (αP x2)) ;;;
        Tau (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          N_t αP αQ)
    | Sum.inr ret =>
        trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Guarantee (αQ x2 ret)) ;;;
        Sch.yield_namespace (E := crisE.{u+1} «Σ») (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (some N_t) ;;;
        Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} × X_t) (ret, x2)
  iapply (wsim_yield_namespace_N_N (Γ := Γ) (α := α) (β := β)
    N_s N_t E (g := g2) (RR := RR)
    (k_s := fun _ : Unit =>
      SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s sourceRest) >>= ktr_s)
    (k_t := fun _ : Unit =>
      SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t targetRest) >>= ktr_t)
    msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN HE)
  isplitl [IST]
  · iexact IST
  · iintro IST
    iapply (wsim_yield_namespace_src (Γ := Γ) (α := α) (β := β)
      (some N_s) msk_s sp_s)
    rw [SRed.bind, SRed.core, SBRed.bind]
    let ev_take_src : crisE.{u+1} «Σ» X_s :=
      subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X_s (coreE.Take X_s)
    cases Hmsk_take_src :
        (msk_s X_s ev_take_src || SB.msk_default X_s ev_take_src) with
    | false =>
        letI : CProgNormS (SB.sandbox msk_s
              (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X_s
                (coreE.Take X_s)))
            (msim_take_src (X := EventProp.{u+1} False)
              (fun v : EventProp.{u+1} False => False.elim v.down.down)) := ⟨by
          unfold itreeS.trigger ITree.trigger
          rw [SBRed.vis, Hmsk_take_src]
          simp only [Bool.cond_false]
          unfold itreeS.vis msim_take_src itreeS.trigger ITree.trigger
          simp [itreeS.bind_vis, itreeS.bind_ret_l]
        ⟩
        rw [this.eq]
        simp only [itreeS.bind_bind, msim_take_src]
        cNormS
        iapply wsim_take_src
        iintro %bad
        exact False.elim bad.down.down
    | true =>
        letI : CMaskPass msk_s ev_take_src := ⟨Hmsk_take_src⟩
        cStepS
        iintro %x_s
        simp only [← itreeS.bind_trigger]
        rw [SRed.bind, SRed.ag, SBRed.bind]
        let ev_assume_src : crisE.{u+1} «Σ» EventUnit.{u+1} :=
          subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
            (agE.Assume (αP_s x_s))
        cases Hmsk_assume_src :
            (msk_s EventUnit.{u+1} ev_assume_src ||
              SB.msk_default EventUnit.{u+1} ev_assume_src) with
        | false =>
            letI : CProgNormS (SB.sandbox msk_s
                  (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                    EventUnit.{u+1} (agE.Assume (αP_s x_s))))
                (msim_take_src (X := EventProp.{u+1} False)
                  (fun v : EventProp.{u+1} False => False.elim v.down.down)) := ⟨by
              unfold itreeS.trigger ITree.trigger
              rw [SBRed.vis, Hmsk_assume_src]
              simp only [Bool.cond_false]
              unfold itreeS.vis msim_take_src itreeS.trigger ITree.trigger
              simp [itreeS.bind_vis, itreeS.bind_ret_l]
            ⟩
            rw [this.eq]
            simp only [itreeS.bind_bind, msim_take_src]
            cNormS
            iapply wsim_take_src
            iintro %bad
            exact False.elim bad.down.down
        | true =>
            letI : CMaskPass msk_s ev_assume_src := ⟨Hmsk_assume_src⟩
            cStepS
            iintro Hpre
            rw [SRed.bind, SRed.core, SBRed.bind]
            let ev_take_tgt : crisE.{u+1} «Σ» X_t :=
              subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X_t
                (coreE.Take X_t)
            have Hmsk_take_tgt :
                (msk_t X_t ev_take_tgt || SB.msk_default X_t ev_take_tgt) = true := by
              have Hmt : msk_t X_t ev_take_tgt = true := by
                simpa [ev_take_tgt] using Himg.1 X_t
              simp [Hmt]
            letI : CMaskPass msk_t ev_take_tgt := ⟨Hmsk_take_tgt⟩
            ihave hAAcc := aupd_aacc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              n E E ∅ αP_s αP αQ αQ_s
              (fun x_s x2_t ret_s ret => iprop(
                Ist -∗
                wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E)
                  g R_s R_t RR true true
                  (SB.sandbox msk_s
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                      (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                        (α := α) (β := β) (some N_s))) ;;;
                  ktr_s (ret_s, x_s))
                  (ktr_t (ret, x2_t)))) $$ hAU
            iunfold atomicAcc in hAAcc
            imod hAAcc with hAU
            ihave hAU := hAU $$ %x_s
            imod hAU $$ Hpre with ⟨%x2_t, Pre, hAU⟩
            cForceT x2_t
            let ev_assume_tgt : crisE.{u+1} «Σ» EventUnit.{u+1} :=
              subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
                (agE.Assume (αP x2_t))
            have Hmsk_assume_tgt :
                (msk_t EventUnit.{u+1} ev_assume_tgt ||
                  SB.msk_default EventUnit.{u+1} ev_assume_tgt) = true := by
              have Hmt : msk_t EventUnit.{u+1} ev_assume_tgt = true := by
                simpa [ev_assume_tgt] using Himg.2.2.1 (αP x2_t)
              simp [Hmt]
            letI : CMaskPass msk_t ev_assume_tgt := ⟨Hmsk_assume_tgt⟩
            have Hmsk_assume_tgt_direct :
                (msk_t EventUnit.{u+1}
                      (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                        EventUnit.{u+1} (agE.Assume (αP x2_t))) ||
                  SB.msk_default EventUnit.{u+1}
                      (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                        EventUnit.{u+1} (agE.Assume (αP x2_t)))) = true := by
              simpa [ev_assume_tgt] using Hmsk_assume_tgt
            simp only [Himg.2.2.1]
            cForceT
            isplitl [Pre]
            · iexact Pre
            · cNormT
              iapply wsim_choose_tgt
              iintro %ret
              rcases ret with _ | ret
              · cNormT
                iapply wsim_guarantee_tgt
                iintro GRT
                ihave Habort := BI.and_elim_l $$ hAU
                imod Habort $$ GRT with ⟨HpreBack, hAU⟩
                cForceS (Sum.inl PUnit.unit : EventUnit.{u+1} ⊕ Any.t.{u+1})
                cForceS
                isplitl [HpreBack]
                · iexact HpreBack
                · cNormS
                  iapply wsim_tau_src
                  cNormT
                  iapply wsim_tau_tgt
                  iapply wsim_progress
                  iintro WINV
                  iapply (CIH n)
                  isplitl [IST hAU]
                  · isplitl [IST]
                    · iexact IST
                    · iexact hAU
                  · iexact WINV
              · cNormT
                iapply wsim_guarantee_tgt
                iintro GRT
                ihave Hcommit := BI.and_elim_r $$ hAU
                ihave Hcommit := Hcommit $$ %ret
                imod Hcommit $$ GRT with ⟨%ret_s, HpostSrc, Hpost⟩
                imod Hpost with Hpost
                cForceS (Sum.inr ret_s : EventUnit.{u+1} ⊕ Any.t.{u+1})
                cForceS
                isplitl [HpostSrc]
                · iexact HpostSrc
                · cNormS
                  rw [SRed.bind, SBRed.bind, SRed.ret, SBRed.ret,
                    itreeS.bind_bind, itreeS.bind_ret_l]
                  iapply (wsim_yield_namespace_N_N (Γ := Γ) (α := α) (β := β)
                    N_s N_t E
                    (g := g2) (RR := RR)
                    (k_s := fun _ : Unit => ktr_s (ret_s, x_s))
                    (k_t := fun _ : Unit =>
                      SB.sandbox msk_t
                        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                          (Ret (E := crisE.{u+1} «Σ») (ret, x2_t))) >>= ktr_t)
                    msk_s msk_t sp_s sp_t Hsps Hspt Himg Hcall HN HE)
                  isplitl [IST]
                  · iexact IST
                  · iintro IST1
                    cNormT
                    iapply (wsim_mono_knowledge (Γ := Γ) (α := α) (β := β)
                      (g := g2) (g0 := g) (RR := RR)
                      (i_s := SB.sandbox msk_s
                        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                            (α := α) (β := β) (some N_s))) ;;;
                        ktr_s (ret_s, x_s))
                      (i_t := ktr_t (ret, x2_t)))
                    · intro Rs Rt RR ps pt i_s i_t
                      iintro H
                      imodintro
                      iapply Hg2
                      iexact H
                    · ihave Hsim := Hpost $$ IST1
                      iexact Hsim

@[rocq_alias atomic_update_src_sem]
theorem atomic_update_src_sem.{rt}
    [hstate : stateGS «Σ»]
    {X : Type (u+2)} {R_mid : Type rt}
    (N : Namespace)
    (αP : X → iProp «Σ») (αQ : X → Any.t.{u+1} → iProp «Σ»)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool) (E : CoPset)
    (g : isim_rel.{u+1,u+2,rt} «Σ») {R_s : Type (u+2)} {R_t : Type rt}
    (RR : retr_type.{u+1,u+2,rt} «Σ» R_s R_t)
    (ktr_s : Any.t.{u+1} × X → itree (crisE.{u+1} «Σ») R_s)
    (itr_t : itree (crisE.{u+1} «Σ») R_mid)
    (ktr_t : R_mid → itree (crisE.{u+1} «Σ») R_t)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ») :
    ⊢@{iProp «Σ»} iprop(
      (∀ x_s,
        αP x_s -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
          EventUnit.{u+1} R_mid
          (fun _ ret_t => iprop(∃ ret_s, αQ x_s ret_s ∗
            wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
              ((∅, ∅) : CoPset × CoPset) g R_s R_t RR true false
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                    (α := α) (β := β) (some N))) ;;;
              ktr_s (ret_s, x_s))
              (ktr_t ret_t)))
          true pt
          (Ret (E := crisE.{u+1} «Σ») PUnit.unit)
          itr_t) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
        R_s R_t RR ps pt
        (retx_s <- SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              N αP αQ)) ;;
         ktr_s retx_s)
        (ret_t <- itr_t ;; ktr_t ret_t)) := by
  iintro SIM
  rw [unfold_atomic_update_sem]
  cNormS
  iapply wsim_yield_namespace_src
  simp only [← itreeS.bind_trigger]
  rw [SRed.bind, SRed.core, SBRed.bind]
  let ev_take : crisE.{u+1} «Σ» X :=
    subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X (coreE.Take X)
  cases Hmsk_take :
      (msk_s X ev_take || SB.msk_default X ev_take) with
  | false =>
      letI : CProgNormS (SB.sandbox msk_s
            (trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») X
              (coreE.Take X)))
          (msim_take_src (X := EventProp.{u+1} False)
            (fun v : EventProp.{u+1} False => False.elim v.down.down)) := ⟨by
        unfold itreeS.trigger ITree.trigger
        rw [SBRed.vis, Hmsk_take]
        simp only [Bool.cond_false]
        unfold itreeS.vis msim_take_src itreeS.trigger ITree.trigger
        simp [itreeS.bind_vis, itreeS.bind_ret_l]
      ⟩
      rw [this.eq]
      simp only [itreeS.bind_bind, msim_take_src]
      cNormS
      iapply wsim_take_src
      iintro %bad
      exact False.elim bad.down.down
  | true =>
      letI : CMaskPass msk_s ev_take := ⟨Hmsk_take⟩
      cStepS
      iintro %x_s
      simp only [← itreeS.bind_trigger]
      rw [SRed.bind, SRed.ag, SBRed.bind]
      let ev_assume : crisE.{u+1} «Σ» EventUnit.{u+1} :=
        subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
          (agE.Assume (αP x_s))
      cases Hmsk_assume :
          (msk_s EventUnit.{u+1} ev_assume ||
            SB.msk_default EventUnit.{u+1} ev_assume) with
      | false =>
          letI : CProgNormS (SB.sandbox msk_s
                (trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
                  EventUnit.{u+1} (agE.Assume (αP x_s))))
              (msim_take_src (X := EventProp.{u+1} False)
                (fun v : EventProp.{u+1} False => False.elim v.down.down)) := ⟨by
            unfold itreeS.trigger ITree.trigger
            rw [SBRed.vis, Hmsk_assume]
            simp only [Bool.cond_false]
            unfold itreeS.vis msim_take_src itreeS.trigger ITree.trigger
            simp [itreeS.bind_vis, itreeS.bind_ret_l]
          ⟩
          rw [this.eq]
          simp only [itreeS.bind_bind, msim_take_src]
          cNormS
          iapply wsim_take_src
          iintro %bad
          exact False.elim bad.down.down
      | true =>
          letI : CMaskPass msk_s ev_assume := ⟨Hmsk_assume⟩
          cStepS
          iintro Hpre
          ihave Hsim := SIM $$ %x_s Hpre
          let QQ : retr_type.{u+1,u+2,rt} «Σ» EventUnit.{u+1} R_mid :=
            fun _ ret_t => iprop(∃ ret_s, αQ x_s ret_s ∗
              wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
                ((∅, ∅) : CoPset × CoPset) g R_s R_t RR true false
                (SB.sandbox msk_s
                  (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                    (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
                      (α := α) (β := β) (some N))) ;;;
                ktr_s (ret_s, x_s))
                (ktr_t ret_t))
          prependRetS PUnit.unit
          iapply (wsim_bind (Γ := Γ) (α := α) (β := β)
            (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
            (R_s := R_s) (R_t := R_t) (Ep := (E, E)) (g := g) (RR := RR)
            (QQ := QQ))
          isplitl [Hsim]
          · iexact Hsim
          · iintro %_ %ret_t HQ
            icases HQ with ⟨%ret_s, HAQ, Hcont⟩
            cForceS (Sum.inr ret_s : EventUnit.{u+1} ⊕ Any.t.{u+1})
            cForceS
            isplitl [HAQ]
            · iexact HAQ
            · simp only [SRed.ret, SBRed.ret, itreeS.bind_ret_l]
              iexact Hcont

@[rocq_alias yield_iter_prepend_yield_src]
theorem yield_iter_prepend_yield_src.{qi, qr}
    [hstate : stateGS «Σ»]
    {I : Type qi} {R : Type qr}
    (body : I → itree (crisE.{u+1} «Σ») (I ⊕ R)) (arg : I)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool) (Es : CoPset)
    (g : isim_rel.{u+1,u+2,u+2} «Σ»)
    {R_s R_t : Type (u+2)}
    (RR : retr_type.{u+1,u+2,u+2} «Σ» R_s R_t)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (ktr_s : R → itree (crisE.{u+1} «Σ») R_s)
    (itr_t : itree (crisE.{u+1} «Σ») R_t) :
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Es, Es) g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) ;;;
       SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (yield_iter (E := crisE.{u+1} «Σ») body arg)) >>= ktr_s)
      itr_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Es, Es) g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (yield_iter (E := crisE.{u+1} «Σ») body arg)) >>= ktr_s)
      itr_t := by
  iintro SIM
  rw [unfold_yield_iter]
  cNormS
  iapply (wsim_yy_y (Γ := Γ) (α := α) (β := β)
    fl_s fl_t Ist ps pt RR Es Es g msk_s sp_s)
  ieval (rewrite [SRed.bind, SBRed.bind]) in SIM
  ieval (rewrite [itreeS.bind_bind]) in SIM
  ieval (rewrite [← itreeS.bind_bind]) in SIM
  ieval (simp only [itreeS.bind_bind]) in SIM
  rw [itreeS.bind_bind]
  iexact SIM

@[rocq_alias yield_namespace_iter_prepend_yield_src]
theorem yield_namespace_iter_prepend_yield_src.{qi, qr}
    [hstate : stateGS «Σ»]
    (N : Option Namespace)
    {I : Type qi} {R : Type qr}
    (body : I → itree (crisE.{u+1} «Σ») (I ⊕ R)) (arg : I)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool) (Es : CoPset)
    (g : isim_rel.{u+1,u+2,u+2} «Σ»)
    {R_s R_t : Type (u+2)}
    (RR : retr_type.{u+1,u+2,u+2} «Σ» R_s R_t)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (ktr_s : R → itree (crisE.{u+1} «Σ») R_s)
    (itr_t : itree (crisE.{u+1} «Σ») R_t) :
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Es, Es) g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
            (α := α) (β := β) N)) ;;;
       SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (yield_namespace_iter («Σ» := «Σ») (α := α) (β := β)
            N body arg)) >>= ktr_s)
      itr_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Es, Es) g
      R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (yield_namespace_iter («Σ» := «Σ») (α := α) (β := β)
            N body arg)) >>= ktr_s)
      itr_t := by
  iintro SIM
  rw [unfold_yield_namespace_iter]
  cNormS
  iapply (wsim_yy_y_namespace (Γ := Γ) (α := α) (β := β)
    N fl_s fl_t Ist ps pt RR Es Es g msk_s sp_s)
  ieval (rewrite [SRed.bind, SBRed.bind]) in SIM
  ieval (rewrite [itreeS.bind_bind]) in SIM
  ieval (rewrite [← itreeS.bind_bind]) in SIM
  ieval (simp only [itreeS.bind_bind]) in SIM
  rw [itreeS.bind_bind]
  iexact SIM

@[rocq_alias atomic_update_sem_prepend_yield_src]
theorem atomic_update_sem_prepend_yield_src
    [hstate : stateGS «Σ»]
    {X2 : Type (u+2)}
    (N : Namespace)
    (αP : X2 → iProp «Σ») (αQ : X2 → Any.t.{u+1} → iProp «Σ»)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ»)
    (ps pt : Bool) (Es : CoPset)
    (g : isim_rel.{u+1,u+2,u+2} «Σ»)
    {R_s R_t : Type (u+2)}
    (RR : retr_type.{u+1,u+2,u+2} «Σ» R_s R_t)
    (msk_s : emask.{u+1} «Σ») (sp_s : specmap.{u+1} «Σ»)
    (ktr_s : Any.t.{u+1} × X2 → itree (crisE.{u+1} «Σ») R_s)
    (itr_t : itree (crisE.{u+1} «Σ») R_t) :
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Es, Es) g
      R_s R_t RR ps pt
      (retx_s <-
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.yield_namespace (E := crisE.{u+1} «Σ») («Σ» := «Σ»)
              (α := α) (β := β) (some N))) ;;;
         SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              N αP αQ))) ;;
       ktr_s retx_s)
      itr_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Es, Es) g
      R_s R_t RR ps pt
      (retx_s <- SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            N αP αQ)) ;;
       ktr_s retx_s)
      itr_t := by
  iintro SIM
  unfold atomic_update_sem
  iapply (yield_namespace_iter_prepend_yield_src (Γ := Γ) (α := α) (β := β)
    (N := some N) (body := fun _ : EventUnit.{u+1} =>
      atomic_try («Σ» := «Σ») (X := X2) αP αQ)
    (arg := PUnit.unit) fl_s fl_t Ist ps pt Es g RR msk_s sp_s)
  iexact SIM

/-!
Rocq's four `tac_*` declarations below adapt semantic rules to Iris's
term-level `envs`. Lean proof mode keeps that environment in the elaborator,
so the tactic implementations below perform the lookup/framing work and these
public names retain the semantic proof-rule boundary as opaque theorem aliases.

Both `Atomic.v` and `SchTactics.v` define `tac_wsim_yield_i_r` in distinct
Rocq modules. The Atomic declaration is therefore qualified by the matching
`Atomic` namespace here; the scheduler declaration remains available at
`CRIS.tac_wsim_yield_i_r`.
-/

namespace Atomic

@[rocq_alias Atomic.tac_wsim_yield_i_r]
alias tac_wsim_yield_i_r := atomic_i_funsem

end Atomic

@[rocq_alias tac_atomic_N_funsem]
alias tac_atomic_N_funsem := atomic_N_funsem

@[rocq_alias tac_atomic_fun_tgt]
theorem tac_atomic_fun_tgt.{rs, rt}
    [hstate : stateGS «Σ»]
    {X X2 : Type (u+2)}
    (x_t : X) (N : Namespace)
    (P : Namespace → X → iProp «Σ»)
    (body : Namespace → X →
      itree (crisE.{u+1} «Σ») (Any.t.{u+1} × X2))
    (Q : Namespace → X → X2 → Any.t.{u+1} → iProp «Σ»)
    (fl_s fl_t : GMap fname (Option (fbody.{u+1} «Σ»)))
    (Ist : iProp «Σ») (E : CoPset)
    (g : isim_rel.{u+1,rs,rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t)
    (ps pt : Bool)
    (itr_s : itree (crisE.{u+1} «Σ») R_s)
    (msk_t : emask.{u+1} «Σ») (sp_t : specmap.{u+1} «Σ»)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (Ht : ∀ T : Type (u+2),
      msk_t T
        (subevent (E := coreE.{u+1}) (F := crisE.{u+1} «Σ») T
          (coreE.Take T)) = true)
    (Ha : ∀ P0 : iProp «Σ»,
      msk_t EventUnit.{u+1}
        (subevent (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
          EventUnit.{u+1} (agE.Assume P0)) = true)
    (HN : (↑N : CoPset) ⊆ E) :
    iprop(
      P N x_t ∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        (E \ ↑N, E \ ↑N) g R_s R_t RR ps true itr_s
        (retx2 <- SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (body N x_t)) ;;
         trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ»)
            EventUnit.{u+1}
            (agE.Guarantee (iprop(
              winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                ((↑N : CoPset), (↑N : CoPset)) ∗
              Q N x_t retx2.2 retx2.1) : iProp «Σ»)) ;;;
         ktr_t retx2.1)) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E, E) g
      R_s R_t RR ps pt itr_s
      (ret <- SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            P body Q)) ;;
       ktr_t ret) := by
  iintro H
  icases H with ⟨HP, Hsim⟩
  ihave Hrule := (atomic_fun_tgt (Γ := Γ) (α := α) (β := β)
    (x_t := x_t) (N := N) (P := P) (body := body) (Q := Q)
    (fls := fl_s) (flt := fl_t) (Ist := Ist) (E := E)
    (g := g) (RR := RR) (ps := ps) (pt := pt) (its := itr_s)
    (msk_t := msk_t) (sp_t := sp_t) (ktr_t := ktr_t)
    (Ht := Ht) (Ha := Ha) (HN := HN))
  ihave Hrule := Hrule $$ HP
  iapply Hrule
  iexact Hsim

@[rocq_alias tac_atomic_sem_funsem]
alias tac_atomic_sem_funsem := atomic_sem_sem

/-! ## Atomic proof-mode tactics -/

public meta section

open Lean Elab Tactic Meta

meta def atomicRewriteSideCore (side : CNormSide)
    (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let main :: rest := goals | throwError "atomic rewrite: no goals"
  let (pmGoal, irisGoal) ← Iris.ProofMode.startProofMode main
  pmGoal.withContext do
    let goal ← instantiateMVars irisGoal.goal
    let (srcIdx, tgtIdx) ← cNormSimArgIndices goal
    let idx := match side with
      | .source => srcIdx
      | .target => tgtIdx
    let simArgs := goal.consumeMData.getAppArgs
    let oldProg := simArgs[idx]!
    let progTy ← inferType oldProg
    let newProg ← mkFreshExprMVar progTy
    let eqTy ← mkEq oldProg newProg
    let eqProof ← mkFreshExprSyntheticOpaqueMVar eqTy (← pmGoal.getTag)
    let rwGoals ← Lean.Elab.Tactic.run eqProof.mvarId! do
      evalSeq tac
      unless (← getUnsolvedGoals).isEmpty do
        try evalTac (← `(tactic| rfl)) catch _ => pure ()
    unless rwGoals.isEmpty do
      match rwGoals with
      | rwGoal :: _ =>
          let target ← rwGoal.getType
          throwError "atomic rewrite did not close:{indentExpr target}"
      | [] =>
          throwError "atomic rewrite did not close"
    let newProg ← instantiateMVars newProg
    let eqProof ← instantiateMVars eqProof
    let newGoal := cNormReplaceSimArg goal idx newProg
    let mainProof ← mkFreshExprSyntheticOpaqueMVar
      (Iris.ProofMode.IrisGoal.toExpr { irisGoal with goal := newGoal }) (← pmGoal.getTag)
    let phi ← withLocalDeclD `itr progTy fun itr => do
      let goal' := cNormReplaceSimArg goal idx itr
      mkLambdaFVars #[itr] goal'
    let proof ← mkAppM ``cNorm_entails_replace #[phi, eqProof, mainProof]
    pmGoal.assign proof
    replaceMainGoal (mainProof.mvarId! :: rest)

/-- Rewrite only the selected program of an `isim`/`wsim` proof-mode goal. -/
meta def atomicRewriteSide (side : CNormSide)
    (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Unit := do
  let saved ← saveState
  try
    atomicRewriteSideCore side tac
  catch ex =>
    saved.restore
    throw ex

elab "_atomicRewriteS" "(" tac:Lean.Parser.Tactic.tacticSeq ")" : tactic =>
  atomicRewriteSide .source tac

elab "_atomicRewriteT" "(" tac:Lean.Parser.Tactic.tacticSeq ")" : tactic =>
  atomicRewriteSide .target tac

/-- Unfold the next atomic/iteration construct on the source, then normalize it. -/
macro "aUnfoldS" : tactic =>
  `(tactic|
    (_atomicRewriteS (
      first
      | rw [unfold_iterC]
      | rw [unfold_yield_iter]
      | rw [unfold_yield_namespace_iter]
      | rw [itreeS.unfold_iter]
      | rw [unfold_atomic_update_sem])
     cNormS))

/-- Unfold the next atomic/iteration construct on the target, then normalize it. -/
macro "aUnfoldT" : tactic =>
  `(tactic|
    (_atomicRewriteT (
      first
      | rw [unfold_iterC]
      | rw [unfold_yield_iter]
      | rw [unfold_yield_namespace_iter]
      | rw [itreeS.unfold_iter]
      | rw [unfold_atomic_update_sem])
     cNormT))

/-- Simulate matching source/target atomic-update semantics. -/
macro "aStep" : tactic =>
  `(tactic|
    first
    | (iapply tac_atomic_sem_funsem <;> _sYieldFinish)
    | (_atomicRewriteS (symm; apply itreeS.bind_ret_r)
       iapply tac_atomic_sem_funsem <;> _sYieldFinish))

/-- Start simulating a source `atomic_fun` and introduce its namespace, argument, and premise. -/
syntax (name := aStepS) "aStepS" "(" rcasesPat+ ")" colGt introPat : tactic

elab_rules : tactic
  | `(tactic| aStepS ($xs:rcasesPat*) $h:introPat) => do
      let saved ← saveState
      try
        evalTac (← `(tactic| iapply atomic_fun_src))
      catch _ =>
        saved.restore
        evalTac (← `(tactic| _atomicRewriteS (rw [SBRed.tau])))
        evalTac (← `(tactic| iapply wsim_tau_src))
        evalTac (← `(tactic| iapply atomic_fun_src))
      for x in xs do
        evalTac (← `(tactic| iintro %$x:rcasesPat))
      evalTac (← `(tactic| iintro $h:introPat))
      evalTac (← `(tactic| simpl_set))

macro "aStepS" "(" xs:rcasesPat+ ")" "->" : tactic =>
  `(tactic| (aStepS ($xs:rcasesPat*) %h; rw [h]))

syntax "_aForceFinish" selPat : tactic

macro_rules
  | `(tactic| _aForceFinish $h:selPat) =>
      `(tactic|
        first
        | assumption
        | rfl
        | set_solver
        | (simp [PartialMap.get?, msk_scp, msk_true, msk_real,
            SB.msk_default, subevent_call_cris_eq] <;> done)
        | (iframe $h; try iframe ∗ %)
        | (iframe ∗ %))

/-- Force a target atomic function at namespace `N`, framing `H` into its precondition. -/
syntax (name := aForceT) "aForceT" term " with " selPat : tactic

macro_rules
  | `(tactic| aForceT $N:term with $h:selPat) =>
      `(tactic|
        first
        | (iapply (Atomic.tac_wsim_yield_i_r (N := $N)) <;>
            _aForceFinish $h)
        | (iapply (tac_atomic_N_funsem (N_t := $N)) <;>
            _aForceFinish $h)
        | (iapply (tac_atomic_fun_tgt (N := $N)) <;>
            _aForceFinish $h)
        | (_atomicRewriteT (symm; apply itreeS.bind_ret_r)
           iapply (tac_atomic_fun_tgt (N := $N)) <;>
            _aForceFinish $h))

/-- Prepend a scheduler yield to the supported source-side atomic/iteration shapes. -/
macro "aAddY" : tactic =>
  `(tactic|
    first
    | iapply wsim_yy_y
    | (_atomicRewriteS (symm; apply itreeS.bind_ret_r)
       iapply atomic_update_sem_prepend_yield_src
       _atomicRewriteS (rw [itreeS.bind_ret_r]))
    | iapply atomic_update_sem_prepend_yield_src
    | (_atomicRewriteS (symm; apply itreeS.bind_ret_r)
       iapply yield_namespace_iter_prepend_yield_src
       _atomicRewriteS (rw [itreeS.bind_ret_r]))
    | iapply yield_namespace_iter_prepend_yield_src
    | (_atomicRewriteS (symm; apply itreeS.bind_ret_r)
       iapply yield_iter_prepend_yield_src
       _atomicRewriteS (rw [itreeS.bind_ret_r]))
    | iapply yield_iter_prepend_yield_src)

end

end
end CRIS
