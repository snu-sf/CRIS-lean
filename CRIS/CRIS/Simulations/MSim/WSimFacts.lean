/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.StatePredicate
public import CRIS.Simulations.MSim.ISimRefl
public import CRIS.Simulations.MSim.WSim
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Facts about world-invariant module simulation

Lean port of `theories/simulations/msim/WSimFacts.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

section STATE_EQ_RULES

universe ug rs rt

variable {Γ : HRA.{ug+1}}
variable {«Σ» : GRA.{ug+1}}
variable {α : GAT.t.{ug+1}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{ug+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]
variable [STATE : stateGS «Σ»]

@[rocq_alias wsim_sput_eq]
theorem wsim_sput_eq
    (fl_s fl_t : GMap fname (Option (fbody.{ug} «Σ»)))
    (S : GSet String) (Ep : CoPset × CoPset)
    (g : isim_rel.{ug,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{ug,rs,rt} «Σ» Rs Rt) (ps pt : Bool)
    (k : key) (v' : Any.t.{ug})
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») Rs)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») Rt)
    (IN : k.scope ∈ S) :
    iprop(state_eq S STATE ∗
      (state_eq S STATE -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
          (state_eq S STATE) Ep g Rs Rt RR true true
          (k_s PUnit.unit) (k_t PUnit.unit))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
      (state_eq S STATE) Ep g Rs Rt RR ps pt
      (u <- trigger (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
        EventUnit.{ug} (pgE.SPut k v') ;; k_s u)
      (u <- trigger (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
        EventUnit.{ug} (pgE.SPut k v') ;; k_t u) := by
  iintro ⟨EQ, SIM⟩
  ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ := state_eq_put S k v' IN $$ EQ
  cases ov with
  | some v =>
      iunfold state_cell_src in SRC
      iunfold state_cell_tgt in TGT
      iapply wsim_sput_src
      isplitl [SRC]
      · iexact SRC
      · iintro SRC
        iapply wsim_sput_tgt
        isplitl [TGT]
        · iexact TGT
        · iintro TGT
          iapply SIM
          iapply CLOSE
          isplitl [SRC]
          · iexact SRC
          · iexact TGT
  | none =>
      iunfold state_cell_src in SRC
      iunfold state_cell_tgt in TGT
      iapply wsim_sput_src_uninit
      isplitl [SRC]
      · iexact SRC
      · iintro SRC
        iapply wsim_sput_tgt_uninit
        isplitl [TGT]
        · iexact TGT
        · iintro TGT
          iapply SIM
          iapply CLOSE
          isplitl [SRC]
          · iexact SRC
          · iexact TGT

@[rocq_alias wsim_sget_eq]
theorem wsim_sget_eq
    (fl_s fl_t : GMap fname (Option (fbody.{ug} «Σ»)))
    (S : GSet String) (Ep : CoPset × CoPset)
    (g : isim_rel.{ug,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{ug,rs,rt} «Σ» Rs Rt) (ps pt : Bool)
    (k : key)
    (k_s : Any.t.{ug} → itree (crisE.{ug} «Σ») Rs)
    (k_t : Any.t.{ug} → itree (crisE.{ug} «Σ») Rt)
    (IN : k.scope ∈ S) :
    iprop(state_eq S STATE ∗
      (∀ v, state_eq S STATE -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
          (state_eq S STATE) Ep g Rs Rt RR true true (k_s v) (k_t v))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
      (state_eq S STATE) Ep g Rs Rt RR ps pt
      (v <- trigger (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
        Any.t.{ug} (pgE.SGet k) ;; k_s v)
      (v <- trigger (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
        Any.t.{ug} (pgE.SGet k) ;; k_t v) := by
  iintro ⟨EQ, SIM⟩
  ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ := state_eq_get S k IN $$ EQ
  cases ov with
  | some v =>
      iunfold state_cell_src in SRC
      iunfold state_cell_tgt in TGT
      iapply wsim_sget_src
      isplitl [SRC]
      · iexact SRC
      · iintro SRC
        iapply wsim_sget_tgt
        isplitl [TGT]
        · iexact TGT
        · iintro TGT
          ispecialize SIM $$ %v
          iapply SIM
          iapply CLOSE
          isplitl [SRC]
          · iexact SRC
          · iexact TGT
  | none =>
      iunfold state_cell_src in SRC
      iunfold state_cell_tgt in TGT
      let unitAny : Any.t.{ug} :=
        Any.upcast (T := ULift.{ug,0} Unit) (ULift.up ())
      iapply wsim_sget_src_uninit
      isplitl [SRC]
      · iexact SRC
      · iintro SRC
        iapply wsim_sget_tgt_uninit
        isplitl [TGT]
        · iexact TGT
        · iintro TGT
          ispecialize SIM $$ %unitAny
          iapply SIM
          iapply CLOSE
          isplitl [SRC]
          · iexact SRC
          · iexact TGT

end STATE_EQ_RULES

end CRIS
