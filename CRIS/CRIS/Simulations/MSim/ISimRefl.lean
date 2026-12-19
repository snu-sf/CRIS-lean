/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.StatePredicate
public import CRIS.Modules.Mod
public import CRIS.Simulations.MSim.ISim
public import CRIS.Simulations.MSim.TacticsCommon
public import CRIS.Simulations.MSim.ITactics
public import Iris.Std.GenSets
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Reflexivity of Iris-level module simulation

Lean port of `theories/simulations/msim/ISimRefl.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open LawfulSet
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra
open scoped PartialMap

set_option linter.unusedVariables false

section STATE_EQ

universe g

variable {«Σ» : GRA.{g+1}}

@[rocq_alias state_eq]
noncomputable def state_eq (S : GSet String) (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ st_src st_tgt : GMap key (Option (Any.t.{g})),
    ⌜state_slice S st_src = state_slice S st_tgt⌝ ∗
    state_init_src S st_src STATE ∗ state_init_tgt S st_tgt STATE)

@[rocq_alias IstEq]
noncomputable def IstEq [STATE : stateGS «Σ»] (M : Mod.t.{g} «Σ») : iProp «Σ» :=
  state_eq (LawfulSet.ofList (Mod.scopes M)) STATE

@[rocq_alias state_eq_acc]
theorem state_eq_acc [STATE : stateGS «Σ»] (S : GSet String) (k : key)
    (IN : k.scope ∈ S) :
    state_eq S STATE ⊢ iprop(
      ∃ ov, state_cell_src k ov ∗ state_cell_tgt k ov ∗
        (∀ ov', ⌜state_cell_transition ov ov'⌝ -∗
          state_cell_src k ov' ∗ state_cell_tgt k ov' -∗
          state_eq S STATE)) := by
  iunfold state_eq
  iintro EQ
  icases EQ with ⟨%st_src, %st_tgt, ⟨%EQ, ⟨SRC, TGT⟩⟩⟩
  ihave ⟨%ov_src, ⟨%Hsrc, ⟨SRC, CLOSESRC⟩⟩⟩ :=
    state_init_src_acc S st_src k IN $$ SRC
  ihave ⟨%ov_tgt, ⟨%Htgt, ⟨TGT, CLOSETGT⟩⟩⟩ :=
    state_init_tgt_acc S st_tgt k IN $$ TGT
  have Hov : ov_src = ov_tgt := by
    rw [Hsrc, Htgt]
    have EQk := congrArg (fun st => PartialMap.get? st k) EQ
    change PartialMap.get? (state_slice S st_src) k =
      PartialMap.get? (state_slice S st_tgt) k at EQk
    rw [state_slice_lookup_in S st_src k IN,
      state_slice_lookup_in S st_tgt k IN] at EQk
    exact EQk
  clear Hsrc Htgt
  cases Hov
  iexists ov_src
  isplitl [SRC]
  · iexact SRC
  isplitl [TGT]
  · iexact TGT
  · iintro %ov' %TRANS ST
    icases ST with ⟨SRC, TGT⟩
    iexists set_state_cell k ov' st_src, set_state_cell k ov' st_tgt
    isplitl []
    · ipure_intro
      exact state_slice_set_state_cell_eq S st_src st_tgt k ov' IN EQ
    isplitl [SRC CLOSESRC]
    · ispecialize CLOSESRC $$ %ov' %TRANS
      iapply CLOSESRC
      iexact SRC
    · ispecialize CLOSETGT $$ %ov' %TRANS
      iapply CLOSETGT
      iexact TGT

@[rocq_alias state_eq_put]
theorem state_eq_put [STATE : stateGS «Σ»] (S : GSet String) (k : key)
    (v' : Any.t.{g}) (IN : k.scope ∈ S) :
    state_eq S STATE ⊢ iprop(
      ∃ ov, state_cell_src k ov ∗ state_cell_tgt k ov ∗
        (points_to_src k v' ∗ points_to_tgt k v' -∗ state_eq S STATE)) := by
  iintro EQ
  ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ := state_eq_acc S k IN $$ EQ
  iexists ov
  isplitl [SRC]
  · iexact SRC
  isplitl [TGT]
  · iexact TGT
  · iintro ST
    icases ST with ⟨SRC, TGT⟩
    ispecialize CLOSE $$ %(some v')
    iapply CLOSE
    · ipure_intro
      exact Or.inr rfl
    · isplitl [SRC]
      · iexact SRC
      · iexact TGT

@[rocq_alias state_eq_get]
theorem state_eq_get [STATE : stateGS «Σ»] (S : GSet String) (k : key)
    (IN : k.scope ∈ S) :
    state_eq S STATE ⊢ iprop(
      ∃ ov, state_cell_src k ov ∗ state_cell_tgt k ov ∗
        (state_cell_src k ov ∗ state_cell_tgt k ov -∗ state_eq S STATE)) := by
  iintro EQ
  ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ := state_eq_acc S k IN $$ EQ
  iexists ov
  isplitl [SRC]
  · iexact SRC
  isplitl [TGT]
  · iexact TGT
  · iintro ST
    ispecialize CLOSE $$ %ov
    iapply CLOSE
    · ipure_intro
      exact Or.inl rfl
    · iexact ST

@[rocq_alias state_eq_init]
theorem state_eq_init [STATE : stateGS «Σ»] (S : GSet String)
    (st_src st_tgt : GMap key (Option (Any.t.{g})))
    (EQ : state_slice S st_src = state_slice S st_tgt) :
    ⊢@{iProp «Σ»} iprop(state_init_src S st_src STATE -∗
      state_init_tgt S st_tgt STATE -∗
      state_eq S STATE) := by
  iintro SRC TGT
  iunfold state_eq
  iexists st_src, st_tgt
  isplitl []
  · ipure_intro
    exact EQ
  · isplitl [SRC]
    · iexact SRC
    · iexact TGT

@[rocq_alias state_eq_init_same]
theorem state_eq_init_same [STATE : stateGS «Σ»] (S : GSet String)
    (st : GMap key (Option (Any.t.{g}))) :
    ⊢@{iProp «Σ»} iprop(state_init_src S st STATE -∗
      state_init_tgt S st STATE -∗
      state_eq S STATE) := by
  iapply state_eq_init
  rfl

end STATE_EQ

section ISIM_REFL

universe ug r

variable {Γ : HRA.{ug+1}}
variable {«Σ» : GRA.{ug+1}}
variable [α : GAT.t.{ug+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{ug+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]
variable [STATE : stateGS «Σ»]

/-- Reflexivity of the Iris-level simulation relation. -/
@[rocq_alias isim_refl]
theorem isim_refl
    (g : isim_rel.{ug,r,r} «Σ»)
    (Ist : iProp «Σ»)
    (fl_src fl_tgt : GMap fname (fbody.{ug} «Σ»))
    (msk : emask.{ug} «Σ») (ps pt : Bool) {R : Type r}
    (it : itree (crisE.{ug} «Σ») R) :
    (∀ k v',
      msk EventUnit.{ug}
        (subevent (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
          EventUnit.{ug} (pgE.SPut k v')) = true →
      Ist ⊢ iprop(∃ ov,
        state_cell_src k ov ∗ state_cell_tgt k ov ∗
          (points_to_src k v' ∗ points_to_tgt k v' -∗ Ist))) →
    (∀ k,
      msk Any.t.{ug}
        (subevent (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
          Any.t.{ug} (pgE.SGet k)) = true →
      Ist ⊢ iprop(∃ ov,
        state_cell_src k ov ∗ state_cell_tgt k ov ∗
          (state_cell_src k ov ∗ state_cell_tgt k ov -∗ Ist))) →
    Ist ⊢
      isim (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) g (ist_with_eq Ist) ps pt
        (SB.sandbox msk it) (SB.sandbox msk it) := by
  intro Hset Hget
  let A : Type _ := Bool × Bool × itree (crisE.{ug} «Σ») R
  let P : A → iProp «Σ» := fun _ => Ist
  refine (isim_coind (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) g (A := A) (P := P)
    (RsA := fun _ => R) (RtA := fun _ => R)
    (RRA := fun _ => ist_with_eq Ist)
    (psA := fun a => a.2.1) (ptA := fun a => a.1)
    (srcA := fun a => SB.sandbox msk a.2.2)
    (tgtA := fun a => SB.sandbox msk a.2.2)
    ?_ (pt, ps, it))
  intro g0 _ CIH a
  rcases a with ⟨pt, ps, it⟩
  dsimp only [P]
  iintro IST
  rcases case_itrH (R := R) it with ⟨v, Hit⟩ | ⟨it_tau, Hit⟩ | Hrest
  · subst it
    cNormS
    cNormT
    istep
    iunfold ist_with_eq
    isplitl []
    · ipure_intro
      rfl
    · iexact IST
  · subst it
    cNormS
    cNormT
    istep_s
    istep_t
    iapply isim_progress
    iapply (CIH (false, false, it_tau))
    iexact IST
  · rcases Hrest with ⟨P0, it', Hit⟩ | Hrest
    · subst it
      cNormT
      cNormS
      let ev :=
        subevent (E := agE.{ug} «Σ») (F := crisE.{ug} «Σ»)
          EventUnit.{ug} (agE.Assume P0)
      by_cases Hmsk :
          (msk EventUnit.{ug} ev || SB.msk_default EventUnit.{ug} ev) = true
      · simp [ev, SB.msk_default] at Hmsk
        simp only [ev, Hmsk, ite_true]
        istep_s
        iforce_t
        isplitl [ASM]
        · iexact ASM
        · iapply isim_progress
          iapply (CIH (false, false, it'))
          iexact IST
      · have Hfail :
            (msk EventUnit.{ug} ev || SB.msk_default EventUnit.{ug} ev) = false := by
          cases h :
              (msk EventUnit.{ug} ev || SB.msk_default EventUnit.{ug} ev) <;>
            simp_all
        simp [ev, SB.msk_default] at Hfail
        simp only [ev, Hfail, Bool.false_eq_true, ite_false]
        istep_s
        exact False.elim _q.down.down
    · rcases Hrest with ⟨a, ktr, Hit⟩ | Hrest
      · subst it
        cNormT
        cNormS
        istep_s
        iforce_t
        isplitl [ASM]
        · iexact ASM
        · iapply isim_progress
          iapply (CIH (false, false, ktr PUnit.unit))
          iexact IST
      · rcases Hrest with ⟨P1, it'', Hit⟩ | Hrest
        · subst it
          cNormS
          cNormT
          istep_t
          iforce_s
          isplitl [GRT]
          · iexact GRT
          · iapply isim_progress
            iapply (CIH (false, false, it''))
            iexact IST
        · rcases Hrest with ⟨V, c, ktr, Hit⟩ | Hrest
          · subst it
            cases c with
            | Call fn arg =>
                cNormT
                cNormS
                let ev :=
                  subevent (E := callE.{ug}) (F := crisE.{ug} «Σ»)
                    Any.t.{ug} (callE.Call fn arg)
                by_cases Hmsk :
                    (msk Any.t.{ug} ev || SB.msk_default Any.t.{ug} ev) = true
                · simp [ev, SB.msk_default] at Hmsk
                  simp only [ev, Hmsk, ite_true]
                  icall [IST] as (vret) IST
                  iapply isim_progress
                  iapply (CIH (false, false, ktr vret))
                  iexact IST
                · have Hfail :
                      (msk Any.t.{ug} ev || SB.msk_default Any.t.{ug} ev) = false := by
                    cases h :
                        (msk Any.t.{ug} ev || SB.msk_default Any.t.{ug} ev) <;>
                      simp_all
                  simp [ev, SB.msk_default] at Hfail
                  simp only [ev, Hfail, Bool.false_eq_true, ite_false]
                  istep_s
                  exact False.elim _q.down.down
            | Spawn fn arg =>
                cNormT
                cNormS
                let ev :=
                  subevent (E := callE.{ug}) (F := crisE.{ug} «Σ»)
                    EventNat.{ug} (callE.Spawn fn arg)
                by_cases Hmsk :
                    (msk EventNat.{ug} ev || SB.msk_default EventNat.{ug} ev) = true
                · simp [ev, SB.msk_default] at Hmsk
                  simp only [ev, Hmsk, ite_true]
                  istep as (tid)
                  iapply isim_progress
                  iapply (CIH (false, false, ktr tid))
                  iexact IST
                · have Hfail :
                      (msk EventNat.{ug} ev || SB.msk_default EventNat.{ug} ev) =
                        false := by
                    cases h :
                        (msk EventNat.{ug} ev || SB.msk_default EventNat.{ug} ev) <;>
                      simp_all
                  simp [ev, SB.msk_default] at Hfail
                  simp only [ev, Hfail, Bool.false_eq_true, ite_false]
                  istep_s
                  exact False.elim _q.down.down
            | Yield tid =>
                cNormT
                cNormS
                let ev :=
                  subevent (E := callE.{ug}) (F := crisE.{ug} «Σ»)
                    EventUnit.{ug} (callE.Yield tid)
                by_cases Hmsk :
                    (msk EventUnit.{ug} ev || SB.msk_default EventUnit.{ug} ev) = true
                · simp [ev, SB.msk_default] at Hmsk
                  simp only [ev, Hmsk, ite_true]
                  iyield [IST] IST
                  iapply isim_progress
                  iapply (CIH (false, false, ktr PUnit.unit))
                  iexact IST
                · have Hfail :
                      (msk EventUnit.{ug} ev || SB.msk_default EventUnit.{ug} ev) =
                        false := by
                    cases h :
                        (msk EventUnit.{ug} ev || SB.msk_default EventUnit.{ug} ev) <;>
                      simp_all
                  simp [ev, SB.msk_default] at Hfail
                  simp only [ev, Hfail, Bool.false_eq_true, ite_false]
                  istep_s
                  exact False.elim _q.down.down
            | GetTid =>
                cNormT
                cNormS
                let ev :=
                  subevent (E := callE.{ug}) (F := crisE.{ug} «Σ»)
                    EventNat.{ug} callE.GetTid
                by_cases Hmsk :
                    (msk EventNat.{ug} ev || SB.msk_default EventNat.{ug} ev) = true
                · simp [ev, SB.msk_default] at Hmsk
                  simp only [ev, Hmsk, ite_true]
                  istep as (tid)
                  iapply isim_progress
                  iapply (CIH (false, false, ktr tid))
                  iexact IST
                · have Hfail :
                      (msk EventNat.{ug} ev || SB.msk_default EventNat.{ug} ev) =
                        false := by
                    cases h :
                        (msk EventNat.{ug} ev || SB.msk_default EventNat.{ug} ev) <;>
                      simp_all
                  simp [ev, SB.msk_default] at Hfail
                  simp only [ev, Hfail, Bool.false_eq_true, ite_false]
                  istep_s
                  exact False.elim _q.down.down
          · rcases Hrest with ⟨V, s, ktr, Hit⟩ | Hrest
            · subst it
              cases s with
              | SPut k v =>
                  cNormT
                  cNormS
                  let ev :=
                    subevent (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
                      EventUnit.{ug} (pgE.SPut k v)
                  by_cases Hmsk :
                      (msk EventUnit.{ug} ev || SB.msk_default EventUnit.{ug} ev) =
                        true
                  · simp [ev, SB.msk_default] at Hmsk
                    simp only [ev, Hmsk, ite_true]
                    cNormS
                    cNormT
                    have Hdirect : msk EventUnit.{ug} ev = true := by
                      simpa [ev, SB.msk_default, subevent_pg_cris_eq] using Hmsk
                    ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ := Hset k v Hdirect $$ IST
                    cases ov with
                    | some v0 =>
                        iunfold state_cell_src in SRC
                        iunfold state_cell_tgt in TGT
                        iapply (isim_sput_src
                          (k_src := fun u => SB.sandbox msk (ktr u)))
                        isplitl [SRC]
                        · iexact SRC
                        · iintro SRC
                          iapply (isim_sput_tgt
                            (k_tgt := fun u => SB.sandbox msk (ktr u)))
                          isplitl [TGT]
                          · iexact TGT
                          · iintro TGT
                            iapply isim_progress
                            iapply (CIH (false, false, ktr PUnit.unit))
                            iapply CLOSE
                            isplitl [SRC]
                            · iexact SRC
                            · iexact TGT
                    | none =>
                        iunfold state_cell_src in SRC
                        iunfold state_cell_tgt in TGT
                        iapply (isim_sput_src_uninit
                          (k_src := fun u => SB.sandbox msk (ktr u)))
                        isplitl [SRC]
                        · iexact SRC
                        · iintro SRC
                          iapply (isim_sput_tgt_uninit
                            (k_tgt := fun u => SB.sandbox msk (ktr u)))
                          isplitl [TGT]
                          · iexact TGT
                          · iintro TGT
                            iapply isim_progress
                            iapply (CIH (false, false, ktr PUnit.unit))
                            iapply CLOSE
                            isplitl [SRC]
                            · iexact SRC
                            · iexact TGT
                  · have Hfail :
                        (msk EventUnit.{ug} ev || SB.msk_default EventUnit.{ug} ev) =
                          false := by
                      cases h :
                          (msk EventUnit.{ug} ev || SB.msk_default EventUnit.{ug} ev) <;>
                        simp_all
                    simp [ev, SB.msk_default] at Hfail
                    simp only [ev, Hfail, Bool.false_eq_true, ite_false]
                    istep_s
                    exact False.elim _q.down.down
              | SGet k =>
                  cNormT
                  cNormS
                  let ev :=
                    subevent (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
                      Any.t.{ug} (pgE.SGet k)
                  by_cases Hmsk :
                      (msk Any.t.{ug} ev || SB.msk_default Any.t.{ug} ev) = true
                  · simp [ev, SB.msk_default] at Hmsk
                    simp only [ev, Hmsk, ite_true]
                    cNormS
                    cNormT
                    have Hdirect : msk Any.t.{ug} ev = true := by
                      simpa [ev, SB.msk_default, subevent_pg_cris_eq] using Hmsk
                    ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ := Hget k Hdirect $$ IST
                    cases ov with
                    | some v =>
                        iunfold state_cell_src in SRC
                        iunfold state_cell_tgt in TGT
                        iapply isim_sget_src
                        isplitl [SRC]
                        · iexact SRC
                        · iintro SRC
                          iapply isim_sget_tgt
                          isplitl [TGT]
                          · iexact TGT
                          · iintro TGT
                            iapply isim_progress
                            iapply (CIH (false, false, ktr v))
                            iapply CLOSE
                            isplitl [SRC]
                            · iexact SRC
                            · iexact TGT
                    | none =>
                        iunfold state_cell_src in SRC
                        iunfold state_cell_tgt in TGT
                        let unitAny : Any.t.{ug} :=
                          Any.upcast (T := ULift.{ug,0} Unit) (ULift.up ())
                        iapply isim_sget_src_uninit
                        isplitl [SRC]
                        · iexact SRC
                        · iintro SRC
                          iapply isim_sget_tgt_uninit
                          isplitl [TGT]
                          · iexact TGT
                          · iintro TGT
                            iapply isim_progress
                            iapply (CIH (false, false, ktr unitAny))
                            iapply CLOSE
                            isplitl [SRC]
                            · iexact SRC
                            · iexact TGT
                  · have Hfail :
                        (msk Any.t.{ug} ev || SB.msk_default Any.t.{ug} ev) = false := by
                      cases h :
                          (msk Any.t.{ug} ev || SB.msk_default Any.t.{ug} ev) <;>
                        simp_all
                    simp [ev, SB.msk_default] at Hfail
                    simp only [ev, Hfail, Bool.false_eq_true, ite_false]
                    istep_s
                    exact False.elim _q.down.down
            · rcases Hrest with ⟨V, e, ktr, Hit⟩
              subst it
              cases e with
              | Choose =>
                  cNormT
                  cNormS
                  istep_t
                  iforce_s _q
                  iapply isim_progress
                  iapply (CIH (false, false, ktr _q))
                  iexact IST
              | Take =>
                  cNormT
                  cNormS
                  let ev :=
                    subevent (E := coreE.{ug}) (F := crisE.{ug} «Σ»)
                      V (coreE.Take V)
                  by_cases Hmsk : (msk V ev || SB.msk_default V ev) = true
                  · simp only [ev, Hmsk, ite_true]
                    cNormS
                    cNormT
                    istep_s
                    iforce_t _q
                    iapply isim_progress
                    iapply (CIH (false, false, ktr _q))
                    iexact IST
                  · have Hfail : (msk V ev || SB.msk_default V ev) = false := by
                      cases h : (msk V ev || SB.msk_default V ev) <;> simp_all
                    simp only [ev, Hfail, Bool.false_eq_true, ite_false]
                    istep_s
                    exact False.elim _q.down.down
              | IO fn arg =>
                  cNormT
                  cNormS
                  let ev :=
                    subevent (E := coreE.{ug}) (F := crisE.{ug} «Σ»)
                      V (coreE.IO (I := V) fn arg)
                  by_cases Hmsk : (msk V ev || SB.msk_default V ev) = true
                  · simp [ev, SB.msk_default] at Hmsk
                    simp only [ev, Hmsk, ite_true]
                    cNormS
                    cNormT
                    istep as (ret)
                    iapply isim_progress
                    iapply (CIH (false, false, ktr ret))
                    iexact IST
                  · have Hfail : (msk V ev || SB.msk_default V ev) = false := by
                      cases h : (msk V ev || SB.msk_default V ev) <;> simp_all
                    simp [ev, SB.msk_default] at Hfail
                    simp only [ev, Hfail, Bool.false_eq_true, ite_false]
                    istep_s
                    exact False.elim _q.down.down

end ISIM_REFL

section ISIM_MODULE_REFL

universe ug

variable {Γ : HRA.{ug+1}}
variable {«Σ» : GRA.{ug+1}}
variable [α : GAT.t.{ug+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{ug+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]

@[rocq_alias ISim_init_ist_refl]
theorem ISim_init_ist_refl [STATE : stateGS «Σ»] (M : Mod.t.{ug} «Σ») :
    ⊢@{iProp «Σ»} ISim.init_ist M M (IstEq M) := by
  iunfold ISim.init_ist
  iintro %WF
  isplitl []
  · ipure_intro
    exact List.Subperm.refl (Mod.scopes M)
  · iintro SRC TGT
    ihave EQ := (state_eq_init_same (STATE := STATE)
      (LawfulSet.ofList (Mod.scopes M)) (Mod.initial_st M)) $$ SRC TGT
    iunfold IstEq
    iexact EQ

@[rocq_alias ISim_sim_funs_refl]
theorem ISim_sim_funs_refl [STATE : stateGS «Σ»] (ctx : contextuality) (M : Mod.t.{ug} «Σ») :
    ⊢@{iProp «Σ»} ISim.sim_funs ctx M M (IstEq M) M M := by
  iunfold ISim.sim_funs
  iintro %WF
  isplitl []
  · ipure_intro
    exact ⟨WF.wf_fns, fun _ h => h⟩
  · iintro %fn %Hfn
    iunfold ISim.sim_fun
    iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
    have IN : fn ∈ FinMapDom.dom (sandbox_fnsemmap (Mod.fnsems M)) := by
      rw [dom_sandbox_fnsemmap _ WFS.wf_fns]
      exact Hfn
    rw [ISim.fnsem_ext_lookup _ _ _ _ EXTS IN, sandbox_fnsemmap_lookup] at Hfs
    cases Hc : PartialMap.get? (Mod.fnsems M) fn with
    | none => simp [Hc] at Hfs
    | some opt =>
        cases opt with
        | none => simp [Hc] at Hfs
        | some kb =>
            rcases kb with ⟨fmsk, fbdy⟩
            simp [Hc] at Hfs
            subst fs
            have Hlookup :
                PartialMap.get? (omap_id (Mod.fnsems M)) fn = some (fmsk, fbdy) := by
              rw [lookup_omap_id, Hc]
              rfl
            have HSCOPE := Mod.well_scoped_fns M fn (fmsk, fbdy) Hlookup
            rcases HSCOPE with ⟨HPUT, HGET⟩
            iexists SB.sandbox_body (fmsk, fbdy)
            isplitl []
            · ipure_intro
              apply ISim.fnsem_ext_subseteq _ _ _ EXTT fn
              rw [sandbox_fnsemmap_lookup, Hc]
              rfl
            · iunfold isim_fsem
              iintro !# %arg IST _
              iunfold SB.sandbox_body
              iapply (isim_refl (STATE := STATE))
              · intro k v Hmsk
                unfold IstEq
                iapply state_eq_put
                rw [← LawfulSet.mem_ofList]
                exact HPUT k v Hmsk
              · intro k Hmsk
                unfold IstEq
                iapply state_eq_get
                rw [← LawfulSet.mem_ofList]
                exact HGET k Hmsk
              · iexact IST

@[rocq_alias ISim_refl]
theorem ISim_refl (ctx : contextuality) (M : Mod.t.{ug} «Σ») :
    ⊢@{iProp «Σ»} ISim.t ctx M M := by
  iunfold ISim.t
  iintro %STATE
  iexists (IstEq (STATE := STATE) M)
  isplitl []
  · iapply ISim_init_ist_refl
  · iapply ISim_sim_funs_refl

end ISIM_MODULE_REFL

section STATE_EQ_RULES

universe ug rs rt

variable {Γ : HRA.{ug+1}}
variable {«Σ» : GRA.{ug+1}}
variable [α : GAT.t.{ug+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{ug+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG Γ «Σ» α β τ]
variable [STATE : stateGS «Σ»]

@[rocq_alias isim_sput_eq]
theorem isim_sput_eq
    (fl_s fl_t : GMap fname (fbody.{ug} «Σ»))
    (S : GSet String) (g : isim_rel.{ug,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{ug,rs,rt} «Σ» Rs Rt) (ps pt : Bool)
    (k : key) (v' : Any.t.{ug})
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») Rs)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») Rt)
    (IN : k.scope ∈ S) :
    iprop(state_eq S STATE ∗
      (state_eq S STATE -∗
        isim (fl_src := fl_s) (fl_tgt := fl_t)
          (Ist := state_eq S STATE) g RR true true
          (k_s PUnit.unit) (k_t PUnit.unit))) ⊢
    isim (fl_src := fl_s) (fl_tgt := fl_t)
      (Ist := state_eq S STATE) g RR ps pt
      (u <- trigger (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
        EventUnit.{ug} (pgE.SPut k v') ;; k_s u)
      (u <- trigger (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
        EventUnit.{ug} (pgE.SPut k v') ;; k_t u) := by
  iintro ⟨EQ, SIM⟩
  cNormS
  cNormT
  ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ := state_eq_put S k v' IN $$ EQ
  cases ov with
  | some v =>
      iunfold state_cell_src in SRC
      iunfold state_cell_tgt in TGT
      iapply isim_sput_src
      isplitl [SRC]
      · iexact SRC
      · iintro SRC
        iapply isim_sput_tgt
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
      iapply isim_sput_src_uninit
      isplitl [SRC]
      · iexact SRC
      · iintro SRC
        iapply isim_sput_tgt_uninit
        isplitl [TGT]
        · iexact TGT
        · iintro TGT
          iapply SIM
          iapply CLOSE
          isplitl [SRC]
          · iexact SRC
          · iexact TGT

@[rocq_alias isim_sget_eq]
theorem isim_sget_eq
    (fl_s fl_t : GMap fname (fbody.{ug} «Σ»))
    (S : GSet String) (g : isim_rel.{ug,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{ug,rs,rt} «Σ» Rs Rt) (ps pt : Bool)
    (k : key)
    (k_s : Any.t.{ug} → itree (crisE.{ug} «Σ») Rs)
    (k_t : Any.t.{ug} → itree (crisE.{ug} «Σ») Rt)
    (IN : k.scope ∈ S) :
    iprop(state_eq S STATE ∗
      (∀ v, state_eq S STATE -∗
        isim (fl_src := fl_s) (fl_tgt := fl_t)
          (Ist := state_eq S STATE) g RR true true (k_s v) (k_t v))) ⊢
    isim (fl_src := fl_s) (fl_tgt := fl_t)
      (Ist := state_eq S STATE) g RR ps pt
      (v <- trigger (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
        Any.t.{ug} (pgE.SGet k) ;; k_s v)
      (v <- trigger (E := pgE.{ug}) (F := crisE.{ug} «Σ»)
        Any.t.{ug} (pgE.SGet k) ;; k_t v) := by
  iintro ⟨EQ, SIM⟩
  cNormS
  cNormT
  ihave ⟨%ov, ⟨SRC, ⟨TGT, CLOSE⟩⟩⟩ := state_eq_get S k IN $$ EQ
  cases ov with
  | some v =>
      iunfold state_cell_src in SRC
      iunfold state_cell_tgt in TGT
      iapply isim_sget_src
      isplitl [SRC]
      · iexact SRC
      · iintro SRC
        iapply isim_sget_tgt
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
      iapply isim_sget_src_uninit
      isplitl [SRC]
      · iexact SRC
      · iintro SRC
        iapply isim_sget_tgt_uninit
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
