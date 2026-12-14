/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.ISimRefl
public import CRIS.Simulations.CtxRefine.MainAdequacy
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! Narrowing a source event mask preserves refinement. The state-access premises
use Lean's shared ownership invariant. Port of `proofmode/ClightPlusMaskProof.v`.
-/
namespace ClightPlus
open CRIS itreeS Iris BI CMRA Iris.Std
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra
set_option linter.unusedVariables false

private theorem mask_default_sub {«Σ» : GRA.{ug+1}}
    (ms mt : emask.{ug} «Σ») (SUB : msk_sub ms mt) (X) (e : crisE.{ug} «Σ» X)
    (H : (ms X e || SB.msk_default X e) = true) :
    (mt X e || SB.msk_default X e) = true := by
  cases Hs : ms X e <;> cases Hd : SB.msk_default X e <;> simp_all [SUB X e]

section
universe ug r
variable {Γ : HRA.{ug+1}} {«Σ» : GRA.{ug+1}}
variable [α : GAT.t.{ug+1}] [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{ug+1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]
variable [STATE : stateGS «Σ»]

theorem isim_mask_weaken
    (g : isim_rel.{ug,r,r} «Σ»)
    (ctx : contextuality) (Ist : iProp «Σ»)
    (fl_src fl_tgt : GMap fname (Option (fbody.{ug} «Σ»)))
    (msk mt : emask.{ug} «Σ») (SUB : msk_sub msk mt) (ps pt : Bool) {R : Type r}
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
      isim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) g (ist_with_eq Ist) ps pt
        (SB.sandbox msk it) (SB.sandbox mt it) := by
  intro Hset Hget
  let A : Type _ := Bool × Bool × itree (crisE.{ug} «Σ») R
  let P : A → iProp «Σ» := fun _ => Ist
  refine (isim_coind (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) g (A := A) (P := P)
    (RsA := fun _ => R) (RtA := fun _ => R)
    (RRA := fun _ => ist_with_eq Ist)
    (psA := fun a => a.2.1) (ptA := fun a => a.1)
    (srcA := fun a => SB.sandbox msk a.2.2)
    (tgtA := fun a => SB.sandbox mt a.2.2)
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
        have Hmt := mask_default_sub msk mt SUB _ ev (by simpa [ev, SB.msk_default] using Hmsk)
        simp [ev, SB.msk_default] at Hmt
        simp only [ev, Hmsk, Hmt, if_true]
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
        simp only [ev, Hfail, Bool.false_eq_true, if_false]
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
                  have Hmt := mask_default_sub msk mt SUB _ ev (by simpa [ev, SB.msk_default] using Hmsk)
                  simp [ev, SB.msk_default] at Hmt
                  simp only [ev, Hmsk, Hmt, if_true]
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
                  simp only [ev, Hfail, Bool.false_eq_true, if_false]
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
                  have Hmt := mask_default_sub msk mt SUB _ ev (by simpa [ev, SB.msk_default] using Hmsk)
                  simp [ev, SB.msk_default] at Hmt
                  simp only [ev, Hmsk, Hmt, if_true]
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
                  simp only [ev, Hfail, Bool.false_eq_true, if_false]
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
                  have Hmt := mask_default_sub msk mt SUB _ ev (by simpa [ev, SB.msk_default] using Hmsk)
                  simp [ev, SB.msk_default] at Hmt
                  simp only [ev, Hmsk, Hmt, if_true]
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
                  simp only [ev, Hfail, Bool.false_eq_true, if_false]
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
                  have Hmt := mask_default_sub msk mt SUB _ ev (by simpa [ev, SB.msk_default] using Hmsk)
                  simp [ev, SB.msk_default] at Hmt
                  simp only [ev, Hmsk, Hmt, if_true]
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
                  simp only [ev, Hfail, Bool.false_eq_true, if_false]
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
                    have Hmt := mask_default_sub msk mt SUB _ ev (by simpa [ev, SB.msk_default] using Hmsk)
                    simp [ev, SB.msk_default] at Hmt
                    simp only [ev, Hmsk, Hmt, if_true]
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
                            (k_tgt := fun u => SB.sandbox mt (ktr u)))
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
                            (k_tgt := fun u => SB.sandbox mt (ktr u)))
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
                    simp only [ev, Hfail, Bool.false_eq_true, if_false]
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
                    have Hmt := mask_default_sub msk mt SUB _ ev (by simpa [ev, SB.msk_default] using Hmsk)
                    simp [ev, SB.msk_default] at Hmt
                    simp only [ev, Hmsk, Hmt, if_true]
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
                    simp only [ev, Hfail, Bool.false_eq_true, if_false]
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
                  · have Hmt := mask_default_sub msk mt SUB _ ev (by simpa [ev, SB.msk_default] using Hmsk)
                    simp only [ev, Hmsk, Hmt, if_true]
                    cNormS
                    cNormT
                    istep_s
                    iforce_t _q
                    iapply isim_progress
                    iapply (CIH (false, false, ktr _q))
                    iexact IST
                  · have Hfail : (msk V ev || SB.msk_default V ev) = false := by
                      cases h : (msk V ev || SB.msk_default V ev) <;> simp_all
                    simp only [ev, Hfail, Bool.false_eq_true, if_false]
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
                    have Hmt := mask_default_sub msk mt SUB _ ev (by simpa [ev, SB.msk_default] using Hmsk)
                    simp [ev, SB.msk_default] at Hmt
                    simp only [ev, Hmsk, Hmt, if_true]
                    cNormS
                    cNormT
                    istep as (ret)
                    iapply isim_progress
                    iapply (CIH (false, false, ktr ret))
                    iexact IST
                  · have Hfail : (msk V ev || SB.msk_default V ev) = false := by
                      cases h : (msk V ev || SB.msk_default V ev) <;> simp_all
                    simp [ev, SB.msk_default] at Hfail
                    simp only [ev, Hfail, Bool.false_eq_true, if_false]
                    istep_s
                    exact False.elim _q.down.down

end

/-- The executable mask is contained in the proof mask on the same state scopes. -/
theorem real_scope_sub {«Σ» : GRA.{g+1}} (scopes : List String) :
    msk_sub (msk_real (msk_scp scopes (msk_true («Σ» := «Σ»))))
      (msk_scp scopes msk_true) := by
  intro X e H
  cases e with
  | inl1 a => cases a <;> simpa [msk_real] using H
  | inr1 e =>
    cases e with
    | inl1 c => exact H
    | inr1 e =>
      cases e with
      | inl1 p => exact H
      | inr1 c => cases c <;> simp_all [msk_real, msk_scp, msk_true]

section
universe ug
variable {Γ : HRA.{ug+1}} {«Σ» : GRA.{ug+1}}
variable {α : GAT.t.{ug+1}} {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{ug+1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG0 : crisG Γ «Σ» α β τ]

include τ crisG0 in
/-- Equal bodies with narrower source masks give contextual refinement. -/
theorem mask_refinement (source target : Mod.t.{ug} «Σ»)
    (SCOPES : source.scopes = target.scopes)
    (INITIAL : source.initial_st = target.initial_st)
    (ENTRIES : ∀ fn entry, PartialMap.get? source.fnsems fn = some entry →
      ∃ ms mt body, entry = some (ms, body) ∧
        PartialMap.get? target.fnsems fn = some (some (mt, body)) ∧ msk_sub ms mt) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (β := β) target source := by
  iapply main_adequacy (Γ := Γ) (β := β) (τ := τ) target source (IstEq source)
  iunfold ISim.t
  isplitl []
  · iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      change source.scopes.Subperm target.scopes
      rw [SCOPES]
    · iintro %STATE SRC TGT
      iunfold IstEq
      simp only [Mod.scopes, Mod.initial_st, ← SCOPES, ← INITIAL]
      ihave EQ := (state_eq_init_same (STATE := STATE)
        (LawfulSet.ofList source.scopes) source.initial_st) $$ SRC TGT
      iexact EQ
  · iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · intro fn entry H
        obtain ⟨ms, mt, body, rfl, _, _⟩ := ENTRIES fn entry H
        rfl
      · intro fn H
        change (PartialMap.get? source.fnsems fn).isSome = true at H
        obtain ⟨entry, E⟩ := Option.isSome_iff_exists.mp H
        obtain ⟨ms, mt, body, _, T, _⟩ := ENTRIES fn entry E
        exact Iris.Std.elem_of_dom_2 T
    · iintro %fn %Hfn
      iunfold ISim.sim_fun
      iintro %STATE %WFS %WFT %fs %Hfs
      rw [sandbox_fnsemmap_lookup] at Hfs
      cases E : PartialMap.get? source.fnsems fn with
      | none => simp [E] at Hfs
      | some entry =>
        obtain ⟨ms, mt, body, rfl, T, SUB⟩ := ENTRIES fn entry E
        simp only [E, Option.map, Option.some.injEq] at Hfs
        subst fs
        have Hlookup : PartialMap.get? (omap_id source.fnsems) fn =
            some (ms, body) := by rw [lookup_omap_id, E]; rfl
        obtain ⟨HPUT, HGET⟩ := Mod.well_scoped_fns source fn (ms, body) Hlookup
        iexists SB.sandbox_body (mt, body)
        isplitl []
        · ipure_intro
          rw [sandbox_fnsemmap_lookup, T]
          rfl
        · iunfold isim_fsem
          iintro !# %arg IST _
          iunfold SB.sandbox_body
          iapply isim_mask_weaken (msk := ms) (mt := mt) (SUB := SUB)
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
end
end ClightPlus
