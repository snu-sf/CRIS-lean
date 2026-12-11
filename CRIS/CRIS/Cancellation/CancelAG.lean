/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.ElimRel
public import CRIS.Simulations.GSim.GSimAux
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Cancellation for assume/guarantee events

Lean port of `theories/cancellation/CancelAG.v`.
-/

set_option linter.unusedVariables false

universe g

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

noncomputable section

private theorem list_set_eq_self_of_getElem? {α : Type u} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) :
    l.set i a = l := by
  revert i
  induction l with
  | nil =>
      intro i h
      cases i <;> simp at h
  | cons x xs ih =>
      intro i h
      cases i with
      | zero =>
          simp at h
          cases h
          simp
      | succ i =>
          simp at h
          simp [List.set, ih h]

private theorem triggerAg_assume_bind {«Σ» : GRA.{g+1}} (P : iProp «Σ»)
    (ktr : EventUnit.{g} → crisAnyThread.{g} «Σ») :
    ITree.bind (ElimRel.triggerAg («Σ» := «Σ») (agE.Assume P)) ktr =
      crisAssume P (fun _ => ktr PUnit.unit) := by
  unfold ElimRel.triggerAg crisAssume
  congr

private theorem triggerAg_assumeRes_bind {«Σ» : GRA.{g+1}} (res : GRAUR «Σ»)
    (ktr : EventUnit.{g} → crisAnyThread.{g} «Σ») :
    ITree.bind (ElimRel.triggerAg («Σ» := «Σ») (agE.AssumeRes res)) ktr =
      crisAssumeRes res (fun _ => ktr PUnit.unit) := by
  unfold ElimRel.triggerAg crisAssumeRes
  congr

private theorem triggerAg_guarantee_bind {«Σ» : GRA.{g+1}} (P : iProp «Σ»)
    (ktr : EventUnit.{g} → crisAnyThread.{g} «Σ») :
    ITree.bind (ElimRel.triggerAg («Σ» := «Σ») (agE.Guarantee P)) ktr =
      crisGuarantee P (fun _ => ktr PUnit.unit) := by
  unfold ElimRel.triggerAg crisGuarantee
  congr

@[rocq_alias cancel_ag]
theorem cancel_ag
    {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ»)
    {X : Type (g+1)} (ev : agE.{g} «Σ» X) :
    CANCEL_GOAL (Γ := Γ) (α := α) (β := β) md sp
      X (ElimRel.triggerAg («Σ» := «Σ») ev)
      (ElimRel.triggerAg («Σ» := «Σ») ev) := by
  unfold CANCEL_GOAL
  intro r_i r_s r_t rs_diff srcs tgts cid st ps pt ktrS ktrT Qo r WFS VP CIH KEY EQLEN
    EQLEN2 REL WFR WFST RS LEN x0 x1 x2 «RET» KTR
  cases ev with
  | Assume P =>
      have Hsrc :
          srcs[cid]? = some
            (⇓cris (crisAssume P (fun _ => ktrS PUnit.unit))) := by
        simpa [triggerAg_assume_bind] using x0
      refine gsim_Assume_src (Hi := Hsrc) ?_
      intro res2 Hres2
      rcases Own_bupd_split (a := res2) (P := P) (Q := Own r_s)
          Hres2.2 Hres2.1 with
        ⟨res21, res22, Hres2split, Hres21, Hres22, Hres_valid⟩
      have Htgt :
          tgts[cid]? = some
            (⇓cris (crisAssume P (fun _ =>
              ITree.bind (ktrT PUnit.unit) (fun vret : Any.t.{g} =>
                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))) := by
        simpa [triggerAg_assume_bind] using x1
      refine gsim_Assume_tgt (Hi := Htgt) ?_
      refine ⟨r_t • res21, ?_, ?_, ?_⟩
      · apply Own_wand_valid (a1 := res2)
        · iintro Hres2Own
          imod Hres2split $$ Hres2Own with ⟨Hres21Own, Hres22Own⟩
          ihave HrsOwn := Hres22 $$ Hres22Own
          imod RS $$ HrsOwn with ⟨Hdiff, HrtOwn, Htid, Hyield⟩
          imodintro
          rw [Own_op]
          isplitl [HrtOwn]
          · iexact HrtOwn
          · iexact Hres21Own
        · exact Hres2.1
      · rw [Own_op]
        iintro ⟨HrtOwn, Hres21Own⟩
        imodintro
        isplitl [Hres21Own]
        · iapply Hres21
          iexact Hres21Own
        · iexact HrtOwn
      · have HrsSet : rs_diff.set cid (cUnit «Σ») = rs_diff :=
          list_set_eq_self_of_getElem? x2
        have HKEYown :
            (Own res2 : iProp «Σ») ⊢
              |==> ((ownsList («Σ» := «Σ») (rs_diff.set cid (cUnit «Σ»))) ∗
                Own (r_t • res21) ∗ (TIDAUTH cid) ∗
                  (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length)) := by
          rw [HrsSet]
          iintro Hres2Own
          imod Hres2split $$ Hres2Own with ⟨Hres21Own, Hres22Own⟩
          ihave HrsOwn := Hres22 $$ Hres22Own
          imod RS $$ HrsOwn with ⟨Hdiff, HrtOwn, Htid, Hyield⟩
          imodintro
          rw [Own_op]
          isplitl [Hdiff]
          · iexact Hdiff
          · isplitl [HrtOwn Hres21Own]
            · isplitl [HrtOwn]
              · iexact HrtOwn
              · iexact Hres21Own
            · isplitl [Htid]
              · iexact Htid
              · iexact Hyield
        refine KEY (⇓cris (ktrS PUnit.unit))
          (⇓cris (ITree.bind (ktrT PUnit.unit)
            (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
          st res2 (r_t • res21) (cUnit «Σ») Hres2.1 WFST HKEYown LEN ?_
        exact thread_rel.thread_rel_body (Γ := Γ) (α := α) (β := β)
          (sp := sp) (cid := cid)
          (ktrS PUnit.unit) (ktrT PUnit.unit)
          (⇓cris (ktrS PUnit.unit))
          (⇓cris (ITree.bind (ktrT PUnit.unit)
            (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
          (cUnit «Σ») cid Qo «RET» rfl (KTR PUnit.unit) rfl rfl
  | AssumeRes res =>
      have Hsrc :
          srcs[cid]? = some
            (⇓cris (crisAssumeRes res (fun _ => ktrS PUnit.unit))) := by
        simpa [triggerAg_assumeRes_bind] using x0
      refine gsim_AssumeRes_src (Hi := Hsrc) ?_
      intro HvalidSrc
      have Htgt :
          tgts[cid]? = some
            (⇓cris (crisAssumeRes res (fun _ =>
              ITree.bind (ktrT PUnit.unit) (fun vret : Any.t.{g} =>
                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))) := by
        simpa [triggerAg_assumeRes_bind] using x1
      refine gsim_AssumeRes_tgt (Hi := Htgt) ?_
      refine ⟨?_, ?_⟩
      · apply Own_wand_valid (a1 := res • r_s)
        · rw [Own_op]
          iintro ⟨HresOwn, HrsOwn⟩
          imod RS $$ HrsOwn with ⟨Hdiff, HrtOwn, Htid, Hyield⟩
          imodintro
          rw [Own_op]
          isplitl [HresOwn]
          · iexact HresOwn
          · iexact HrtOwn
        · exact HvalidSrc
      · have HrsSet : rs_diff.set cid (cUnit «Σ») = rs_diff :=
          list_set_eq_self_of_getElem? x2
        have HKEYown :
            (Own (res • r_s) : iProp «Σ») ⊢
              |==> ((ownsList («Σ» := «Σ») (rs_diff.set cid (cUnit «Σ»))) ∗
                Own (res • r_t) ∗ (TIDAUTH cid) ∗
                  (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length)) := by
          rw [HrsSet, Own_op]
          iintro ⟨HresOwn, HrsOwn⟩
          imod RS $$ HrsOwn with ⟨Hdiff, HrtOwn, Htid, Hyield⟩
          imodintro
          rw [Own_op]
          isplitl [Hdiff]
          · iexact Hdiff
          · isplitl [HresOwn HrtOwn]
            · isplitl [HresOwn]
              · iexact HresOwn
              · iexact HrtOwn
            · isplitl [Htid]
              · iexact Htid
              · iexact Hyield
        refine KEY (⇓cris (ktrS PUnit.unit))
          (⇓cris (ITree.bind (ktrT PUnit.unit)
            (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
          st (res • r_s) (res • r_t) (cUnit «Σ») HvalidSrc WFST HKEYown LEN ?_
        exact thread_rel.thread_rel_body (Γ := Γ) (α := α) (β := β)
          (sp := sp) (cid := cid)
          (ktrS PUnit.unit) (ktrT PUnit.unit)
          (⇓cris (ktrS PUnit.unit))
          (⇓cris (ITree.bind (ktrT PUnit.unit)
            (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
          (cUnit «Σ») cid Qo «RET» rfl (KTR PUnit.unit) rfl rfl
  | Guarantee P =>
      have Htgt :
          tgts[cid]? = some
            (⇓cris (crisGuarantee P (fun _ =>
              ITree.bind (ktrT PUnit.unit) (fun vret : Any.t.{g} =>
                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))) := by
        simpa [triggerAg_guarantee_bind] using x1
      refine gsim_Guarantee_tgt (Hi := Htgt) ?_
      intro rt2 Hrt2
      have Hrs2 :
          (Own r_s : iProp «Σ») ⊢
            |==> (P ∗ ((ownsList («Σ» := «Σ») rs_diff) ∗ Own rt2 ∗
              (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length))) := by
        iintro HrsOwn
        imod RS $$ HrsOwn with ⟨Hdiff, HrtOwn, Htid, Hyield⟩
        imod Hrt2.2 $$ HrtOwn with ⟨HP, Hrt2Own⟩
        imodintro
        isplitl [HP]
        · iexact HP
        · isplitl [Hdiff]
          · iexact Hdiff
          · isplitl [Hrt2Own]
            · iexact Hrt2Own
            · isplitl [Htid]
              · iexact Htid
              · iexact Hyield
      rcases Own_bupd_split (a := r_s) (P := P)
          (Q := iprop((ownsList («Σ» := «Σ») rs_diff) ∗ Own rt2 ∗
            (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length))) Hrs2 WFR with
        ⟨rs1, rs2, HrsSplit, Hrs1, Hrs2rest, Hrs_valid⟩
      have Hrs2valid : ✓ rs2 := by
        apply Own_wand_valid (a1 := r_s)
        · iintro HrsOwn
          imod HrsSplit $$ HrsOwn with ⟨Hrs1Own, Hrs2Own⟩
          imodintro
          iexact Hrs2Own
        · exact WFR
      have HsrcOwn :
          (Own r_s : iProp «Σ») ⊢ iprop(|==> (P ∗ Own rs2)) := by
        iintro HrsOwn
        imod HrsSplit $$ HrsOwn with ⟨Hrs1Own, Hrs2Own⟩
        imodintro
        isplitl [Hrs1Own]
        · iapply Hrs1
          iexact Hrs1Own
        · iexact Hrs2Own
      have Hsrc :
          srcs[cid]? = some
            (⇓cris (crisGuarantee P (fun _ => ktrS PUnit.unit))) := by
        simpa [triggerAg_guarantee_bind] using x0
      refine gsim_Guarantee_src (Hi := Hsrc) ?_
      refine ⟨rs2, Hrs2valid, HsrcOwn, ?_⟩
      have HrsSet : rs_diff.set cid (cUnit «Σ») = rs_diff :=
        list_set_eq_self_of_getElem? x2
      have HKEYown :
          (Own rs2 : iProp «Σ») ⊢
            |==> ((ownsList («Σ» := «Σ») (rs_diff.set cid (cUnit «Σ»))) ∗
              Own rt2 ∗ (TIDAUTH cid) ∗
                (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length)) := by
        rw [HrsSet]
        exact Hrs2rest.trans BIUpdate.intro
      refine KEY (⇓cris (ktrS PUnit.unit))
        (⇓cris (ITree.bind (ktrT PUnit.unit)
          (fun vret : Any.t.{g} =>
            elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
        st rs2 rt2 (cUnit «Σ») Hrs2valid WFST HKEYown LEN ?_
      exact thread_rel.thread_rel_body (Γ := Γ) (α := α) (β := β)
        (sp := sp) (cid := cid)
        (ktrS PUnit.unit) (ktrT PUnit.unit)
        (⇓cris (ktrS PUnit.unit))
        (⇓cris (ITree.bind (ktrT PUnit.unit)
          (fun vret : Any.t.{g} =>
            elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
        (cUnit «Σ») cid Qo «RET» rfl (KTR PUnit.unit) rfl rfl

end

end CRIS
