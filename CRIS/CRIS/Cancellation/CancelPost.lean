/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.ElimRel
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Postcondition cancellation step

Lean port of `theories/cancellation/CancelPost.v`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe g

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

noncomputable section

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[simp] private theorem list_set_set_same {A : Type u} (l : List A) (i : Nat) (a b : A) :
    (l.set i a).set i b = l.set i b := by
  ext j
  simp [List.getElem?_set]

private theorem list_set_id_of_getElem? {A : Type u} {l : List A} {i : Nat} {x : A}
    (h : l[i]? = some x) : l.set i x = l := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp h).1
  have hget : l[i]'hi = x := by
    exact (List.getElem?_eq_some_iff.mp h).2
  simpa [hget] using
    (List.set_getElem_self (α := A) (i := i) hi)

private theorem cancel_post_KEY
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ»)
    (rs0 : GRAUR «Σ») (r_s r_t : GRAUR «Σ»)
    (srcs tgts : List (lmodThread.{g} «Σ»))
    (cid : Nat) (st : GMap key (Option (Any.t.{g})))
    (Qo'' : Option (postRel.{g} «Σ»))
    (itrS : crisAnyThread.{g} «Σ»)
    (ktrT : Any.t.{g} → crisAnyThread.{g} «Σ»)
    (rs_diff : List (GRAUR «Σ»)) (r : GSimRel.{g,g+1,g+1})
    (KEY :
      ∀ (itr_s itr_t : lmodThread.{g} «Σ») st
        (r_s r_t r_diff : GRAUR «Σ»),
        ✓ r_s →
        Iris.Std.FinMap.map_Forall (fun _ x => x.isSome) st →
        (Own r_s ⊢ iprop(|==>
          ((ownsList («Σ» := «Σ») (rs_diff.set cid r_diff)) ∗ Own r_t ∗
            (TIDAUTH cid) ∗ (YIELDAUTH (rs_diff.set cid r_diff).length)))) →
        cid < srcs.length →
        thread_rel (Γ := Γ) (α := α) (β := β) sp cid cid r_diff itr_s itr_t →
        gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) Bot7 r
          (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq
          smj_top smj_top
          (interpThread
            (LMod.prog (Mod.to_lmod
              (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g} «Σ») (SMod.cancel md))) rs0))
            cid (srcs.set cid itr_s) (st, r_s))
          (interpThread
            (LMod.prog (Mod.to_lmod
              (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                sp md)) rs0))
            cid (tgts.set cid itr_t) (st, r_t)))
    (WFR : ✓ r_s)
    (WFST : Iris.Std.FinMap.map_Forall (fun _ x => x.isSome) st)
    (RS : Own r_s ⊢ iprop(|==>
      ((ownsList («Σ» := «Σ») rs_diff) ∗ Own r_t ∗
        (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length))))
    (LEN : cid < srcs.length)
    (x2 : rs_diff[cid]? = some (cUnit «Σ»))
    (ret : Any.t.{g})
    («RET» : cid = 0 → retIdentityPost («Σ» := «Σ») Qo'')
    (REL : elim_rel (Γ := Γ) (α := α) (β := β) sp
      (Any.t.{g}) (cUnit «Σ») itrS (ktrT ret)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) Bot7 r
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq smj_top smj_top
      (interpThread
        (LMod.prog (Mod.to_lmod
          (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g} «Σ») (SMod.cancel md))) rs0))
        cid (srcs.set cid (ModTr.trans (Any.t.{g}) itrS)) (st, r_s))
      (interpThread
        (LMod.prog (Mod.to_lmod
          (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
            sp md)) rs0))
        cid
          (tgts.set cid (ModTr.trans (Any.t.{g})
            (ITree.bind (ktrT ret) (fun vret' : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo'' vret'))))
        (st, r_t)) := by
  exact KEY
    (ModTr.trans (Any.t.{g}) itrS)
    (ModTr.trans (Any.t.{g})
      (ITree.bind (ktrT ret) (fun vret' : Any.t.{g} =>
        elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo'' vret')))
    st r_s r_t (cUnit «Σ»)
    WFR WFST
    (by simpa only [list_set_id_of_getElem? x2] using RS)
    LEN
    (thread_rel.thread_rel_body
      (sp := sp) (cid := cid)
      (itrS := itrS) (itrT := ktrT ret)
      (src := ModTr.trans (Any.t.{g}) itrS)
      (tgt := ModTr.trans (Any.t.{g})
        (ITree.bind (ktrT ret) (fun vret' : Any.t.{g} =>
          elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo'' vret')))
      (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo'')
      «RET» rfl REL rfl rfl)

set_option maxHeartbeats 8000000 in
@[rocq_alias cancel_post]
theorem cancel_post
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») :
    ∀ (rs0 : GRAUR «Σ») (r_s r_t : GRAUR «Σ»)
      (srcs tgts : List (lmodThread.{g} «Σ»))
      (cid : Nat) (st : GMap key (Option (Any.t.{g}))) (ps pt : smj)
      (vret : Any.t.{g})
      (Qo Qo' Qo'' : Option (postRel.{g} «Σ»))
      (itrS : crisAnyThread.{g} «Σ»)
      (ktrT : Any.t.{g} → crisAnyThread.{g} «Σ»)
      (rs_diff : List (GRAUR «Σ»))
      (r : GSimRel.{g,g+1,g+1})
      (WFS : SMod.cancellable md)
      (KEY :
        ∀ (itr_s itr_t : lmodThread.{g} «Σ») st
          (r_s r_t r_diff : GRAUR «Σ»),
          ✓ r_s →
          Iris.Std.FinMap.map_Forall (fun _ x => x.isSome) st →
          (Own r_s ⊢ iprop(|==>
            ((ownsList («Σ» := «Σ») (rs_diff.set cid r_diff)) ∗ Own r_t ∗
              (TIDAUTH cid) ∗ (YIELDAUTH (rs_diff.set cid r_diff).length)))) →
          cid < srcs.length →
          thread_rel (Γ := Γ) (α := α) (β := β) sp cid cid r_diff itr_s itr_t →
          gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) Bot7 r
            (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq
            smj_top smj_top
            (interpThread
              (LMod.prog (Mod.to_lmod
                (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g} «Σ») (SMod.cancel md))) rs0))
              cid (srcs.set cid itr_s) (st, r_s))
            (interpThread
              (LMod.prog (Mod.to_lmod
                (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                  sp md)) rs0))
              cid (tgts.set cid itr_t) (st, r_t)))
      (EQLEN2 : rs_diff.length = srcs.length)
      (EQLEN : srcs.length = tgts.length)
      (REL : ∀ i x y z, rs_diff[i]? = some z →
        srcs[i]? = some x → tgts[i]? = some y →
        thread_rel (Γ := Γ) (α := α) (β := β) sp cid i z x y)
      (WFR : ✓ r_s)
      (WFST : Iris.Std.FinMap.map_Forall (fun _ x => x.isSome) st)
      (RS : Own r_s ⊢ iprop(|==>
        ((ownsList («Σ» := «Σ») rs_diff) ∗ Own r_t ∗
          (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length))))
      (LEN : cid < srcs.length)
      (x2 : rs_diff[cid]? = some (cUnit «Σ»))
      (x0 : srcs[cid]? = some (ModTr.trans (Any.t.{g})
        (Tau (Tau itrS))))
      (x1 : tgts[cid]? = some (ModTr.trans (Any.t.{g})
        (ITree.bind
          (elim_postcond (Γ := Γ) (α := α) (β := β) Qo Qo' vret)
          (fun x : Any.t.{g} =>
            ITree.bind (ktrT x) (fun vret' : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo'' vret')))))
      («RET» : cid = 0 → retIdentityPost («Σ» := «Σ») Qo'')
      (KTR :
        ∃ Q, (Qo = some Q ∨
              (Qo = none ∧ Q = fun varg arg => iprop(⌜varg = arg⌝))) ∧
          ∃ Q', (Qo' = some Q' ∨
                (Qo' = none ∧ Q' = fun varg arg => iprop(⌜varg = arg⌝))) ∧
            (∀ ret, Q' vret ret ⊢ |==> Q vret ret) ∧
            upaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) Bot4
              (Any.t.{g}) (cUnit «Σ») itrS
              (ktrT vret)),
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) Bot7 r
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq ps pt
      (interpThread
        (LMod.prog (Mod.to_lmod
          (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g} «Σ») (SMod.cancel md))) rs0))
        cid srcs (st, r_s))
      (interpThread
        (LMod.prog (Mod.to_lmod
          (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
            sp md)) rs0))
        cid tgts (st, r_t)) := by
  intro rs0 r_s r_t srcs tgts cid st ps pt vret Qo Qo' Qo'' itrS ktrT rs_diff r
    WFS KEY EQLEN2 EQLEN REL WFR WFST RS LEN x2 x0 x1 «RET» KTR
  have WFT : ✓ r_t := by
    have RS_tsplit :
        (Own r_s : iProp «Σ») ⊢ iprop(|==>
          (Own r_t ∗
            ((ownsList («Σ» := «Σ») rs_diff) ∗
              (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length)))) := by
      have Hrearrange :
          iprop((ownsList («Σ» := «Σ») rs_diff) ∗ Own r_t ∗
            (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length)) ⊢
          iprop(Own r_t ∗
            ((ownsList («Σ» := «Σ») rs_diff) ∗
              (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length))) := by
        iintro H
        ihave ⟨Hlist, ⟨Ht, ⟨HTid, HYield⟩⟩⟩ := H
        isplitl [Ht]
        · iexact Ht
        · isplitl [Hlist]
          · iexact Hlist
          · isplitl [HTid]
            · iexact HTid
            · iexact HYield
      exact RS.trans (BIUpdate.mono Hrearrange)
    obtain ⟨rt_part, rest_part, Hsplit, Hrt_entails, _, Hvalid_comp⟩ :=
      Own_bupd_split RS_tsplit WFR
    have Hvalid_rt_part : ✓ rt_part := Discrete.CMRA.valid_op_left Hvalid_comp
    apply Own_wand_valid (a1 := rt_part) (a2 := r_t) (VALID := Hvalid_rt_part)
    iintro Hrt_own
    ihave Ht := Hrt_entails $$ Hrt_own
    imodintro
    iexact Ht
  apply gsim_tau_src
  · exact x0
  · apply gsim_tau_src
    · simpa [List.length_set] using
        (List.getElem?_set_self (l := srcs)
          (a := ModTr.trans (Any.t.{g}) (Tau itrS)) LEN)
    · rcases KTR with ⟨Q, hQ, Q', hQ', Hpost, Hrel⟩
      cases hQ with
      | inl hQo =>
          subst hQo
          cases hQ' with
          | inl hQo' =>
              subst hQo'
              apply (gsim_Choose_tgt (X := Any.t.{g})
                (k := fun ret : Any.t.{g} =>
                  Tau (ITree.bind (ElimRel.triggerGuarantee (Q' vret ret)) (fun _ =>
                    Tau (Tau (Tau
                      (ITree.bind ElimRel.takeAny
                        (fun vretT : Any.t.{g} =>
                          Tau (ITree.bind
                            (ElimRel.triggerAssume (Q vretT ret)) (fun _ =>
                              Tau (ITree.bind (ktrT vretT)
                                (fun vret' : Any.t.{g} =>
                                  elim_spawnee_postcond (Γ := Γ) (α := α)
                                    (β := β) Qo'' vret'))))))))))))
              · rw [x1]
                simp only [elim_postcond, ElimRel.chooseAny, crisChoose, crisCore,
                  itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l]
              · intro Fsp
                have LENt : cid < tgts.length := by omega
                apply gsim_tau_tgt
                · exact List.getElem?_set_self LENt
                · apply (gsim_Guarantee_tgt
                    (P := Q' vret Fsp)
                    (k := fun _ : Unit =>
                      Tau (Tau (Tau
                        (ITree.bind ElimRel.takeAny
                          (fun vretT : Any.t.{g} =>
                            Tau (ITree.bind
                              (ElimRel.triggerAssume (Q vretT Fsp)) (fun _ =>
                                Tau (ITree.bind (ktrT vretT)
                                  (fun vret' : Any.t.{g} =>
                                    elim_spawnee_postcond (Γ := Γ) (α := α)
                                      (β := β) Qo'' vret'))))))))))
                  · simpa [crisGuarantee] using List.getElem?_set_self LENt
                  · intro rt2 Hrt2
                    apply gsim_tau_tgt
                    · exact List.getElem?_set_self (by simpa [List.length_set] using LENt)
                    · apply gsim_tau_tgt
                      · exact List.getElem?_set_self (by simpa [List.length_set] using LENt)
                      · apply gsim_tau_tgt
                        · exact List.getElem?_set_self (by simpa [List.length_set] using LENt)
                        · apply (gsim_Take_tgt (X := Any.t.{g})
                            (k := fun ret : Any.t.{g} =>
                              Tau (ITree.bind
                                (ElimRel.triggerAssume (Q ret Fsp)) (fun _ =>
                                  Tau (ITree.bind (ktrT ret)
                                    (fun vret' : Any.t.{g} =>
                                      elim_spawnee_postcond (Γ := Γ) (α := α)
                                        (β := β) Qo'' vret'))))))
                          · simpa [crisTake] using
                              (List.getElem?_set_self
                                (by simpa [List.length_set] using LENt))
                          · refine ⟨vret, ?_⟩
                            apply gsim_tau_tgt
                            · exact List.getElem?_set_self
                                (by simpa [List.length_set] using LENt)
                            · apply (gsim_Assume_tgt
                                (P := Q vret Fsp)
                                (k := fun _ : Unit =>
                                  Tau (ITree.bind (ktrT vret)
                                    (fun vret' : Any.t.{g} =>
                                      elim_spawnee_postcond (Γ := Γ) (α := α)
                                        (β := β) Qo'' vret'))))
                              · simpa [crisAssume] using
                                  (List.getElem?_set_self
                                    (by simpa [List.length_set] using LENt))
                              · refine ⟨r_t, ?_, ?_, ?_⟩
                                · exact WFT
                                · iintro Ht
                                  imod Hrt2.2 $$ Ht with ⟨HQ', Hrt2own⟩
                                  imod Hpost Fsp $$ HQ' with HQ
                                  imodintro
                                  iframe
                                · apply gsim_tau_tgt
                                  · exact List.getElem?_set_self
                                      (by simpa [List.length_set] using LENt)
                                  · have HrelPaco :
                                        elim_rel (Γ := Γ) (α := α) (β := β) sp
                                          (Any.t.{g}) (cUnit «Σ»)
                                          itrS (ktrT vret) := by
                                      cases Hrel with
                                      | inl h => exact h
                                      | inr h => exact False.elim h
                                    rw [list_set_set_same]
                                    simpa only [list_set_set_same] using
                                      (cancel_post_KEY (Γ := Γ) (α := α) (β := β)
                                        md sp rs0 r_s r_t srcs tgts cid st Qo'' itrS ktrT
                                        rs_diff r KEY WFR WFST RS LEN x2 vret «RET» HrelPaco)
          | inr hQo' =>
              rcases hQo' with ⟨hQo', hQ'eq⟩
              subst hQo'
              subst hQ'eq
              have LENt : cid < tgts.length := by omega
              apply (gsim_tau_tgt
                (k := Tau
                  (ITree.bind ElimRel.takeAny
                    (fun r : Any.t.{g} =>
                      Tau (ITree.bind
                        (ElimRel.triggerAssume (Q r vret)) (fun _ =>
                          Tau (ITree.bind (ktrT r)
                            (fun vret' : Any.t.{g} =>
                              elim_spawnee_postcond (Γ := Γ) (α := α)
                                (β := β) Qo'' vret'))))))))
              · rw [x1]
                simp only [elim_postcond, itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l]
              · apply gsim_tau_tgt
                · exact List.getElem?_set_self (by simpa [List.length_set] using LENt)
                · apply (gsim_Take_tgt (X := Any.t.{g})
                    (k := fun ret : Any.t.{g} =>
                      Tau <| ITree.bind
                        (ElimRel.triggerAssume (Q ret vret)) fun _ =>
                          Tau <| ITree.bind (ktrT ret) fun vret' =>
                            elim_spawnee_postcond (Γ := Γ) (α := α)
                              (β := β) Qo'' vret'))
                  · simpa [crisTake] using
                      (List.getElem?_set_self
                        (by simpa [List.length_set] using LENt))
                  · refine ⟨vret, ?_⟩
                    apply gsim_tau_tgt
                    · exact List.getElem?_set_self
                        (by simpa [List.length_set] using LENt)
                    · apply (gsim_Assume_tgt
                        (P := Q vret vret)
                        (k := fun _ : Unit =>
                          Tau (ITree.bind (ktrT vret)
                            (fun vret' : Any.t.{g} =>
                              elim_spawnee_postcond (Γ := Γ) (α := α)
                                (β := β) Qo'' vret'))))
                      · simpa [crisAssume] using
                          (List.getElem?_set_self
                            (by simpa [List.length_set] using LENt))
                      · refine ⟨r_t, WFT, ?_, ?_⟩
                        · iintro Ht
                          ihave Heq : iprop(⌜vret = vret⌝)
                          · ipure_intro
                            rfl
                          imod Hpost vret $$ Heq with HQ
                          imodintro
                          isplitl [HQ]
                          · iexact HQ
                          · iexact Ht
                        · apply gsim_tau_tgt
                          · exact List.getElem?_set_self
                              (by simpa [List.length_set] using LENt)
                          · have HrelPaco :
                                elim_rel (Γ := Γ) (α := α) (β := β) sp
                                  (Any.t.{g}) (cUnit «Σ»)
                                  itrS (ktrT vret) := by
                              cases Hrel with
                              | inl h => exact h
                              | inr h => exact False.elim h
                            rw [list_set_set_same]
                            simpa only [list_set_set_same] using
                              (cancel_post_KEY (Γ := Γ) (α := α) (β := β)
                                md sp rs0 r_s r_t srcs tgts cid st Qo'' itrS ktrT
                                rs_diff r KEY WFR WFST RS LEN x2 vret «RET» HrelPaco)
      | inr hQo =>
          rcases hQo with ⟨hQo, hQeq⟩
          subst hQo
          subst hQeq
          cases hQ' with
          | inl hQo' =>
              subst hQo'
              apply (gsim_Choose_tgt (X := Any.t.{g})
                (k := fun ret : Any.t.{g} =>
                  Tau (ITree.bind (ElimRel.triggerGuarantee (Q' vret ret)) (fun _ =>
                    Tau (Tau (Tau
                      (ITree.bind (ktrT ret)
                        (fun vret' : Any.t.{g} =>
                          elim_spawnee_postcond (Γ := Γ) (α := α)
                            (β := β) Qo'' vret'))))))))
              · rw [x1]
                simp only [elim_postcond, ElimRel.chooseAny, crisChoose, crisCore,
                  itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l]
              · intro Fsp
                have LENt : cid < tgts.length := by omega
                apply gsim_tau_tgt
                · exact List.getElem?_set_self LENt
                · apply (gsim_Guarantee_tgt
                    (P := Q' vret Fsp)
                    (k := fun _ : Unit =>
                      Tau (Tau (Tau
                        (ITree.bind (ktrT Fsp)
                          (fun vret' : Any.t.{g} =>
                            elim_spawnee_postcond (Γ := Γ) (α := α)
                              (β := β) Qo'' vret'))))))
                  · simpa [crisGuarantee] using List.getElem?_set_self LENt
                  · intro rt2 Hrt2
                    apply gsim_tau_tgt
                    · exact List.getElem?_set_self (by simpa [List.length_set] using LENt)
                    · apply gsim_tau_tgt
                      · exact List.getElem?_set_self (by simpa [List.length_set] using LENt)
                      · apply gsim_tau_tgt
                        · exact List.getElem?_set_self (by simpa [List.length_set] using LENt)
                        · have Hvret : vret = Fsp := by
                            apply Own_bupd_pure_soundness
                              (a := r_t) (P := vret = Fsp) WFT
                            iintro Ht
                            imod Hrt2.2 $$ Ht with ⟨HQ', _⟩
                            imod Hpost Fsp $$ HQ' with Heq
                            iexact Heq
                          have HrelPaco :
                              elim_rel (Γ := Γ) (α := α) (β := β) sp
                                (Any.t.{g}) (cUnit «Σ»)
                                itrS (ktrT Fsp) := by
                            have Hbase :
                                elim_rel (Γ := Γ) (α := α) (β := β) sp
                                  (Any.t.{g}) (cUnit «Σ»)
                                  itrS (ktrT vret) := by
                              cases Hrel with
                              | inl h => exact h
                              | inr h => exact False.elim h
                            simpa [← Hvret] using Hbase
                          have RSrt2 : (Own r_s : iProp «Σ») ⊢ iprop(|==>
                              ((ownsList («Σ» := «Σ») rs_diff) ∗ Own rt2 ∗
                                (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length))) := by
                            iintro Hs
                            imod RS $$ Hs with ⟨Hlist, ⟨Ht, ⟨HTid, HYield⟩⟩⟩
                            imod Hrt2.2 $$ Ht with ⟨HQ', Hrt2own⟩
                            imod Hpost Fsp $$ HQ' with _Heq
                            imodintro
                            isplitl [Hlist]
                            · iexact Hlist
                            · isplitl [Hrt2own]
                              · iexact Hrt2own
                              · isplitl [HTid]
                                · iexact HTid
                                · iexact HYield
                          rw [list_set_set_same]
                          simpa only [list_set_set_same] using
                            (cancel_post_KEY (Γ := Γ) (α := α) (β := β)
                              md sp rs0 r_s rt2 srcs tgts cid st Qo'' itrS ktrT
                              rs_diff r KEY WFR WFST RSrt2 LEN x2 Fsp «RET» HrelPaco)
          | inr hQo' =>
              rcases hQo' with ⟨hQo', hQ'eq⟩
              subst hQo'
              subst hQ'eq
              have LENt : cid < tgts.length := by omega
              apply (gsim_tau_tgt
                (k := Tau
                  (ITree.bind (ktrT vret) (fun vret' : Any.t.{g} =>
                    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo'' vret'))))
              · rw [x1]
                simp only [elim_postcond, itreeS.bind_tau, itreeS.bind_ret_l]
              · apply gsim_tau_tgt
                · exact List.getElem?_set_self (by simpa [List.length_set] using LENt)
                · have HrelPaco :
                      elim_rel (Γ := Γ) (α := α) (β := β) sp
                        (Any.t.{g}) (cUnit «Σ»)
                        itrS (ktrT vret) := by
                    cases Hrel with
                    | inl h => exact h
                    | inr h => exact False.elim h
                  rw [list_set_set_same]
                  simpa only [list_set_set_same] using
                    (cancel_post_KEY (Γ := Γ) (α := α) (β := β)
                      md sp rs0 r_s r_t srcs tgts cid st Qo'' itrS ktrT
                      rs_diff r KEY WFR WFST RS LEN x2 vret «RET» HrelPaco)

end

end CRIS
