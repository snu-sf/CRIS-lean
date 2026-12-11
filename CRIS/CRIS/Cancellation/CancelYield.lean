/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.ElimRel
public import CRIS.Simulations.GSim.GSimAux
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Yield cancellation

Lean port of `theories/cancellation/CancelYield.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

noncomputable section

universe u g

/-- Coq `list_lookup_exists`. -/
@[rocq_alias list_lookup_exists]
theorem list_lookup_exists {A : Type u} (l : List A) (n : Nat) (LT : n < l.length) :
    ∃ x, l[n]? = some x := by
  exact ⟨l[n]'LT, by simp⟩

private theorem list_set_eq_self_of_getElem?_eq_some {A : Type u}
    (l : List A) (i : Nat) (x : A) (h : l[i]? = some x) :
    l.set i x = l := by
  induction l generalizing i with
  | nil =>
      cases i <;> simp at h
  | cons y ys IH =>
      cases i with
      | zero =>
          simp at h
          cases h
          simp [List.set]
      | succ i =>
          simp [List.set]
          exact IH i (by simpa using h)

private theorem interpThread_state_triggerUB_tail {«Σ» : GRA.{g+1}}
    (k : (thsState.{g} «Σ» ⊕ lmodThreadRet.{g}) →
      Citree.{g} (lstateE.{g} (GRAUR «Σ») +' coreE.{g}) lmodThreadRet.{g})
    (st : lstateT.{g} (GRAUR «Σ»)) :
    LModTr.interp_stateE (E := coreE.{g}) lmodThreadRet.{g}
      (ITree.bind
        (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
          (A := thsState.{g} «Σ» ⊕ lmodThreadRet.{g})) k)
      st =
    triggerUB (E := coreE.{g}) (A := threadRet.{g} «Σ») := by
  unfold LModTr.interp_stateE
  unfold triggerUB unwrapU impossibleU
  simp only
  have Hraw :
      ITree.bind
        (ITree.bind
          (trigger (E := coreE.{g}) (F := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
            (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
          (fun h => False.elim h.down.down))
        k =
      ITree.bind
        (trigger (E := coreE.{g}) (F := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
          (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
        (fun h => False.elim h.down.down) := by
    rw [itreeS.bind_bind]
    apply congrArg (fun f =>
      ITree.bind
        (trigger (E := coreE.{g}) (F := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
          (EventProp.{g} False) (coreE.Take (EventProp.{g} False))) f)
    funext h
    exact False.elim h.down.down
  rw [Hraw]
  unfold trigger
  rw [itreeS.bind_trigger]
  rw [itreeS.interp_state_vis]
  unfold itreeS.case_sum1 LModTr.pure_state
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1
  simp only
  rw [itreeS.bind_bind]
  simp only [itreeS.bind_ret_l]
  unfold ITree.trigger
  rw [itreeS.bind_vis]
  conv_rhs => rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]
  congr
  funext h
  exact False.elim h.down.down

private theorem interpThread_state_tau_triggerUB_tail {«Σ» : GRA.{g+1}}
    (k : (thsState.{g} «Σ» ⊕ lmodThreadRet.{g}) →
      Citree.{g} (lstateE.{g} (GRAUR «Σ») +' coreE.{g}) lmodThreadRet.{g})
    (st : lstateT.{g} (GRAUR «Σ»)) :
    LModTr.interp_stateE (E := coreE.{g}) lmodThreadRet.{g}
      (Tau
        (ITree.bind
          (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
            (A := thsState.{g} «Σ» ⊕ lmodThreadRet.{g})) k))
      st =
    Tau (triggerUB (E := coreE.{g}) (A := threadRet.{g} «Σ»)) := by
  rw [show LModTr.interp_stateE (E := coreE.{g}) lmodThreadRet.{g}
      (Tau
        (ITree.bind
          (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
            (A := thsState.{g} «Σ» ⊕ lmodThreadRet.{g})) k))
      st =
        Tau (LModTr.interp_stateE (E := coreE.{g}) lmodThreadRet.{g}
          (ITree.bind
            (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
              (A := thsState.{g} «Σ» ⊕ lmodThreadRet.{g})) k)
          st) by
    unfold LModTr.interp_stateE
    rw [itreeS.interp_state_tau]]
  rw [interpThread_state_triggerUB_tail]

private theorem interpThread_none {«Σ» : GRA.{g+1}} (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»)) (st : lstateT.{g} (GRAUR «Σ»))
    (Hi : tp[tid]? = none) :
    interpThread prog tid tp st =
      Tau (triggerUB (E := coreE.{g}) (A := threadRet.{g} «Σ»)) := by
  unfold interpThread
  rw [unfold_iterV]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi, itreeV_itree]
  rw [itreeS.bind_tau]
  rw [interpThread_state_tau_triggerUB_tail]

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias cancel_yield]
theorem cancel_yield (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ»)
    (ntid : Nat) :
    CANCEL_GOAL (Γ := Γ) (α := α) (β := β) md sp
      EventUnit.{g}
      (HoareYieldE (Γ := Γ) (α := α) (β := β) false ntid)
      (HoareYieldE (Γ := Γ) (α := α) (β := β) true ntid) := by
  unfold CANCEL_GOAL
  intro r_i r_s r_t rs_diff srcs tgts cid st ps pt ktrS ktrT Qo r WFS VP CIH KEY
    EQLEN EQLEN2 REL WFR WFST RS LEN x0 x1 x2 «RET» KTR
  subst VP
  let tgtChooseK : EventNat.{g} →
      Citree.{g} (crisE.{g} «Σ») (Any.t.{g}) :=
    fun stid =>
      ITree.bind
        (Tau <| ITree.bind
          (ElimRel.triggerGuarantee
            (iprop((TID stid.down) ∗ (YIELD ntid) ∗
              (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
          fun _ =>
        Tau <| ITree.bind (ElimRel.triggerYield ntid) fun _ =>
        Tau <| ITree.bind
          (ElimRel.triggerAssume
            (iprop((TID stid.down) ∗ (YIELD stid.down) ∗
              (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
          fun _ =>
        Tau <| ElimRel.cRet
          (PUnit.unit : EventUnit.{g}))
        (fun x : EventUnit.{g} =>
          ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
            elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
  refine gsim_Choose_tgt (X := EventNat.{g}) (k := tgtChooseK)
    (Hi := ?_) (SIM := ?_)
  · rw [x1]
    apply congrArg some
    apply congrArg (fun itr =>
      ModTr.trans (Any.t.{g}) itr)
    dsimp only [tgtChooseK]
    unfold HoareYieldE ElimRel.chooseNat ElimRel.triggerGuarantee ElimRel.triggerYield
      ElimRel.triggerAssume ElimRel.cRet
    simp only [reduceIte]
    rw [itreeS.bind_bind]
  · intro stid
    let tgtAfterChoose : Citree.{g} (crisE.{g} «Σ»)
        (Any.t.{g}) :=
      ITree.bind
        (ITree.bind
          (ElimRel.triggerGuarantee
            (iprop((TID stid.down) ∗ (YIELD ntid) ∗
              (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
          fun _ =>
        Tau <| ITree.bind (ElimRel.triggerYield ntid) fun _ =>
        Tau <| ITree.bind
          (ElimRel.triggerAssume
            (iprop((TID stid.down) ∗ (YIELD stid.down) ∗
              (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
          fun _ =>
        Tau <| ElimRel.cRet
          (PUnit.unit : EventUnit.{g}))
        (fun x : EventUnit.{g} =>
          ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
            elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
    refine gsim_tau_tgt (k := tgtAfterChoose) (Hi := ?_) (SIM := ?_)
    · have LEN_tgts : cid < tgts.length := by omega
      rw [List.getElem?_set_self LEN_tgts]
      apply congrArg some
      apply congrArg (fun itr =>
        ModTr.trans (Any.t.{g}) itr)
      dsimp only [tgtChooseK, tgtAfterChoose]
      rw [itreeS.bind_tau]
    ·
      let tgtAfterGuaranteeK : Unit → Citree.{g} (crisE.{g} «Σ»)
        (Any.t.{g}) :=
        fun _ =>
          ITree.bind
            (Tau <| ITree.bind (ElimRel.triggerYield ntid) fun _ =>
            Tau <| ITree.bind
              (ElimRel.triggerAssume
                (iprop((TID stid.down) ∗ (YIELD stid.down) ∗
                  (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
              fun _ =>
            Tau <| ElimRel.cRet
              (PUnit.unit : EventUnit.{g}))
            (fun x : EventUnit.{g} =>
              ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
      refine gsim_Guarantee_tgt
        (P := iprop((TID stid.down) ∗ (YIELD ntid) ∗
          (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset)))))
        (k := tgtAfterGuaranteeK) (Hi := ?_) (SIM := ?_)
      · have LEN_tgts : cid < (tgts.set cid (⇓cris (tgtChooseK stid))).length := by
          simp [List.length_set]
          omega
        rw [List.getElem?_set_self LEN_tgts]
        apply congrArg some
        apply congrArg (fun itr =>
          ModTr.trans (Any.t.{g}) itr)
        dsimp only [tgtAfterChoose, tgtAfterGuaranteeK]
        rw [itreeS.bind_bind]
      · intro rt2 Hrt2
        rcases Hrt2 with ⟨Hrt2_valid, Hrt2_own⟩
        let tgtAfterGuaranteeTau : Citree.{g} (crisE.{g} «Σ»)
            (Any.t.{g}) :=
          ITree.bind
            (ITree.bind (ElimRel.triggerYield ntid) fun _ =>
            Tau <| ITree.bind
              (ElimRel.triggerAssume
                (iprop((TID stid.down) ∗ (YIELD stid.down) ∗
                  (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
              fun _ =>
            Tau <| ElimRel.cRet
              (PUnit.unit : EventUnit.{g}))
            (fun x : EventUnit.{g} =>
              ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
        refine gsim_tau_tgt (k := tgtAfterGuaranteeTau) (Hi := ?_) (SIM := ?_)
        · have LEN_tgts : cid <
              (((tgts.set cid (⇓cris (tgtChooseK stid))).set cid
                (⇓cris tgtAfterChoose)).length) := by
            simp [List.length_set]
            omega
          rw [List.getElem?_set_self LEN_tgts]
          apply congrArg some
          apply congrArg (fun itr =>
            ModTr.trans (Any.t.{g}) itr)
          dsimp only [tgtAfterGuaranteeK, tgtAfterGuaranteeTau]
          rw [itreeS.bind_tau]
        ·
          let tgtAfterYieldK : Unit → Citree.{g} (crisE.{g} «Σ»)
              (Any.t.{g}) :=
            fun _ =>
              ITree.bind
                (Tau <| ITree.bind
                  (ElimRel.triggerAssume
                    (iprop((TID stid.down) ∗ (YIELD stid.down) ∗
                      (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))))
                  fun _ =>
                Tau <| ElimRel.cRet
                  (PUnit.unit :
                    EventUnit.{g}))
                (fun x : EventUnit.{g} =>
                  ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
                    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
          refine gsim_Yield_tgt (tid_t2 := ntid) (k := tgtAfterYieldK)
            (Hi := ?_) (SIM := ?_)
          · have LEN_tgts : cid <
                (((tgts.set cid (⇓cris (tgtChooseK stid))).set cid
                  (⇓cris tgtAfterChoose)).set cid
                    (⇓cris (tgtAfterGuaranteeK ()))).length := by
              simp [List.length_set]
              omega
            rw [List.getElem?_set_self LEN_tgts]
            apply congrArg some
            apply congrArg (fun itr =>
              ModTr.trans (Any.t.{g}) itr)
            dsimp only [tgtAfterGuaranteeTau, tgtAfterYieldK]
            rw [itreeS.bind_bind]
          ·
            let srcAfterYieldK : Unit → Citree.{g} (crisE.{g} «Σ»)
                (Any.t.{g}) :=
              fun _ =>
                ITree.bind
                  (Tau <| ElimRel.cRet
                    (PUnit.unit :
                      EventUnit.{g}))
                  ktrS
            refine gsim_Yield_src (tid_s2 := ntid) (k := srcAfterYieldK)
              (Hi := ?_) (SIM := ?_)
            · rw [x0]
              apply congrArg some
              apply congrArg (fun itr =>
                ModTr.trans (Any.t.{g}) itr)
              dsimp only [srcAfterYieldK]
              unfold HoareYieldE ElimRel.triggerYield ElimRel.cRet
              simp only [Bool.false_eq_true, reduceIte]
              rw [itreeS.bind_bind]
            · have Hstid : stid.down = cid := by
                apply Own_bupd_pure_soundness (a := r_s) WFR
                iintro S
                ihave HRS := RS $$ S
                imod HRS with ⟨_A, R, TA, _YA⟩
                ihave Hrt := Hrt2_own $$ R
                imod Hrt with ⟨⟨T, _Y, _W⟩, _Rt2⟩
                imodintro
                iapply (TidToken_agree (stid.down) cid)
                iframe T TA
              by_cases Hntid_len : ntid < rs_diff.length
              · have RS0 : (Own r_s : iProp «Σ») ⊢
                    iprop(|==>
                      (((ownsList («Σ» := «Σ») rs_diff) ∗ (TIDAUTH ntid) ∗
                          (YIELDAUTH rs_diff.length)) ∗
                        (((TID ntid) ∗ (YIELD ntid) ∗
                          (winv (α := α) (β := β)
                            ((⊤ : CoPset), (⊤ : CoPset)))) ∗ Own rt2))) := by
                  iintro S
                  ihave HRS := RS $$ S
                  imod HRS with ⟨A, R, TA, YA⟩
                  ihave Hrt := Hrt2_own $$ R
                  imod Hrt with ⟨⟨T, Y, W⟩, Rt2⟩
                  imod (TidToken_upd cid (stid.down) ntid) $$ [TA T] with ⟨TAnew, Tnew⟩
                  · iframe TA T
                  imodintro
                  isplitl [A TAnew YA]
                  · isplitl [A]
                    · iexact A
                    · isplitl [TAnew]
                      · iexact TAnew
                      · iexact YA
                  · isplitl [Tnew Y W]
                    · isplitl [Tnew]
                      · iexact Tnew
                      · isplitl [Y]
                        · iexact Y
                        · iexact W
                    · iexact Rt2
                rcases Own_bupd_split RS0 WFR with
                  ⟨r_t1a, r_t2a, Hr_t1, Hr_t2, Hr_t3, Hr_t_valid⟩
                have TVALID : ✓ r_t2a := by
                  apply Own_wand_valid (a1 := r_s) (a2 := r_t2a) (VALID := WFR)
                  iintro S
                  imod Hr_t1 $$ S with ⟨_A, T2⟩
                  imodintro
                  iexact T2
                by_cases Hntid_cid : ntid = cid
                · subst ntid
                  let unitv : EventUnit.{g} :=
                    PUnit.unit
                  let tgtAssumeP : iProp «Σ» :=
                    iprop((TID cid) ∗ (YIELD cid) ∗
                      (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))
                  let tgtAssumeK : Unit → Citree.{g} (crisE.{g} «Σ»)
                      (Any.t.{g}) :=
                    fun _ =>
                      ITree.bind
                        (Tau <| ElimRel.cRet unitv)
                        (fun x : EventUnit.{g} =>
                          ITree.bind (ktrT x)
                            (fun vret : Any.t.{g} =>
                              elim_spawnee_postcond
                                (Γ := Γ) (α := α) (β := β) Qo vret))
                  let tgtAfterAssume : Citree.{g} (crisE.{g} «Σ»)
                      (Any.t.{g}) :=
                    crisAssume tgtAssumeP tgtAssumeK
                  let tgtAfterRet : Citree.{g} (crisE.{g} «Σ»)
                      (Any.t.{g}) :=
                    ITree.bind (ktrT unitv)
                      (fun vret : Any.t.{g} =>
                        elim_spawnee_postcond
                          (Γ := Γ) (α := α) (β := β) Qo vret)
                  let srcAfterRet : Citree.{g} (crisE.{g} «Σ»)
                      (Any.t.{g}) :=
                    ktrS unitv
                  refine gsim_tau_tgt (k := tgtAfterAssume) (Hi := ?_) (SIM := ?_)
                  · have LEN_tgts : cid <
                        ((((tgts.set cid (⇓cris (tgtChooseK stid))).set cid
                              (⇓cris tgtAfterChoose)).set cid
                            (⇓cris (tgtAfterGuaranteeK ()))).set cid
                          (⇓cris tgtAfterGuaranteeTau)).length := by
                      simp [List.length_set]
                      omega
                    rw [List.getElem?_set_self LEN_tgts]
                    apply congrArg some
                    apply congrArg (fun itr =>
                      ModTr.trans (Any.t.{g}) itr)
                    dsimp only [tgtAfterYieldK, tgtAfterAssume, tgtAssumeP, tgtAssumeK,
                      unitv]
                    rw [Hstid]
                    unfold crisAssume ElimRel.triggerAssume ElimRel.cRet
                    rw [itreeS.bind_tau]
                    rw [itreeS.bind_bind]
                  · refine gsim_Assume_tgt (P := tgtAssumeP) (k := tgtAssumeK)
                      (Hi := ?_) (SIM := ?_)
                    · have LEN_tgts : cid <
                          (((((tgts.set cid (⇓cris (tgtChooseK stid))).set cid
                                (⇓cris tgtAfterChoose)).set cid
                              (⇓cris (tgtAfterGuaranteeK ()))).set cid
                            (⇓cris tgtAfterGuaranteeTau)).set cid
                          (⇓cris (tgtAfterYieldK ()))).length := by
                        simp [List.length_set]
                        omega
                      rw [List.getElem?_set_self LEN_tgts]
                    · refine ⟨r_t2a, TVALID, ?_, ?_⟩
                      · iintro H
                        ihave H3 := Hr_t3 $$ H
                        imodintro
                        dsimp only [tgtAssumeP]
                        iexact H3
                      · refine gsim_tau_tgt (k := tgtAfterRet) (Hi := ?_) (SIM := ?_)
                        · have LEN_tgts : cid <
                              ((((((tgts.set cid (⇓cris (tgtChooseK stid))).set cid
                                    (⇓cris tgtAfterChoose)).set cid
                                  (⇓cris (tgtAfterGuaranteeK ()))).set cid
                                (⇓cris tgtAfterGuaranteeTau)).set cid
                              (⇓cris (tgtAfterYieldK ()))).set cid
                              (⇓cris tgtAfterAssume)).length := by
                            simp [List.length_set]
                            omega
                          rw [List.getElem?_set_self LEN_tgts]
                          apply congrArg some
                          apply congrArg (fun itr =>
                            ModTr.trans (Any.t.{g}) itr)
                          dsimp only [tgtAssumeK, tgtAfterRet, unitv]
                          unfold ElimRel.cRet
                          rw [itreeS.bind_tau]
                          rw [itreeS.bind_ret_l]
                        · refine gsim_tau_src (k := srcAfterRet) (Hi := ?_) (SIM := ?_)
                          · have LEN_srcs : cid < srcs.length := by
                              omega
                            rw [List.getElem?_set_self LEN_srcs]
                            apply congrArg some
                            apply congrArg (fun itr =>
                              ModTr.trans (Any.t.{g}) itr)
                            dsimp only [srcAfterYieldK, srcAfterRet, unitv]
                            unfold ElimRel.cRet
                            rw [itreeS.bind_tau]
                            rw [itreeS.bind_ret_l]
                          · rw [List.set_set]
                            simp only [List.set_set]
                            have HrsSet : rs_diff.set cid (cUnit «Σ») = rs_diff :=
                              list_set_eq_self_of_getElem?_eq_some
                                rs_diff cid (cUnit «Σ») x2
                            have HkeyRS : (Own r_s : iProp «Σ») ⊢
                                iprop(|==>
                                  ((ownsList («Σ» := «Σ»)
                                      (rs_diff.set cid (cUnit «Σ»))) ∗
                                    Own r_t2a ∗ (TIDAUTH cid) ∗
                                    (YIELDAUTH
                                      (rs_diff.set cid (cUnit «Σ»)).length))) := by
                              rw [HrsSet]
                              iintro S
                              imod Hr_t1 $$ S with ⟨O1, O2⟩
                              ihave H2 := Hr_t2 $$ O1
                              ihave ⟨A, TA, YA⟩ := H2
                              imodintro
                              isplitl [A]
                              · iexact A
                              · isplitl [O2]
                                · iexact O2
                                · isplitl [TA]
                                  · iexact TA
                                  · iexact YA
                            refine KEY (⇓cris srcAfterRet) (⇓cris tgtAfterRet)
                              st r_s r_t2a (cUnit «Σ») WFR WFST HkeyRS LEN ?_
                            exact thread_rel.thread_rel_body
                              (Γ := Γ) (α := α) (β := β) (sp := SMod.sp_from md)
                              (itrS := srcAfterRet) (itrT := ktrT unitv)
                              (src := ⇓cris srcAfterRet) (tgt := ⇓cris tgtAfterRet)
                              (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo)
                              «RET» rfl (KTR unitv) rfl
                              (by dsimp only [tgtAfterRet])
                · obtain ⟨rsntid, Hrsntid⟩ :=
                    list_lookup_exists rs_diff ntid Hntid_len
                  have RS1 : (Own r_s : iProp «Σ») ⊢
                      iprop(|==>
                        (((ownsList («Σ» := «Σ») (rs_diff.set ntid (cUnit «Σ»))) ∗
                            (TIDAUTH ntid) ∗ (YIELDAUTH rs_diff.length)) ∗
                          (((TID ntid) ∗ (YIELD ntid) ∗
                            (winv (α := α) (β := β)
                              ((⊤ : CoPset), (⊤ : CoPset)))) ∗
                            Own rsntid ∗ Own rt2))) := by
                    iintro S
                    ihave HRS := RS $$ S
                    imod HRS with ⟨A, R, TA, YA⟩
                    ihave Hrt := Hrt2_own $$ R
                    imod Hrt with ⟨⟨T, Y, W⟩, Rt2⟩
                    imod (TidToken_upd cid (stid.down) ntid) $$ [TA T] with
                      ⟨TAnew, Tnew⟩
                    · iframe TA T
                    ihave Hacc := Iris.BI.BigSepL.bigSepL_insert_acc
                      (Φ := fun _ r => Own r) Hrsntid $$ A
                    ihave ⟨RsNtid, Aback⟩ := Hacc
                    imodintro
                    isplitl [Aback TAnew YA]
                    · isplitl [Aback]
                      · iapply Aback
                        iapply Own_unit
                      · isplitl [TAnew]
                        · iexact TAnew
                        · iexact YA
                    · isplitl [Tnew Y W]
                      · isplitl [Tnew]
                        · iexact Tnew
                        · isplitl [Y]
                          · iexact Y
                          · iexact W
                      · isplitl [RsNtid]
                        · iexact RsNtid
                        · iexact Rt2
                  rcases Own_bupd_split RS1 WFR with
                    ⟨r_t1b, r_t2b, Hr_t1b, Hr_t2b, Hr_t3b, Hr_t_valid'⟩
                  have TVALIDb : ✓ r_t2b := by
                    apply Own_wand_valid (a1 := r_s) (a2 := r_t2b) (VALID := WFR)
                    iintro S
                    imod Hr_t1b $$ S with ⟨_A, T2⟩
                    imodintro
                    iexact T2
                  obtain ⟨SRC, HSRC⟩ := list_lookup_exists srcs ntid (by omega)
                  obtain ⟨TGT, HTGT⟩ := list_lookup_exists tgts ntid (by omega)
                  have RELTID := REL ntid SRC TGT rsntid HSRC HTGT Hrsntid
                  cases RELTID with
                  | thread_rel_body itrS itrT src tgt r_diff tid Qo0 RET0 TEQ REL0 SRC0 TGT0 =>
                      exact False.elim (Hntid_cid TEQ.symm)
                  | thread_rel_spawn src tgt r_diff tid itrS fspo varg arg bd NEQ0 NEQ
                      SRC0 TGT0 PRE0 REL0 =>
                      simp only [List.set_set]
                      cases fspo with
                      | some fsp =>
                          let tgtAfterTakeFSpecK :
                              FSpec.{g} «Σ» fsp →
                                Citree.{g} (crisE.{g} «Σ»)
                                  (Any.t.{g}) :=
                            fun PQ =>
                              ITree.bind
                                (Tau <| ITree.bind ElimRel.takeAny fun varg' =>
                                  Tau <| ITree.bind
                                    (ElimRel.triggerAssume
                                      (PQ.Precond varg' arg))
                                    fun _ =>
                                  Tau <| ElimRel.cRet
                                    ((some PQ.Postcond, varg') :
                                      elimSpawneePrecondResult.{g} «Σ»))
                                (fun oa : elimSpawneePrecondResult.{g} «Σ» =>
                                  let oQ := oa.1
                                  let varg0 := oa.2
                                  ITree.bind (bd varg0)
                                    (fun vret : Any.t.{g} =>
                                      elim_spawnee_postcond
                                        (Γ := Γ) (α := α) (β := β) oQ vret))
                          refine gsim_Take_tgt
                            (X := FSpec.{g} «Σ» fsp)
                            (k := tgtAfterTakeFSpecK) (Hi := ?_) (SIM := ?_)
                          · have Htgt_ntid :
                                (tgts.set cid (⇓cris (tgtAfterYieldK ())))[ntid]? =
                                  some TGT := by
                              simpa [List.getElem?_set, NEQ] using HTGT
                            rw [Htgt_ntid, TGT0]
                            apply congrArg some
                            apply congrArg (fun itr =>
                              ModTr.trans (Any.t.{g}) itr)
                            dsimp only [tgtAfterTakeFSpecK]
                            unfold elim_spawnee_precond ElimRel.takeFSpec crisTake crisCore
                            rw [itreeS.bind_bind]
                          · rcases PRE0 with ⟨P, Q, HPQ, HPRE⟩
                            refine ⟨FSpec_mk P Q (by simpa [or_else] using HPQ), ?_⟩
                            let PQv : FSpec.{g} «Σ» fsp :=
                              FSpec_mk P Q (by simpa [or_else] using HPQ)
                            let tgtAfterFSpecTau :
                                Citree.{g} (crisE.{g} «Σ»)
                                  (Any.t.{g}) :=
                              ITree.bind
                                (ITree.bind ElimRel.takeAny fun varg' =>
                                  Tau <| ITree.bind
                                    (ElimRel.triggerAssume (P varg' arg))
                                    fun _ =>
                                  Tau <| ElimRel.cRet
                                    ((some Q, varg') :
                                      elimSpawneePrecondResult.{g} «Σ»))
                                (fun oa : elimSpawneePrecondResult.{g} «Σ» =>
                                  let oQ := oa.1
                                  let varg0 := oa.2
                                  ITree.bind (bd varg0)
                                    (fun vret : Any.t.{g} =>
                                      elim_spawnee_postcond
                                        (Γ := Γ) (α := α) (β := β) oQ vret))
                            refine gsim_tau_tgt (k := tgtAfterFSpecTau) (Hi := ?_)
                              (SIM := ?_)
                            · have LEN_tgts :
                                  ntid < (tgts.set cid (⇓cris (tgtAfterYieldK ()))).length := by
                                simp [List.length_set]
                                omega
                              rw [List.getElem?_set_self LEN_tgts]
                              apply congrArg some
                              apply congrArg (fun itr =>
                                ModTr.trans (Any.t.{g}) itr)
                              dsimp only [tgtAfterTakeFSpecK, tgtAfterFSpecTau]
                              rw [itreeS.bind_tau]
                            · let tgtAfterTakeAnyK :
                                  Any.t.{g} →
                                    Citree.{g} (crisE.{g} «Σ»)
                                      (Any.t.{g}) :=
                                fun varg' =>
                                  ITree.bind
                                    (Tau <| ITree.bind
                                      (ElimRel.triggerAssume (P varg' arg))
                                      fun _ =>
                                      Tau <| ElimRel.cRet
                                        ((some Q, varg') :
                                          elimSpawneePrecondResult.{g} «Σ»))
                                    (fun oa : elimSpawneePrecondResult.{g} «Σ» =>
                                      let oQ := oa.1
                                      let varg0 := oa.2
                                      ITree.bind (bd varg0)
                                        (fun vret : Any.t.{g} =>
                                          elim_spawnee_postcond
                                            (Γ := Γ) (α := α) (β := β) oQ vret))
                              refine gsim_Take_tgt
                                (X := Any.t.{g})
                                (k := tgtAfterTakeAnyK) (Hi := ?_) (SIM := ?_)
                              · have LEN_tgts :
                                    ntid <
                                      (List.set
                                        (tgts.set cid (⇓cris (tgtAfterYieldK ())))
                                        ntid
                                        (⇓cris (tgtAfterTakeFSpecK PQv))).length := by
                                  simp [List.length_set]
                                  omega
                                rw [List.getElem?_set_self LEN_tgts]
                                apply congrArg some
                                apply congrArg (fun itr =>
                                  ModTr.trans (Any.t.{g}) itr)
                                dsimp only [tgtAfterFSpecTau, tgtAfterTakeAnyK]
                                unfold ElimRel.takeAny crisTake crisCore
                                rw [itreeS.bind_bind]
                              · refine ⟨varg, ?_⟩
                                let tgtAssumeP : iProp «Σ» := P varg arg
                                let tgtAssumeK : Unit →
                                    Citree.{g} (crisE.{g} «Σ»)
                                      (Any.t.{g}) :=
                                  fun _ =>
                                    ITree.bind
                                      (Tau <| ElimRel.cRet
                                        ((some Q, varg) :
                                          elimSpawneePrecondResult.{g} «Σ»))
                                      (fun oa : elimSpawneePrecondResult.{g} «Σ» =>
                                        let oQ := oa.1
                                        let varg0 := oa.2
                                        ITree.bind (bd varg0)
                                          (fun vret : Any.t.{g} =>
                                            elim_spawnee_postcond
                                              (Γ := Γ) (α := α) (β := β) oQ vret))
                                let tgtAfterAssume :
                                    Citree.{g} (crisE.{g} «Σ»)
                                      (Any.t.{g}) :=
                                  crisAssume tgtAssumeP tgtAssumeK
                                let tgtAfterRet :
                                    Citree.{g} (crisE.{g} «Σ»)
                                      (Any.t.{g}) :=
                                  ITree.bind (bd varg)
                                    (fun vret : Any.t.{g} =>
                                      elim_spawnee_postcond
                                        (Γ := Γ) (α := α) (β := β) (some Q) vret)
                                refine gsim_tau_tgt (k := tgtAfterAssume) (Hi := ?_)
                                  (SIM := ?_)
                                · have LEN_tgts :
                                      ntid <
                                        (List.set
                                          (List.set
                                            (tgts.set cid (⇓cris (tgtAfterYieldK ())))
                                            ntid
                                            (⇓cris (tgtAfterTakeFSpecK PQv)))
                                          ntid (⇓cris tgtAfterFSpecTau)).length := by
                                    simp [List.length_set]
                                    omega
                                  rw [List.getElem?_set_self LEN_tgts]
                                  apply congrArg some
                                  apply congrArg (fun itr =>
                                    ModTr.trans (Any.t.{g}) itr)
                                  dsimp only [tgtAfterTakeAnyK, tgtAfterAssume,
                                    tgtAssumeP, tgtAssumeK]
                                  unfold crisAssume ElimRel.triggerAssume ElimRel.cRet
                                  rw [itreeS.bind_tau]
                                  rw [itreeS.bind_bind]
                                · refine gsim_Assume_tgt (P := tgtAssumeP)
                                    (k := tgtAssumeK) (Hi := ?_) (SIM := ?_)
                                  · have LEN_tgts :
                                        ntid <
                                          (List.set
                                            (List.set
                                              (List.set
                                                (tgts.set cid (⇓cris (tgtAfterYieldK ())))
                                                ntid
                                                (⇓cris (tgtAfterTakeFSpecK PQv)))
                                              ntid (⇓cris tgtAfterFSpecTau))
                                            ntid
                                            (⇓cris (tgtAfterTakeAnyK
                                              varg))).length := by
                                      simp [List.length_set]
                                      omega
                                    rw [List.getElem?_set_self LEN_tgts]
                                  · refine ⟨r_t2b, TVALIDb, ?_, ?_⟩
                                    · iintro H
                                      ihave H3 := Hr_t3b $$ H
                                      ihave ⟨TYW, RsNtid, Rt2⟩ := H3
                                      ihave ⟨T, Y, W⟩ := TYW
                                      ihave HP := HPRE $$ RsNtid Y T W
                                      imodintro
                                      dsimp only [tgtAssumeP]
                                      isplitl [HP]
                                      · iexact HP
                                      · iexact Rt2
                                    · refine gsim_tau_tgt (k := tgtAfterRet)
                                        (Hi := ?_) (SIM := ?_)
                                      · have LEN_tgts :
                                            ntid <
                                              (List.set
                                                (List.set
                                                  (List.set
                                                    (List.set
                                                      (tgts.set cid (⇓cris (tgtAfterYieldK ())))
                                                      ntid
                                                      (⇓cris (tgtAfterTakeFSpecK PQv)))
                                                    ntid
                                                    (⇓cris tgtAfterFSpecTau))
                                                  ntid
                                                  (⇓cris (tgtAfterTakeAnyK varg)))
                                                ntid
                                                (⇓cris tgtAfterAssume)).length := by
                                          simp [List.length_set]
                                          omega
                                        rw [List.getElem?_set_self LEN_tgts]
                                        apply congrArg some
                                        apply congrArg (fun itr =>
                                          ModTr.trans (Any.t.{g}) itr)
                                        dsimp only [tgtAssumeK, tgtAfterRet]
                                        unfold ElimRel.cRet
                                        rw [itreeS.bind_tau]
                                        rw [itreeS.bind_ret_l]
                                      · refine gsim_tau_src (k := Tau itrS)
                                          (Hi := ?_) (SIM := ?_)
                                        · have Hsrc_ntid :
                                              (srcs.set cid (⇓cris (srcAfterYieldK ())))[ntid]? =
                                                some SRC := by
                                            simpa [List.getElem?_set, NEQ] using HSRC
                                          rw [Hsrc_ntid, SRC0]
                                        · refine gsim_tau_src (k := itrS)
                                            (Hi := ?_) (SIM := ?_)
                                          · have LEN_srcs :
                                                ntid <
                                                  (srcs.set cid
                                                    (⇓cris (srcAfterYieldK ()))).length := by
                                              simp [List.length_set]
                                              omega
                                            rw [List.getElem?_set_self LEN_srcs]
                                          · repeat rw [List.set_set]
                                            let unitv : EventUnit.{g} := PUnit.unit
                                            have HcihRS : (Own r_s : iProp «Σ») ⊢
                                                iprop(|==>
                                                  ((ownsList («Σ» := «Σ»)
                                                      (rs_diff.set ntid (cUnit «Σ»))) ∗
                                                    Own r_t2b ∗ (TIDAUTH ntid) ∗
                                                    (YIELDAUTH
                                                      (rs_diff.set ntid (cUnit «Σ»)).length))) := by
                                              rw [List.length_set]
                                              iintro S
                                              imod Hr_t1b $$ S with ⟨O1, O2⟩
                                              ihave H2 := Hr_t2b $$ O1
                                              ihave ⟨A, TA, YA⟩ := H2
                                              imodintro
                                              isplitl [A]
                                              · iexact A
                                              · isplitl [O2]
                                                · iexact O2
                                                · isplitl [TA]
                                                  · iexact TA
                                                  · iexact YA
                                            apply Paco.gpaco7_step (gf_mon := gsim_mon)
                                            apply _gsim.gsim_progress
                                              (ps0 := smj_mid) (pt0 := smj_mid)
                                            · gbase
                                              refine CIH r_s r_t2b
                                                (rs_diff.set ntid (cUnit «Σ»))
                                                (List.set
                                                  (srcs.set cid (⇓cris (srcAfterYieldK ())))
                                                  ntid (⇓cris itrS))
                                                (List.set
                                                  (tgts.set cid (⇓cris (tgtAfterYieldK ())))
                                                  ntid (⇓cris tgtAfterRet))
                                                ntid st smj_mid smj_mid ?_ WFR WFST HcihRS
                                              refine ⟨?_, ?_, ?_⟩
                                              · simp [List.length_set, EQLEN2]
                                              · simp [List.length_set, EQLEN]
                                              · intro i rd src tgt Hrd Hsrc Htgt
                                                by_cases Hi_ntid : i = ntid
                                                · subst i
                                                  have Hrd_some :
                                                      some (cUnit «Σ») = some rd := by
                                                    simpa [List.getElem?_set_self Hntid_len] using Hrd
                                                  cases Hrd_some
                                                  have Hsrc_some :
                                                      some (⇓cris itrS) = some src := by
                                                    have Hlen_src :
                                                        ntid <
                                                          (srcs.set cid
                                                            (⇓cris (srcAfterYieldK ()))).length := by
                                                      simp [List.length_set]
                                                      omega
                                                    simpa [List.getElem?_set_self Hlen_src] using Hsrc
                                                  cases Hsrc_some
                                                  have Htgt_some :
                                                      some (⇓cris tgtAfterRet) = some tgt := by
                                                    have Hlen_tgt :
                                                        ntid <
                                                          (tgts.set cid
                                                            (⇓cris (tgtAfterYieldK ()))).length := by
                                                      simp [List.length_set]
                                                      omega
                                                    simpa [List.getElem?_set_self Hlen_tgt] using Htgt
                                                  cases Htgt_some
                                                  exact thread_rel.thread_rel_body
                                                    (Γ := Γ) (α := α) (β := β)
                                                    (sp := SMod.sp_from md) (cid := ntid)
                                                    (itrS := itrS) (itrT := bd varg)
                                                    (src := ⇓cris itrS)
                                                    (tgt := ⇓cris tgtAfterRet)
                                                    (r_diff := cUnit «Σ») (tid := ntid)
                                                    (Qo := some Q)
                                                    (fun h => False.elim (NEQ0 h))
                                                    rfl REL0 rfl
                                                    (by dsimp only [tgtAfterRet])
                                                · by_cases Hi_cid : i = cid
                                                  · subst i
                                                    have Hrd_orig : rs_diff[cid]? = some rd := by
                                                      simpa [List.getElem?_set, Hntid_cid] using Hrd
                                                    have Hrd_some :
                                                        some (cUnit «Σ») = some rd := by
                                                      simpa [Hrd_orig] using x2.symm
                                                    cases Hrd_some
                                                    have Hsrc_some :
                                                        some (⇓cris (srcAfterYieldK ())) =
                                                          some src := by
                                                      have Hlen_src : cid < srcs.length := by
                                                        omega
                                                      simpa [List.getElem?_set, Hntid_cid,
                                                        List.getElem?_set_self Hlen_src] using Hsrc
                                                    cases Hsrc_some
                                                    have Htgt_some :
                                                        some (⇓cris (tgtAfterYieldK ())) =
                                                          some tgt := by
                                                      have Hlen_tgt : cid < tgts.length := by
                                                        omega
                                                      simpa [List.getElem?_set, Hntid_cid,
                                                        List.getElem?_set_self Hlen_tgt] using Htgt
                                                    cases Htgt_some
                                                    exact thread_rel.thread_rel_yield
                                                      (Γ := Γ) (α := α) (β := β)
                                                      (sp := SMod.sp_from md) (cid := ntid)
                                                      (src := ⇓cris (srcAfterYieldK ()))
                                                      (tgt := ⇓cris (tgtAfterYieldK ()))
                                                      (r_diff := cUnit «Σ») (tid := cid)
                                                      (itrS := ktrS unitv) (itrT := ktrT unitv)
                                                      (Qo := Qo) Hntid_cid «RET»
                                                      (by
                                                        dsimp only [srcAfterYieldK, unitv]
                                                        unfold ElimRel.cRet
                                                        rw [itreeS.bind_tau]
                                                        rw [itreeS.bind_ret_l])
                                                      (by
                                                        dsimp only [tgtAfterYieldK, unitv]
                                                        rw [Hstid]
                                                        unfold ElimRel.triggerAssume ElimRel.cRet
                                                        rw [itreeS.bind_tau]
                                                        rw [itreeS.bind_bind]
                                                        rw [itreeS.bind_tau]
                                                        rw [itreeS.bind_ret_l])
                                                      (KTR unitv)
                                                  · have Hrd_orig : rs_diff[i]? = some rd := by
                                                      simpa [List.getElem?_set, Hi_ntid,
                                                        Ne.symm Hi_ntid] using Hrd
                                                    have Hsrc_mid :
                                                        (srcs.set cid
                                                          (⇓cris (srcAfterYieldK ())))[i]? =
                                                          some src := by
                                                      simpa [List.getElem?_set, Hi_ntid,
                                                        Ne.symm Hi_ntid] using Hsrc
                                                    have Hsrc_orig : srcs[i]? = some src := by
                                                      simpa [List.getElem?_set, Hi_cid,
                                                        Ne.symm Hi_cid] using Hsrc_mid
                                                    have Htgt_mid :
                                                        (tgts.set cid
                                                          (⇓cris (tgtAfterYieldK ())))[i]? =
                                                          some tgt := by
                                                      simpa [List.getElem?_set, Hi_ntid,
                                                        Ne.symm Hi_ntid] using Htgt
                                                    have Htgt_orig : tgts[i]? = some tgt := by
                                                      simpa [List.getElem?_set, Hi_cid,
                                                        Ne.symm Hi_cid] using Htgt_mid
                                                    have Rold :=
                                                      REL i src tgt rd Hsrc_orig Htgt_orig Hrd_orig
                                                    cases Rold with
                                                    | thread_rel_body itrS0 itrT0 src0 tgt0 rdiff0 tid0
                                                        Qo1 RET1 TEQ REL1 SRC1 TGT1 =>
                                                        exact False.elim (Hi_cid TEQ.symm)
                                                    | thread_rel_spawn src0 tgt0 rdiff0 tid0 itrS0 fspo0
                                                        varg0 arg0 bd0 NEQ00 NEQold SRC1 TGT1 PRE1 REL1 =>
                                                        exact thread_rel.thread_rel_spawn
                                                          (Γ := Γ) (α := α) (β := β)
                                                          (sp := SMod.sp_from md) (cid := ntid)
                                                          (src := src) (tgt := tgt)
                                                          (r_diff := rd) (tid := i)
                                                          (itrS := itrS0) (fspo := fspo0)
                                                          (varg := varg0) (arg := arg0) (bd := bd0)
                                                          NEQ00 (fun h => Hi_ntid h.symm)
                                                          SRC1 TGT1 PRE1 REL1
                                                    | thread_rel_yield src0 tgt0 rdiff0 tid0 itrS0 itrT0
                                                        Qo1 NEQold RET1 SRC1 TGT1 REL1 =>
                                                        exact thread_rel.thread_rel_yield
                                                          (Γ := Γ) (α := α) (β := β)
                                                          (sp := SMod.sp_from md) (cid := ntid)
                                                          (src := src) (tgt := tgt)
                                                          (r_diff := rd) (tid := i)
                                                          (itrS := itrS0) (itrT := itrT0) (Qo := Qo1)
                                                          (fun h => Hi_ntid h.symm)
                                                          RET1 SRC1 TGT1 REL1
                                            · exact smj_lt_mid_top
                                            · exact smj_lt_mid_top
                      | none =>
                          rcases PRE0 with ⟨P, Q, HPQ, HPRE⟩
                          have Hvarg_arg : varg = arg := by
                            apply Own_bupd_pure_soundness (a := r_s) WFR
                            rcases (show fspec_to_rel fspec_trivial P Q from by
                              simpa [or_else] using HPQ) with ⟨idx, HP, _HQ⟩
                            subst P
                            iintro S
                            ihave H1 := RS1 $$ S
                            imod H1 with ⟨_A, TYW, RsNtid, _Rt2⟩
                            ihave ⟨T, Y, W⟩ := TYW
                            ihave HPure := HPRE $$ RsNtid Y T W
                            imodintro
                            isimp only [fspec_trivial, fspec_mk] at HPure
                            iexact HPure
                          subst arg
                          let tgtAfterNoneRet :
                              Citree.{g} (crisE.{g} «Σ»)
                                (Any.t.{g}) :=
                            ITree.bind (bd varg)
                              (fun vret : Any.t.{g} =>
                                elim_spawnee_postcond
                                  (Γ := Γ) (α := α) (β := β) none vret)
                          let tgtAfterNoneTau :
                              Citree.{g} (crisE.{g} «Σ»)
                                (Any.t.{g}) :=
                            Tau tgtAfterNoneRet
                          refine gsim_tau_tgt (k := tgtAfterNoneTau) (Hi := ?_)
                            (SIM := ?_)
                          · have Htgt_ntid :
                                (tgts.set cid (⇓cris (tgtAfterYieldK ())))[ntid]? =
                                  some TGT := by
                              simpa [List.getElem?_set, NEQ] using HTGT
                            rw [Htgt_ntid, TGT0]
                            apply congrArg some
                            apply congrArg (fun itr =>
                              ModTr.trans (Any.t.{g}) itr)
                            dsimp only [tgtAfterNoneTau, tgtAfterNoneRet]
                            unfold elim_spawnee_precond
                            rw [itreeS.bind_tau]
                            rw [itreeS.bind_tau]
                            rw [itreeS.bind_ret_l]
                          · refine gsim_tau_tgt (k := tgtAfterNoneRet) (Hi := ?_)
                              (SIM := ?_)
                            · have LEN_tgts :
                                  ntid <
                                    (tgts.set cid (⇓cris (tgtAfterYieldK ()))).length := by
                                simp [List.length_set]
                                omega
                              rw [List.getElem?_set_self LEN_tgts]
                            · refine gsim_tau_src (k := Tau itrS) (Hi := ?_)
                                (SIM := ?_)
                              · have Hsrc_ntid :
                                    (srcs.set cid (⇓cris (srcAfterYieldK ())))[ntid]? =
                                      some SRC := by
                                  simpa [List.getElem?_set, NEQ] using HSRC
                                rw [Hsrc_ntid, SRC0]
                              · refine gsim_tau_src (k := itrS) (Hi := ?_)
                                  (SIM := ?_)
                                · have LEN_srcs :
                                      ntid <
                                        (srcs.set cid (⇓cris (srcAfterYieldK ()))).length := by
                                    simp [List.length_set]
                                    omega
                                  rw [List.getElem?_set_self LEN_srcs]
                                · repeat rw [List.set_set]
                                  let unitv : EventUnit.{g} := PUnit.unit
                                  have HcihRS : (Own r_s : iProp «Σ») ⊢
                                      iprop(|==>
                                        ((ownsList («Σ» := «Σ»)
                                            (rs_diff.set ntid (cUnit «Σ»))) ∗
                                          Own rt2 ∗ (TIDAUTH ntid) ∗
                                          (YIELDAUTH
                                            (rs_diff.set ntid (cUnit «Σ»)).length))) := by
                                    rw [List.length_set]
                                    iintro S
                                    imod Hr_t1b $$ S with ⟨O1, O2⟩
                                    ihave H2 := Hr_t2b $$ O1
                                    ihave ⟨A, TA, YA⟩ := H2
                                    ihave H3 := Hr_t3b $$ O2
                                    ihave ⟨_TYW, _RsNtid, Rt2⟩ := H3
                                    imodintro
                                    isplitl [A]
                                    · iexact A
                                    · isplitl [Rt2]
                                      · iexact Rt2
                                      · isplitl [TA]
                                        · iexact TA
                                        · iexact YA
                                  apply Paco.gpaco7_step (gf_mon := gsim_mon)
                                  apply _gsim.gsim_progress
                                    (ps0 := smj_mid) (pt0 := smj_mid)
                                  · gbase
                                    refine CIH r_s rt2
                                      (rs_diff.set ntid (cUnit «Σ»))
                                      (List.set
                                        (srcs.set cid (⇓cris (srcAfterYieldK ())))
                                        ntid (⇓cris itrS))
                                      (List.set
                                        (tgts.set cid (⇓cris (tgtAfterYieldK ())))
                                        ntid (⇓cris tgtAfterNoneRet))
                                      ntid st smj_mid smj_mid ?_ WFR WFST HcihRS
                                    refine ⟨?_, ?_, ?_⟩
                                    · simp [List.length_set, EQLEN2]
                                    · simp [List.length_set, EQLEN]
                                    · intro i rd src tgt Hrd Hsrc Htgt
                                      by_cases Hi_ntid : i = ntid
                                      · subst i
                                        have Hrd_some :
                                            some (cUnit «Σ») = some rd := by
                                          simpa [List.getElem?_set_self Hntid_len] using Hrd
                                        cases Hrd_some
                                        have Hsrc_some :
                                            some (⇓cris itrS) = some src := by
                                          have Hlen_src :
                                              ntid <
                                                (srcs.set cid
                                                  (⇓cris (srcAfterYieldK ()))).length := by
                                            simp [List.length_set]
                                            omega
                                          simpa [List.getElem?_set_self Hlen_src] using Hsrc
                                        cases Hsrc_some
                                        have Htgt_some :
                                            some (⇓cris tgtAfterNoneRet) = some tgt := by
                                          have Hlen_tgt :
                                              ntid <
                                                (tgts.set cid
                                                  (⇓cris (tgtAfterYieldK ()))).length := by
                                            simp [List.length_set]
                                            omega
                                          simpa [List.getElem?_set_self Hlen_tgt] using Htgt
                                        cases Htgt_some
                                        exact thread_rel.thread_rel_body
                                          (Γ := Γ) (α := α) (β := β)
                                          (sp := SMod.sp_from md) (cid := ntid)
                                          (itrS := itrS) (itrT := bd varg)
                                          (src := ⇓cris itrS)
                                          (tgt := ⇓cris tgtAfterNoneRet)
                                          (r_diff := cUnit «Σ») (tid := ntid)
                                          (Qo := none)
                                          (fun h => False.elim (NEQ0 h))
                                          rfl REL0 rfl
                                          (by dsimp only [tgtAfterNoneRet])
                                      · by_cases Hi_cid : i = cid
                                        · subst i
                                          have Hrd_orig : rs_diff[cid]? = some rd := by
                                            simpa [List.getElem?_set, Hntid_cid] using Hrd
                                          have Hrd_some :
                                              some (cUnit «Σ») = some rd := by
                                            simpa [Hrd_orig] using x2.symm
                                          cases Hrd_some
                                          have Hsrc_some :
                                              some (⇓cris (srcAfterYieldK ())) =
                                                some src := by
                                            have Hlen_src : cid < srcs.length := by
                                              omega
                                            simpa [List.getElem?_set, Hntid_cid,
                                              List.getElem?_set_self Hlen_src] using Hsrc
                                          cases Hsrc_some
                                          have Htgt_some :
                                              some (⇓cris (tgtAfterYieldK ())) =
                                                some tgt := by
                                            have Hlen_tgt : cid < tgts.length := by
                                              omega
                                            simpa [List.getElem?_set, Hntid_cid,
                                              List.getElem?_set_self Hlen_tgt] using Htgt
                                          cases Htgt_some
                                          exact thread_rel.thread_rel_yield
                                            (Γ := Γ) (α := α) (β := β)
                                            (sp := SMod.sp_from md) (cid := ntid)
                                            (src := ⇓cris (srcAfterYieldK ()))
                                            (tgt := ⇓cris (tgtAfterYieldK ()))
                                            (r_diff := cUnit «Σ») (tid := cid)
                                            (itrS := ktrS unitv) (itrT := ktrT unitv)
                                            (Qo := Qo) Hntid_cid «RET»
                                            (by
                                              dsimp only [srcAfterYieldK, unitv]
                                              unfold ElimRel.cRet
                                              rw [itreeS.bind_tau]
                                              rw [itreeS.bind_ret_l])
                                            (by
                                              dsimp only [tgtAfterYieldK, unitv]
                                              rw [Hstid]
                                              unfold ElimRel.triggerAssume ElimRel.cRet
                                              rw [itreeS.bind_tau]
                                              rw [itreeS.bind_bind]
                                              rw [itreeS.bind_tau]
                                              rw [itreeS.bind_ret_l])
                                            (KTR unitv)
                                        · have Hrd_orig : rs_diff[i]? = some rd := by
                                            simpa [List.getElem?_set, Hi_ntid,
                                              Ne.symm Hi_ntid] using Hrd
                                          have Hsrc_mid :
                                              (srcs.set cid
                                                (⇓cris (srcAfterYieldK ())))[i]? =
                                                some src := by
                                            simpa [List.getElem?_set, Hi_ntid,
                                              Ne.symm Hi_ntid] using Hsrc
                                          have Hsrc_orig : srcs[i]? = some src := by
                                            simpa [List.getElem?_set, Hi_cid,
                                              Ne.symm Hi_cid] using Hsrc_mid
                                          have Htgt_mid :
                                              (tgts.set cid
                                                (⇓cris (tgtAfterYieldK ())))[i]? =
                                                some tgt := by
                                            simpa [List.getElem?_set, Hi_ntid,
                                              Ne.symm Hi_ntid] using Htgt
                                          have Htgt_orig : tgts[i]? = some tgt := by
                                            simpa [List.getElem?_set, Hi_cid,
                                              Ne.symm Hi_cid] using Htgt_mid
                                          have Rold :=
                                            REL i src tgt rd Hsrc_orig Htgt_orig Hrd_orig
                                          cases Rold with
                                          | thread_rel_body itrS0 itrT0 src0 tgt0 rdiff0 tid0
                                              Qo1 RET1 TEQ REL1 SRC1 TGT1 =>
                                              exact False.elim (Hi_cid TEQ.symm)
                                          | thread_rel_spawn src0 tgt0 rdiff0 tid0 itrS0 fspo0
                                              varg0 arg0 bd0 NEQ00 NEQold SRC1 TGT1 PRE1 REL1 =>
                                              exact thread_rel.thread_rel_spawn
                                                (Γ := Γ) (α := α) (β := β)
                                                (sp := SMod.sp_from md) (cid := ntid)
                                                (src := src) (tgt := tgt)
                                                (r_diff := rd) (tid := i)
                                                (itrS := itrS0) (fspo := fspo0)
                                                (varg := varg0) (arg := arg0) (bd := bd0)
                                                NEQ00 (fun h => Hi_ntid h.symm)
                                                SRC1 TGT1 PRE1 REL1
                                          | thread_rel_yield src0 tgt0 rdiff0 tid0 itrS0 itrT0
                                              Qo1 NEQold RET1 SRC1 TGT1 REL1 =>
                                              exact thread_rel.thread_rel_yield
                                                (Γ := Γ) (α := α) (β := β)
                                                (sp := SMod.sp_from md) (cid := ntid)
                                                (src := src) (tgt := tgt)
                                                (r_diff := rd) (tid := i)
                                                (itrS := itrS0) (itrT := itrT0) (Qo := Qo1)
                                                (fun h => Hi_ntid h.symm)
                                                RET1 SRC1 TGT1 REL1
                                  · exact smj_lt_mid_top
                                  · exact smj_lt_mid_top
                  | thread_rel_yield src tgt r_diff tid itrS itrT Qo0 NEQ RET0 SRC0 TGT0 REL0 =>
                      simp only [List.set_set]
                      let tgtAssumeP : iProp «Σ» :=
                        iprop((TID ntid) ∗ (YIELD ntid) ∗
                          (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))
                      let tgtAfterRet :
                          Citree.{g} (crisE.{g} «Σ»)
                            (Any.t.{g}) :=
                        ITree.bind itrT
                          (fun vret : Any.t.{g} =>
                            elim_spawnee_postcond
                              (Γ := Γ) (α := α) (β := β) Qo0 vret)
                      let tgtAssumeK : Unit →
                          Citree.{g} (crisE.{g} «Σ»)
                            (Any.t.{g}) :=
                        fun _ => Tau tgtAfterRet
                      let tgtAfterAssume :
                          Citree.{g} (crisE.{g} «Σ»)
                            (Any.t.{g}) :=
                        crisAssume tgtAssumeP tgtAssumeK
                      refine gsim_tau_tgt (k := tgtAfterAssume) (Hi := ?_)
                        (SIM := ?_)
                      · have Htgt_ntid :
                            (tgts.set cid (⇓cris (tgtAfterYieldK ())))[ntid]? =
                              some TGT := by
                          simpa [List.getElem?_set, NEQ] using HTGT
                        rw [Htgt_ntid, TGT0]
                      · refine gsim_Assume_tgt (P := tgtAssumeP)
                          (k := tgtAssumeK) (Hi := ?_) (SIM := ?_)
                        · have LEN_tgts :
                              ntid <
                                (tgts.set cid (⇓cris (tgtAfterYieldK ()))).length := by
                            simp [List.length_set]
                            omega
                          rw [List.getElem?_set_self LEN_tgts]
                        · refine ⟨r_t2b, TVALIDb, ?_, ?_⟩
                          · iintro H
                            ihave H3 := Hr_t3b $$ H
                            ihave ⟨TYW, _RsNtid, Rt2⟩ := H3
                            ihave ⟨T, Y, W⟩ := TYW
                            imodintro
                            dsimp only [tgtAssumeP]
                            isplitl [T Y W]
                            · isplitl [T]
                              · iexact T
                              · isplitl [Y]
                                · iexact Y
                                · iexact W
                            · iexact Rt2
                          · refine gsim_tau_tgt (k := tgtAfterRet) (Hi := ?_)
                              (SIM := ?_)
                            · have LEN_tgts :
                                  ntid <
                                    (List.set
                                      (tgts.set cid (⇓cris (tgtAfterYieldK ())))
                                      ntid (⇓cris tgtAfterAssume)).length := by
                                simp [List.length_set]
                                omega
                              rw [List.getElem?_set_self LEN_tgts]
                            · refine gsim_tau_src (k := itrS) (Hi := ?_)
                                (SIM := ?_)
                              · have Hsrc_ntid :
                                    (srcs.set cid (⇓cris (srcAfterYieldK ())))[ntid]? =
                                      some SRC := by
                                  simpa [List.getElem?_set, NEQ] using HSRC
                                rw [Hsrc_ntid, SRC0]
                              · repeat rw [List.set_set]
                                let unitv : EventUnit.{g} := PUnit.unit
                                have HcihRS : (Own r_s : iProp «Σ») ⊢
                                    iprop(|==>
                                      ((ownsList («Σ» := «Σ»)
                                          (rs_diff.set ntid (cUnit «Σ»))) ∗
                                        Own r_t2b ∗ (TIDAUTH ntid) ∗
                                        (YIELDAUTH
                                          (rs_diff.set ntid (cUnit «Σ»)).length))) := by
                                  rw [List.length_set]
                                  iintro S
                                  imod Hr_t1b $$ S with ⟨O1, O2⟩
                                  ihave H2 := Hr_t2b $$ O1
                                  ihave ⟨A, TA, YA⟩ := H2
                                  imodintro
                                  isplitl [A]
                                  · iexact A
                                  · isplitl [O2]
                                    · iexact O2
                                    · isplitl [TA]
                                      · iexact TA
                                      · iexact YA
                                apply Paco.gpaco7_step (gf_mon := gsim_mon)
                                apply _gsim.gsim_progress
                                  (ps0 := smj_mid) (pt0 := smj_mid)
                                · gbase
                                  refine CIH r_s r_t2b
                                    (rs_diff.set ntid (cUnit «Σ»))
                                    (List.set
                                      (srcs.set cid (⇓cris (srcAfterYieldK ())))
                                      ntid (⇓cris itrS))
                                    (List.set
                                      (tgts.set cid (⇓cris (tgtAfterYieldK ())))
                                      ntid (⇓cris tgtAfterRet))
                                    ntid st smj_mid smj_mid ?_ WFR WFST HcihRS
                                  refine ⟨?_, ?_, ?_⟩
                                  · simp [List.length_set, EQLEN2]
                                  · simp [List.length_set, EQLEN]
                                  · intro i rd src tgt Hrd Hsrc Htgt
                                    by_cases Hi_ntid : i = ntid
                                    · subst i
                                      have Hrd_some :
                                          some (cUnit «Σ») = some rd := by
                                        simpa [List.getElem?_set_self Hntid_len] using Hrd
                                      cases Hrd_some
                                      have Hsrc_some :
                                          some (⇓cris itrS) = some src := by
                                        have Hlen_src :
                                            ntid <
                                              (srcs.set cid
                                                (⇓cris (srcAfterYieldK ()))).length := by
                                          simp [List.length_set]
                                          omega
                                        simpa [List.getElem?_set_self Hlen_src] using Hsrc
                                      cases Hsrc_some
                                      have Htgt_some :
                                          some (⇓cris tgtAfterRet) = some tgt := by
                                        have Hlen_tgt :
                                            ntid <
                                              (tgts.set cid
                                                (⇓cris (tgtAfterYieldK ()))).length := by
                                          simp [List.length_set]
                                          omega
                                        simpa [List.getElem?_set_self Hlen_tgt] using Htgt
                                      cases Htgt_some
                                      exact thread_rel.thread_rel_body
                                        (Γ := Γ) (α := α) (β := β)
                                        (sp := SMod.sp_from md) (cid := ntid)
                                        (itrS := itrS) (itrT := itrT)
                                        (src := ⇓cris itrS)
                                        (tgt := ⇓cris tgtAfterRet)
                                        (r_diff := cUnit «Σ») (tid := ntid)
                                        (Qo := Qo0) RET0 rfl REL0 rfl
                                        (by dsimp only [tgtAfterRet])
                                    · by_cases Hi_cid : i = cid
                                      · subst i
                                        have Hrd_orig : rs_diff[cid]? = some rd := by
                                          simpa [List.getElem?_set, Hntid_cid] using Hrd
                                        have Hrd_some :
                                            some (cUnit «Σ») = some rd := by
                                          simpa [Hrd_orig] using x2.symm
                                        cases Hrd_some
                                        have Hsrc_some :
                                            some (⇓cris (srcAfterYieldK ())) =
                                              some src := by
                                          have Hlen_src : cid < srcs.length := by
                                            omega
                                          simpa [List.getElem?_set, Hntid_cid,
                                            List.getElem?_set_self Hlen_src] using Hsrc
                                        cases Hsrc_some
                                        have Htgt_some :
                                            some (⇓cris (tgtAfterYieldK ())) =
                                              some tgt := by
                                          have Hlen_tgt : cid < tgts.length := by
                                            omega
                                          simpa [List.getElem?_set, Hntid_cid,
                                            List.getElem?_set_self Hlen_tgt] using Htgt
                                        cases Htgt_some
                                        exact thread_rel.thread_rel_yield
                                          (Γ := Γ) (α := α) (β := β)
                                          (sp := SMod.sp_from md) (cid := ntid)
                                          (src := ⇓cris (srcAfterYieldK ()))
                                          (tgt := ⇓cris (tgtAfterYieldK ()))
                                          (r_diff := cUnit «Σ») (tid := cid)
                                          (itrS := ktrS unitv) (itrT := ktrT unitv)
                                          (Qo := Qo) Hntid_cid «RET»
                                          (by
                                            dsimp only [srcAfterYieldK, unitv]
                                            unfold ElimRel.cRet
                                            rw [itreeS.bind_tau]
                                            rw [itreeS.bind_ret_l])
                                          (by
                                            dsimp only [tgtAfterYieldK, unitv]
                                            rw [Hstid]
                                            unfold ElimRel.triggerAssume ElimRel.cRet
                                            rw [itreeS.bind_tau]
                                            rw [itreeS.bind_bind]
                                            rw [itreeS.bind_tau]
                                            rw [itreeS.bind_ret_l])
                                          (KTR unitv)
                                      · have Hrd_orig : rs_diff[i]? = some rd := by
                                          simpa [List.getElem?_set, Hi_ntid,
                                            Ne.symm Hi_ntid] using Hrd
                                        have Hsrc_mid :
                                            (srcs.set cid
                                              (⇓cris (srcAfterYieldK ())))[i]? =
                                              some src := by
                                          simpa [List.getElem?_set, Hi_ntid,
                                            Ne.symm Hi_ntid] using Hsrc
                                        have Hsrc_orig : srcs[i]? = some src := by
                                          simpa [List.getElem?_set, Hi_cid,
                                            Ne.symm Hi_cid] using Hsrc_mid
                                        have Htgt_mid :
                                            (tgts.set cid
                                              (⇓cris (tgtAfterYieldK ())))[i]? =
                                              some tgt := by
                                          simpa [List.getElem?_set, Hi_ntid,
                                            Ne.symm Hi_ntid] using Htgt
                                        have Htgt_orig : tgts[i]? = some tgt := by
                                          simpa [List.getElem?_set, Hi_cid,
                                            Ne.symm Hi_cid] using Htgt_mid
                                        have Rold :=
                                          REL i src tgt rd Hsrc_orig Htgt_orig Hrd_orig
                                        cases Rold with
                                        | thread_rel_body itrS0 itrT0 src0 tgt0 rdiff0 tid0
                                            Qo1 RET1 TEQ REL1 SRC1 TGT1 =>
                                            exact False.elim (Hi_cid TEQ.symm)
                                        | thread_rel_spawn src0 tgt0 rdiff0 tid0 itrS0 fspo0
                                            varg0 arg0 bd0 NEQ00 NEQold SRC1 TGT1 PRE1 REL1 =>
                                            exact thread_rel.thread_rel_spawn
                                              (Γ := Γ) (α := α) (β := β)
                                              (sp := SMod.sp_from md) (cid := ntid)
                                              (src := src) (tgt := tgt)
                                              (r_diff := rd) (tid := i)
                                              (itrS := itrS0) (fspo := fspo0)
                                              (varg := varg0) (arg := arg0) (bd := bd0)
                                              NEQ00 (fun h => Hi_ntid h.symm)
                                              SRC1 TGT1 PRE1 REL1
                                        | thread_rel_yield src0 tgt0 rdiff0 tid0 itrS0 itrT0
                                            Qo1 NEQold RET1 SRC1 TGT1 REL1 =>
                                            exact thread_rel.thread_rel_yield
                                              (Γ := Γ) (α := α) (β := β)
                                              (sp := SMod.sp_from md) (cid := ntid)
                                              (src := src) (tgt := tgt)
                                              (r_diff := rd) (tid := i)
                                              (itrS := itrS0) (itrT := itrT0) (Qo := Qo1)
                                              (fun h => Hi_ntid h.symm)
                                              RET1 SRC1 TGT1 REL1
                                · exact smj_lt_mid_top
                                · exact smj_lt_mid_top
              · have Hsrc_none :
                    (srcs.set cid (⇓cris (srcAfterYieldK ())))[ntid]? = none := by
                  rw [List.getElem?_eq_none_iff, List.length_set]
                  omega
                rw [interpThread_none (Hi := Hsrc_none)]
                apply gpaco7_step (gf := @_gsim.{g,g+1,g+1})
                  (clo := cpn7 (@_gsim.{g,g+1,g+1})) gsim_mon
                apply _gsim.gsim_tauL (ps0 := smj_top)
                unfold triggerUB unwrapU impossibleU
                apply _gsim.gsim_takeL (ps0 := smj_top)
                intro x
                cases x.down.down

end

end CRIS
