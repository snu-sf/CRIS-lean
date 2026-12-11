/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.ElimRel
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Precondition cancellation step (CRIS port)

Lean port of `theories/cancellation/CancelPre.v`.
-/

set_option linter.style.nameCheck false
set_option linter.unusedVariables false

universe g

namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

private theorem list_set_set_same {A : Type u} (l : List A) (i : Nat) (a b : A) :
    (l.set i a).set i b = l.set i b := by
  apply List.ext_getElem?
  intro j
  simp [List.getElem?_set]

private theorem list_lookup_set_self {A : Type u} {l : List A} {i : Nat} (h : i < l.length)
    (a : A) : (l.set i a)[i]? = some a := by
  simp [h]

omit [concGS «Σ»] in
private theorem ownsList_set_same (rs : List (GRAUR «Σ»)) (cid : Nat)
    (h : rs[cid]? = some (cUnit «Σ»)) :
    ownsList («Σ» := «Σ») (rs.set cid (cUnit «Σ»)) = ownsList («Σ» := «Σ») rs := by
  have hlt : cid < rs.length := Iris.Std.List.lookup_lt_Some h
  have hget : rs[cid] = cUnit «Σ» := by
    exact Option.some.inj (by
      simpa [List.getElem?_eq_getElem hlt] using h)
  have hset : rs.set cid (cUnit «Σ») = rs := by
    simpa [hget] using (List.set_getElem_self («as» := rs) hlt)
  simp [hset]

@[rocq_alias cancel_pre]
theorem cancel_pre
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») :
    ∀ (r_i r_s r_t : GRAUR «Σ»)
      (rs_diff : List (GRAUR «Σ»))
      (srcs tgts : List (lmodThread.{g} «Σ»))
      (cid : Nat)
      (st : GMap key (Option (Any.t.{g})))
      (ps pt : smj)
      (varg : Any.t.{g})
      (fspo fspo' : Option (fspec_rel.{g} «Σ»))
      (Qo'' : Option (postRel.{g} «Σ»))
      (itrS : crisAnyThread.{g} «Σ»)
      (ktrT : (elimPrecondResult.{g} «Σ») → crisAnyThread.{g} «Σ»)
      (r : GSimRel.{g,g+1,g+1}),
      SMod.cancellable md →
      (∀ itr_s itr_t st (r_s r_t r_diff : GRAUR «Σ»),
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
                (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
            cid (srcs.set cid itr_s) (st, r_s))
          (interpThread
            (LMod.prog (Mod.to_lmod
              (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                sp md)) r_i))
            cid (tgts.set cid itr_t) (st, r_t))) →
      rs_diff.length = srcs.length →
      srcs.length = tgts.length →
      (∀ i z x y, rs_diff[i]? = some z →
        srcs[i]? = some x → tgts[i]? = some y →
        thread_rel (Γ := Γ) (α := α) (β := β) sp cid i z x y) →
      ✓ r_s →
      Iris.Std.FinMap.map_Forall (fun _ x => x.isSome) st →
      (Own r_s ⊢ iprop(|==>
        ((ownsList («Σ» := «Σ») rs_diff) ∗ Own r_t ∗
          (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length)))) →
      cid < srcs.length →
      rs_diff[cid]? = some (cUnit «Σ») →
      srcs[cid]? = some (⇓cris (Tau (Tau (Tau itrS)))) →
      tgts[cid]? = some (⇓cris
        (ITree.bind
          (elim_precond (Γ := Γ) (α := α) (β := β) true fspo fspo' varg)
          (fun x : (elimPrecondResult.{g} «Σ») =>
            ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo'' vret)))) →
      (cid = 0 → retIdentityPost («Σ» := «Σ») Qo'') →
      (∀ P Q, fspec_flat fspo P Q →
        ∃ P' Q', fspec_flat fspo' P' Q' ∧
          (∀ arg, P varg arg ⊢ |==> P' varg arg) ∧
          upaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _ sp) Bot4
            (Any.t.{g}) (cUnit «Σ») itrS
            (ktrT
              (if fspo.isSome then some Q else none,
               if fspo'.isSome then some Q' else none,
               varg))) →
      gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) Bot7 r
        (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq ps pt
        (interpThread
          (LMod.prog (Mod.to_lmod
            (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
          cid srcs (st, r_s))
        (interpThread
          (LMod.prog (Mod.to_lmod
            (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
              sp md)) r_i))
          cid tgts (st, r_t)) := by
  intro r_i r_s r_t rs_diff srcs tgts cid st ps pt varg fspo fspo' Qo''
    itrS ktrT r WFS KEY EQLEN2 EQLEN REL WFR WFST RS LEN x2 x0 x1 «RET» KTR
  refine gsim_tau_src (Hi := x0) ?_
  refine gsim_tau_src (Hi := list_lookup_set_self LEN (⇓cris (Tau (Tau itrS)))) ?_
  refine gsim_tau_src
    (Hi := list_lookup_set_self (by simpa using LEN) (⇓cris (Tau itrS))) ?_
  cases fspo with
  | none =>
      let P0 : Any.t.{g} → Any.t.{g} → iProp «Σ» :=
        fun varg arg => iprop(⌜varg = arg⌝)
      let Q0 : Any.t.{g} → Any.t.{g} → iProp «Σ» :=
        fun vret ret => iprop(⌜vret = ret⌝)
      have Hflat0 : fspec_flat (none : Option (fspec_rel.{g} «Σ»)) P0 Q0 := by
        dsimp [fspec_flat, or_else, fspec_to_rel, fspec_trivial, idx_to_rel, P0, Q0]
        exact ⟨PUnit.unit, rfl, rfl⟩
      have HK := KTR P0 Q0 Hflat0
      rcases HK with ⟨P', Q', Hflat', Hpre, HrelUp⟩
      cases fspo' with
      | none =>
          let postK :
              (elimPrecondResult.{g} «Σ») →
                crisAnyThread.{g} «Σ» :=
            fun x =>
              ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                  Qo'' vret)
          let result : elimPrecondResult.{g} «Σ» :=
            (none, none, varg)
          refine gsim_tau_tgt (k := Tau (Tau (postK result))) (Hi := ?_) ?_
          · simpa [elim_precond, postK, result, itreeS.bind_bind, itreeS.bind_tau,
              itreeS.bind_ret_l] using x1
          · refine gsim_tau_tgt (k := Tau (postK result)) (Hi := ?_) ?_
            · simpa using
                list_lookup_set_self
                  (l := tgts) (i := cid) (by omega)
                  (⇓cris (Tau (Tau (postK result))))
            · refine gsim_tau_tgt (k := postK result) (Hi := ?_) ?_
              · simpa using
                  list_lookup_set_self
                    (l := (tgts.set cid (⇓cris (Tau (Tau (postK result))))))
                    (i := cid) (by simp [List.length_set]; omega)
                    (⇓cris (Tau (postK result)))
              · have RSkey :
                    (Own r_s : iProp «Σ») ⊢ iprop(|==>
                      ((ownsList («Σ» := «Σ»)
                          (rs_diff.set cid (cUnit «Σ»))) ∗ Own r_t ∗
                        (TIDAUTH cid) ∗
                        (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length))) := by
                  simpa [ownsList_set_same rs_diff cid x2, List.length_set] using RS
                have Hrel :
                    elim_rel (Γ := Γ) (α := α) (β := β) sp
                      (Any.t.{g}) (cUnit «Σ») itrS
                      (ktrT result) := by
                  dsimp [elim_rel, result] at HrelUp ⊢
                  rcases HrelUp with Hrel | Hbot
                  · exact Hrel
                  · cases Hbot
                have Trel :
                    thread_rel (Γ := Γ) (α := α) (β := β) sp cid cid
                      (cUnit «Σ») (⇓cris itrS) (⇓cris (postK result)) := by
                  refine thread_rel.thread_rel_body (sp := sp) (cid := cid)
                    (itrS := itrS) (itrT := ktrT result)
                    (src := ⇓cris itrS) (tgt := ⇓cris (postK result))
                    (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo'')
                    «RET» rfl Hrel rfl ?_
                  dsimp [postK]
                have HsrcSet :
                    (((srcs.set cid (⇓cris (Tau (Tau itrS)))).set cid
                          (⇓cris (Tau itrS))).set cid (⇓cris itrS)) =
                      srcs.set cid (⇓cris itrS) := by
                  rw [list_set_set_same
                    (l := srcs) (i := cid)
                    (a := ⇓cris (Tau (Tau itrS)))
                    (b := ⇓cris (Tau itrS))]
                  rw [list_set_set_same
                    (l := srcs) (i := cid)
                    (a := ⇓cris (Tau itrS)) (b := ⇓cris itrS)]
                rw [HsrcSet]
                simpa [list_set_set_same] using
                  KEY (⇓cris itrS) (⇓cris (postK result)) st
                    r_s r_t (cUnit «Σ») WFR WFST RSkey LEN Trel
      | some fsp' =>
          let postK :
              (elimPrecondResult.{g} «Σ») →
                crisAnyThread.{g} «Σ» :=
            fun x =>
              ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                  Qo'' vret)
          let resultFor
              (PQ' : FSpec.{g} «Σ» fsp')
              (varg' : Any.t.{g}) :
              elimPrecondResult.{g} «Σ» :=
            (none, some PQ'.Postcond, varg')
          let afterAssume
              (PQ' : FSpec.{g} «Σ» fsp')
              (varg' : Any.t.{g}) :
              crisAnyThread.{g} «Σ» :=
            ITree.bind
              (ITree.bind
                (ElimRel.triggerAssume (PQ'.Precond varg' varg))
                (fun _ => Tau (ElimRel.cRet (resultFor PQ' varg'))))
              postK
          let afterAny
              (PQ' : FSpec.{g} «Σ» fsp')
              (varg' : Any.t.{g}) :
              crisAnyThread.{g} «Σ» :=
            Tau (afterAssume PQ' varg')
          let afterTakeAny
              (PQ' : FSpec.{g} «Σ» fsp') :
              crisAnyThread.{g} «Σ» :=
            crisTake (Any.t.{g}) (afterAny PQ')
          let afterFsp' :
              FSpec.{g} «Σ» fsp' →
                crisAnyThread.{g} «Σ» :=
            fun PQ' => Tau (afterTakeAny PQ')
          let FspW : FSpec.{g} «Σ» fsp' :=
            FSpec_mk P' Q' Hflat'
          refine gsim_tau_tgt
            (k := crisTake (FSpec.{g} «Σ» fsp') afterFsp')
            (Hi := ?_) ?_
          · simpa [elim_precond, afterFsp', afterTakeAny, afterAny, afterAssume,
              postK, resultFor, ElimRel.takeFSpec, ElimRel.takeAny, crisTake,
              crisCore, itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l] using x1
          · refine gsim_Take_tgt (X := FSpec.{g} «Σ» fsp')
              (k := afterFsp') (Hi := ?_) ?_
            · simpa using
                list_lookup_set_self
                  (l := tgts) (i := cid) (by omega)
                  (⇓cris (crisTake (FSpec.{g} «Σ» fsp') afterFsp'))
            · refine ⟨FspW, ?_⟩
              refine gsim_tau_tgt (k := afterTakeAny FspW) (Hi := ?_) ?_
              · simpa [afterFsp'] using
                  list_lookup_set_self
                    (l := (tgts.set cid
                      (⇓cris (crisTake (FSpec.{g} «Σ» fsp') afterFsp'))))
                    (i := cid) (by simp [List.length_set]; omega)
                    (⇓cris (afterFsp' FspW))
              · refine gsim_Take_tgt (X := Any.t.{g})
                  (k := afterAny FspW) (Hi := ?_) ?_
                · simpa [afterTakeAny] using
                    list_lookup_set_self
                      (l := ((tgts.set cid
                        (⇓cris (crisTake (FSpec.{g} «Σ» fsp') afterFsp'))).set
                        cid (⇓cris (afterFsp' FspW))))
                      (i := cid) (by simp [List.length_set]; omega)
                      (⇓cris (afterTakeAny FspW))
                · let ArgW : Any.t.{g} := varg
                  refine ⟨ArgW, ?_⟩
                  let Passume : iProp «Σ» := FspW.Precond ArgW varg
                  let afterAssumeCont : Unit → crisAnyThread.{g} «Σ» :=
                    fun _ => Tau (postK (resultFor FspW ArgW))
                  refine gsim_tau_tgt (k := afterAssume FspW ArgW) (Hi := ?_) ?_
                  · simpa [afterAny] using
                      list_lookup_set_self
                        (l := (((tgts.set cid
                          (⇓cris (crisTake (FSpec.{g} «Σ» fsp') afterFsp'))).set
                          cid (⇓cris (afterFsp' FspW))).set cid
                          (⇓cris (afterTakeAny FspW))))
                        (i := cid) (by simp [List.length_set]; omega)
                        (⇓cris (afterAny FspW ArgW))
                  · have HassumeLookup := by
                      simpa [afterAssume, afterAssumeCont, Passume, postK,
                        resultFor, crisAssume, ElimRel.triggerAssume,
                        itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l] using
                        list_lookup_set_self
                          (l := ((((tgts.set cid
                                    (⇓cris
                                      (crisTake (FSpec.{g} «Σ» fsp')
                                        afterFsp'))).set cid
                                  (⇓cris (afterFsp' FspW))).set cid
                                (⇓cris (afterTakeAny FspW))).set cid
                              (⇓cris (afterAny FspW ArgW))))
                          (i := cid) (by simp [List.length_set]; omega)
                          (⇓cris (afterAssume FspW ArgW))
                    have HassumeSet :
                        (((((tgts.set cid
                                  (⇓cris
                                    (crisTake (FSpec.{g} «Σ» fsp')
                                      afterFsp'))).set cid
                                (⇓cris (afterFsp' FspW))).set cid
                              (⇓cris (afterTakeAny FspW))).set cid
                            (⇓cris (afterAny FspW ArgW))).set cid
                          (⇓cris (afterAssume FspW ArgW))) =
                        tgts.set cid (⇓cris (afterAssume FspW ArgW)) := by
                      simp
                    rw [HassumeSet]
                    refine gsim_Assume_tgt (P := Passume) (k := afterAssumeCont)
                      (Hi := by
                        simpa [afterAssume, afterAssumeCont, Passume, postK,
                          resultFor, crisAssume, ElimRel.triggerAssume,
                          itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l] using
                          HassumeLookup) ?_
                    refine ⟨r_t, ?_, ?_, ?_⟩
                    · apply Own_wand_valid (a1 := r_s) (a2 := r_t) (VALID := WFR)
                      iintro S
                      imod RS $$ S with ⟨Hrs, Ht, Htid, Hyield⟩
                      iexact Ht
                    · dsimp [Passume, FspW, ArgW]
                      iintro Ht
                      ihave HP0 : P0 varg varg
                      · dsimp [P0]
                        ipure_intro
                        rfl
                      imod Hpre varg $$ HP0 with HP'
                      imodintro
                      isplitl [HP']
                      · iexact HP'
                      · iexact Ht
                    · refine gsim_tau_tgt (k := postK (resultFor FspW ArgW))
                        (Hi := ?_) ?_
                      · simpa [afterAssumeCont] using
                          list_lookup_set_self
                            (l := tgts.set cid (⇓cris (afterAssume FspW ArgW)))
                            (i := cid) (by simp [List.length_set]; omega)
                            (⇓cris (afterAssumeCont ()))
                      · have RSkey :
                            (Own r_s : iProp «Σ») ⊢ iprop(|==>
                              ((ownsList («Σ» := «Σ»)
                                  (rs_diff.set cid (cUnit «Σ»))) ∗ Own r_t ∗
                                (TIDAUTH cid) ∗
                                (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length))) := by
                          simpa [ownsList_set_same rs_diff cid x2, List.length_set] using RS
                        have Hrel :
                            elim_rel (Γ := Γ) (α := α) (β := β) sp
                              (Any.t.{g}) (cUnit «Σ») itrS
                              (ktrT (resultFor FspW ArgW)) := by
                          dsimp [elim_rel, resultFor, FspW, ArgW] at HrelUp ⊢
                          rcases HrelUp with Hrel | Hbot
                          · exact Hrel
                          · cases Hbot
                        have Trel :
                            thread_rel (Γ := Γ) (α := α) (β := β) sp cid cid
                              (cUnit «Σ») (⇓cris itrS)
                              (⇓cris (postK (resultFor FspW ArgW))) := by
                          refine thread_rel.thread_rel_body (sp := sp) (cid := cid)
                            (itrS := itrS) (itrT := ktrT (resultFor FspW ArgW))
                            (src := ⇓cris itrS)
                            (tgt := ⇓cris (postK (resultFor FspW ArgW)))
                            (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo'')
                            «RET» rfl Hrel rfl ?_
                          dsimp [postK]
                        have HsrcSet :
                            (((srcs.set cid (⇓cris (Tau (Tau itrS)))).set cid
                                  (⇓cris (Tau itrS))).set cid (⇓cris itrS)) =
                              srcs.set cid (⇓cris itrS) := by
                          rw [list_set_set_same
                            (l := srcs) (i := cid)
                            (a := ⇓cris (Tau (Tau itrS)))
                            (b := ⇓cris (Tau itrS))]
                          rw [list_set_set_same
                            (l := srcs) (i := cid)
                            (a := ⇓cris (Tau itrS)) (b := ⇓cris itrS)]
                        rw [HsrcSet]
                        simpa [list_set_set_same, afterAssumeCont] using
                          KEY (⇓cris itrS) (⇓cris (postK (resultFor FspW ArgW))) st
                            r_s r_t (cUnit «Σ») WFR WFST RSkey LEN Trel
  | some fsp =>
      let contFspBody : FSpec.{g} «Σ» fsp → crisAnyThread.{g} «Σ» :=
        fun Fsp =>
          ITree.bind
            (ITree.bind ElimRel.chooseAny fun arg =>
              Tau <| ITree.bind
                (ElimRel.triggerGuarantee (Fsp.Precond varg arg)) fun _ =>
                  Tau <| Tau <| ElimRel.cRet (some Fsp.Postcond, arg))
            fun oa : elimPrecondMid.{g} «Σ» =>
              ITree.bind
                (match fspo' with
                | some fsp' =>
                    ITree.bind (ElimRel.takeFSpec fsp') fun PQ' =>
                      Tau <| ITree.bind ElimRel.takeAny fun varg' =>
                        Tau <| ITree.bind
                          (ElimRel.triggerAssume (PQ'.Precond varg' oa.2)) fun _ =>
                            Tau <| ElimRel.cRet (oa.1, some PQ'.Postcond, varg')
                | none =>
                    Tau <| Tau <| ElimRel.cRet (oa.1, none, oa.2))
                fun x : elimPrecondResult.{g} «Σ» =>
                  ITree.bind (ktrT x) fun vret : Any.t.{g} =>
                    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                      Qo'' vret
      let contFsp : FSpec.{g} «Σ» fsp → crisAnyThread.{g} «Σ» :=
        fun Fsp => Tau (contFspBody Fsp)
      have Hchoose :
          tgts[cid]? =
            some (⇓cris (crisChoose (FSpec.{g} «Σ» fsp) contFsp)) := by
        dsimp [contFsp, contFspBody]
        simpa [elim_precond, ElimRel.chooseFSpec, crisChoose, crisCore, itreeS.bind_bind,
          itreeS.bind_tau, itreeS.bind_ret_l]
          using! x1
      refine gsim_Choose_tgt (X := FSpec.{g} «Σ» fsp)
        (k := contFsp) (Hi := Hchoose) ?_
      intro Fsp
      refine gsim_tau_tgt (k := contFspBody Fsp) (Hi := ?_) ?_
      · simpa [contFsp] using
          list_lookup_set_self (by omega) (⇓cris (contFsp Fsp))
      · let contArg : Any.t.{g} → crisAnyThread.{g} «Σ» :=
          fun arg =>
            Tau <| ITree.bind
              (ElimRel.triggerGuarantee (Fsp.Precond varg arg)) fun _ =>
                Tau <| Tau <| ITree.bind
                  (match fspo' with
                  | some fsp' =>
                      ITree.bind (ElimRel.takeFSpec fsp') fun PQ' =>
                        Tau <| ITree.bind ElimRel.takeAny fun varg' =>
                          Tau <| ITree.bind
                            (ElimRel.triggerAssume (PQ'.Precond varg' arg)) fun _ =>
                              Tau <| ElimRel.cRet
                                (some Fsp.Postcond, some PQ'.Postcond, varg')
                  | none =>
                      Tau <| Tau <| ElimRel.cRet (some Fsp.Postcond, none, arg))
                  fun x : elimPrecondResult.{g} «Σ» =>
                    ITree.bind (ktrT x) fun vret : Any.t.{g} =>
                      elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                        Qo'' vret
        have Harg :
            ((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                (⇓cris (contFspBody Fsp)))[cid]? =
              some (⇓cris (crisChoose (Any.t.{g}) contArg)) := by
          dsimp [contArg, contFspBody]
          simpa [contFspBody, ElimRel.chooseAny, crisChoose, crisCore, itreeS.bind_bind,
            itreeS.bind_tau, itreeS.bind_ret_l] using
            list_lookup_set_self
              (l := tgts.set cid (⇓cris (contFsp Fsp))) (i := cid)
              (by simp [List.length_set]; omega) (⇓cris (contFspBody Fsp))
        refine gsim_Choose_tgt (X := Any.t.{g})
          (k := contArg) (Hi := Harg) ?_
        intro arg
        let restAfterMid : crisAnyThread.{g} «Σ» :=
          ITree.bind
            (match fspo' with
            | some fsp' =>
                ITree.bind (ElimRel.takeFSpec fsp') fun PQ' =>
                  Tau <| ITree.bind ElimRel.takeAny fun varg' =>
                    Tau <| ITree.bind
                      (ElimRel.triggerAssume (PQ'.Precond varg' arg)) fun _ =>
                        Tau <| ElimRel.cRet
                          (some Fsp.Postcond, some PQ'.Postcond, varg')
            | none =>
                Tau <| Tau <| ElimRel.cRet (some Fsp.Postcond, none, arg))
            fun x : elimPrecondResult.{g} «Σ» =>
              ITree.bind (ktrT x) fun vret : Any.t.{g} =>
                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                  Qo'' vret
        let contAfterGuarantee : Unit → crisAnyThread.{g} «Σ» :=
          fun _ => Tau (Tau restAfterMid)
        let Pcur : iProp «Σ» := Fsp.Precond varg arg
        let contArgBody : crisAnyThread.{g} «Σ» :=
          crisGuarantee Pcur contAfterGuarantee
        refine gsim_tau_tgt (k := contArgBody) (Hi := ?_) ?_
        · simpa [contArg, contArgBody, Pcur, contAfterGuarantee, restAfterMid,
            crisGuarantee] using
            list_lookup_set_self
              (l := (((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                (⇓cris (contFspBody Fsp)))))
              (i := cid) (by simp [List.length_set]; omega) (⇓cris (contArg arg))
        · have Hguar :
              ((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                    (⇓cris (contFspBody Fsp))).set cid
                  (⇓cris (contArg arg))).set cid (⇓cris contArgBody))[cid]? =
                some (⇓cris (crisGuarantee Pcur contAfterGuarantee)) := by
            simpa [contArgBody] using
              list_lookup_set_self
                (l := (((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                  (⇓cris (contFspBody Fsp))).set cid (⇓cris (contArg arg))))
                (i := cid) (by simp [List.length_set]; omega) (⇓cris contArgBody)
          refine gsim_Guarantee_tgt (P := Pcur) (k := contAfterGuarantee)
            (Hi := Hguar) ?_
          intro rt2 Hrt2
          refine gsim_tau_tgt (k := Tau restAfterMid) (Hi := ?_) ?_
          · simpa [contAfterGuarantee] using
              list_lookup_set_self
                (l := ((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                  (⇓cris (contFspBody Fsp))).set cid
                  (⇓cris (contArg arg))).set cid (⇓cris contArgBody)))
                (i := cid) (by simp [List.length_set]; omega)
                (⇓cris (contAfterGuarantee ()))
          · refine gsim_tau_tgt (k := restAfterMid) (Hi := ?_) ?_
            · simpa using
                list_lookup_set_self
                  (l := (((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                    (⇓cris (contFspBody Fsp))).set cid
                    (⇓cris (contArg arg))).set cid (⇓cris contArgBody)).set cid
                    (⇓cris (contAfterGuarantee ()))))
                  (i := cid) (by simp [List.length_set]; omega)
                  (⇓cris (Tau restAfterMid))
            ·
              have HK := KTR Fsp.Precond Fsp.Postcond Fsp.related
              rcases HK with ⟨P', Q', Hflat', Hpre, HrelUp⟩
              cases fspo' with
              | none =>
                  let postK :
                      (elimPrecondResult.{g} «Σ») →
                        crisAnyThread.{g} «Σ» :=
                    fun x =>
                      ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
                        elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                          Qo'' vret)
                  let resultArg : elimPrecondResult.{g} «Σ» :=
                    (some Fsp.Postcond, none, arg)
                  refine gsim_tau_tgt (k := Tau (postK resultArg)) (Hi := ?_) ?_
                  · simpa [restAfterMid, postK, resultArg, itreeS.bind_tau,
                      itreeS.bind_ret_l] using
                      list_lookup_set_self
                        (l := ((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                  (⇓cris (contFspBody Fsp))).set cid
                                (⇓cris (contArg arg))).set cid
                              (⇓cris contArgBody)).set cid
                            (⇓cris (contAfterGuarantee ()))).set cid
                          (⇓cris (Tau restAfterMid))))
                        (i := cid) (by simp [List.length_set]; omega)
                        (⇓cris restAfterMid)
                  · refine gsim_tau_tgt (k := postK resultArg) (Hi := ?_) ?_
                    · simpa using
                        list_lookup_set_self
                          (l := (((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                    (⇓cris (contFspBody Fsp))).set cid
                                  (⇓cris (contArg arg))).set cid
                                (⇓cris contArgBody)).set cid
                              (⇓cris (contAfterGuarantee ()))).set cid
                            (⇓cris (Tau restAfterMid))).set cid
                          (⇓cris restAfterMid)))
                          (i := cid) (by simp [List.length_set]; omega)
                          (⇓cris (Tau (postK resultArg)))
                    · dsimp [fspec_flat, or_else, fspec_to_rel, fspec_trivial,
                        idx_to_rel] at Hflat'
                      rcases Hflat' with ⟨⟨⟩, rfl, rfl⟩
                      let resultVarg : elimPrecondResult.{g} «Σ» :=
                        (some Fsp.Postcond, none, varg)
                      have HrtValid : ✓ r_t := by
                        apply Own_wand_valid (a1 := r_s) (a2 := r_t) (VALID := WFR)
                        iintro S
                        imod RS $$ S with ⟨Hrs, Ht, Htid, Hyield⟩
                        iexact Ht
                      have HargEq : varg = arg := by
                        apply (Own_pure_soundness (a := r_t) HrtValid)
                        iintro H
                        imod Hrt2.2 $$ H with ⟨HPcur, Hrt2Own⟩
                        imod Hpre arg $$ HPcur with HP'
                        iexact HP'
                      have Hresult : resultArg = resultVarg := by
                        dsimp [resultArg, resultVarg]
                        rw [← HargEq]
                      rw [Hresult]
                      have RSkeyBase :
                          (Own r_s : iProp «Σ») ⊢ iprop(|==>
                            ((ownsList («Σ» := «Σ») rs_diff) ∗ Own rt2 ∗
                              (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length))) := by
                        iintro S
                        imod RS $$ S with ⟨Hrs, Ht, Htid, Hyield⟩
                        imod Hrt2.2 $$ Ht with ⟨HPcur, Hrt2Own⟩
                        imodintro
                        isplitl [Hrs]
                        · iexact Hrs
                        · isplitl [Hrt2Own]
                          · iexact Hrt2Own
                          · isplitl [Htid]
                            · iexact Htid
                            · iexact Hyield
                      have RSkey :
                          (Own r_s : iProp «Σ») ⊢ iprop(|==>
                            ((ownsList («Σ» := «Σ»)
                                (rs_diff.set cid (cUnit «Σ»))) ∗ Own rt2 ∗
                              (TIDAUTH cid) ∗
                              (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length))) := by
                        simpa [ownsList_set_same rs_diff cid x2, List.length_set] using RSkeyBase
                      have Hrel :
                          elim_rel (Γ := Γ) (α := α) (β := β) sp
                            (Any.t.{g}) (cUnit «Σ») itrS
                            (ktrT resultVarg) := by
                        dsimp [elim_rel, resultVarg] at HrelUp ⊢
                        rcases HrelUp with Hrel | Hbot
                        · exact Hrel
                        · cases Hbot
                      have Trel :
                          thread_rel (Γ := Γ) (α := α) (β := β) sp cid cid
                            (cUnit «Σ») (⇓cris itrS) (⇓cris (postK resultVarg)) := by
                        refine thread_rel.thread_rel_body (sp := sp) (cid := cid)
                          (itrS := itrS) (itrT := ktrT resultVarg)
                          (src := ⇓cris itrS) (tgt := ⇓cris (postK resultVarg))
                          (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo'')
                          «RET» rfl Hrel rfl ?_
                        dsimp [postK]
                      have HsrcSet :
                          (((srcs.set cid (⇓cris (Tau (Tau itrS)))).set cid
                                (⇓cris (Tau itrS))).set cid (⇓cris itrS)) =
                            srcs.set cid (⇓cris itrS) := by
                        rw [list_set_set_same
                          (l := srcs) (i := cid)
                          (a := ⇓cris (Tau (Tau itrS)))
                          (b := ⇓cris (Tau itrS))]
                        rw [list_set_set_same
                          (l := srcs) (i := cid)
                          (a := ⇓cris (Tau itrS)) (b := ⇓cris itrS)]
                      rw [HsrcSet]
                      simpa [list_set_set_same] using
                        KEY (⇓cris itrS) (⇓cris (postK resultVarg)) st
                          r_s rt2 (cUnit «Σ») WFR WFST RSkey LEN Trel
              | some fsp' =>
                  let postK :
                      (elimPrecondResult.{g} «Σ») →
                        crisAnyThread.{g} «Σ» :=
                    fun x =>
                      ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
                        elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                          Qo'' vret)
                  let resultFor
                      (PQ' : FSpec.{g} «Σ» fsp')
                      (varg' : Any.t.{g}) :
                      elimPrecondResult.{g} «Σ» :=
                    (some Fsp.Postcond, some PQ'.Postcond, varg')
                  let afterAssume
                      (PQ' : FSpec.{g} «Σ» fsp')
                      (varg' : Any.t.{g}) :
                      crisAnyThread.{g} «Σ» :=
                    ITree.bind
                      (ITree.bind
                        (ElimRel.triggerAssume (PQ'.Precond varg' arg))
                        (fun _ => Tau (ElimRel.cRet (resultFor PQ' varg'))))
                      postK
                  let afterAny
                      (PQ' : FSpec.{g} «Σ» fsp')
                      (varg' : Any.t.{g}) :
                      crisAnyThread.{g} «Σ» :=
                    Tau (afterAssume PQ' varg')
                  let afterTakeAny
                      (PQ' : FSpec.{g} «Σ» fsp') :
                      crisAnyThread.{g} «Σ» :=
                    crisTake (Any.t.{g}) (afterAny PQ')
                  let afterFsp' :
                      FSpec.{g} «Σ» fsp' →
                        crisAnyThread.{g} «Σ» :=
                    fun PQ' => Tau (afterTakeAny PQ')
                  let FspW : FSpec.{g} «Σ» fsp' :=
                    FSpec_mk P' Q' Hflat'
                  have HtakeFsp :
                      (((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                    (⇓cris (contFspBody Fsp))).set cid
                                  (⇓cris (contArg arg))).set cid
                                (⇓cris contArgBody)).set cid
                              (⇓cris (contAfterGuarantee ()))).set cid
                            (⇓cris (Tau restAfterMid))).set cid
                          (⇓cris restAfterMid))[cid]? =
                        some (⇓cris
                          (crisTake (FSpec.{g} «Σ» fsp') afterFsp')) := by
                    simpa [restAfterMid, afterFsp', afterTakeAny, afterAny,
                      afterAssume, postK, resultFor, ElimRel.takeFSpec,
                      ElimRel.takeAny, crisTake, crisCore, itreeS.bind_bind,
                      itreeS.bind_tau, itreeS.bind_ret_l] using
                      list_lookup_set_self
                        (l := ((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                  (⇓cris (contFspBody Fsp))).set cid
                                (⇓cris (contArg arg))).set cid
                              (⇓cris contArgBody)).set cid
                            (⇓cris (contAfterGuarantee ()))).set cid
                          (⇓cris (Tau restAfterMid))))
                        (i := cid) (by simp [List.length_set]; omega)
                        (⇓cris restAfterMid)
                  refine gsim_Take_tgt (X := FSpec.{g} «Σ» fsp')
                    (k := afterFsp') (Hi := HtakeFsp) ?_
                  refine ⟨FspW, ?_⟩
                  refine gsim_tau_tgt (k := afterTakeAny FspW) (Hi := ?_) ?_
                  · simpa [afterFsp'] using
                      list_lookup_set_self
                        (l := (((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                      (⇓cris (contFspBody Fsp))).set cid
                                    (⇓cris (contArg arg))).set cid
                                  (⇓cris contArgBody)).set cid
                                (⇓cris (contAfterGuarantee ()))).set cid
                              (⇓cris (Tau restAfterMid))).set cid
                            (⇓cris restAfterMid)))
                        (i := cid) (by simp [List.length_set]; omega)
                        (⇓cris (afterFsp' FspW))
                  · have HtakeAny :
                        (((((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                          (⇓cris (contFspBody Fsp))).set cid
                                        (⇓cris (contArg arg))).set cid
                                      (⇓cris contArgBody)).set cid
                                    (⇓cris (contAfterGuarantee ()))).set cid
                                  (⇓cris (Tau restAfterMid))).set cid
                                (⇓cris restAfterMid)).set cid
                              (⇓cris (afterFsp' FspW))).set cid
                            (⇓cris (afterTakeAny FspW)))[cid]? =
                          some (⇓cris
                            (crisTake (Any.t.{g}) (afterAny FspW))) := by
                      simpa [afterTakeAny] using
                        list_lookup_set_self
                          (l := ((((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                      (⇓cris (contFspBody Fsp))).set cid
                                    (⇓cris (contArg arg))).set cid
                                  (⇓cris contArgBody)).set cid
                                (⇓cris (contAfterGuarantee ()))).set cid
                              (⇓cris (Tau restAfterMid))).set cid
                            (⇓cris restAfterMid)).set cid (⇓cris (afterFsp' FspW))))
                          (i := cid) (by simp [List.length_set]; omega)
                          (⇓cris (afterTakeAny FspW))
                    refine gsim_Take_tgt (X := Any.t.{g})
                      (k := afterAny FspW) (Hi := HtakeAny) ?_
                    let ArgW : Any.t.{g} := varg
                    refine ⟨ArgW, ?_⟩
                    let Passume : iProp «Σ» := FspW.Precond ArgW arg
                    let afterAssumeCont : Unit → crisAnyThread.{g} «Σ» :=
                      fun _ => Tau (postK (resultFor FspW ArgW))
                    refine gsim_tau_tgt (k := afterAssume FspW ArgW) (Hi := ?_) ?_
                    · simpa [afterAny] using
                        list_lookup_set_self
                          (l := (((((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                          (⇓cris (contFspBody Fsp))).set cid
                                        (⇓cris (contArg arg))).set cid
                                      (⇓cris contArgBody)).set cid
                                    (⇓cris (contAfterGuarantee ()))).set cid
                                  (⇓cris (Tau restAfterMid))).set cid
                                (⇓cris restAfterMid)).set cid
                              (⇓cris (afterFsp' FspW))).set cid
                            (⇓cris (afterTakeAny FspW))))
                          (i := cid) (by simp [List.length_set]; omega)
                          (⇓cris (afterAny FspW ArgW))
                    · have HassumeLookup :
                          (((((((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                              (⇓cris (contFspBody Fsp))).set cid
                                            (⇓cris (contArg arg))).set cid
                                          (⇓cris contArgBody)).set cid
                                        (⇓cris (contAfterGuarantee ()))).set cid
                                      (⇓cris (Tau restAfterMid))).set cid
                                    (⇓cris restAfterMid)).set cid
                                  (⇓cris (afterFsp' FspW))).set cid
                                (⇓cris (afterTakeAny FspW))).set cid
                              (⇓cris (afterAny FspW ArgW))).set cid
                            (⇓cris (afterAssume FspW ArgW)))[cid]? =
                            some (⇓cris (crisAssume Passume afterAssumeCont)) := by
                        simpa [afterAssume, afterAssumeCont, Passume, postK,
                          resultFor, crisAssume, ElimRel.triggerAssume,
                          itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l] using
                          list_lookup_set_self
                            (l := ((((((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                            (⇓cris (contFspBody Fsp))).set cid
                                          (⇓cris (contArg arg))).set cid
                                        (⇓cris contArgBody)).set cid
                                      (⇓cris (contAfterGuarantee ()))).set cid
                                    (⇓cris (Tau restAfterMid))).set cid
                                  (⇓cris restAfterMid)).set cid
                                (⇓cris (afterFsp' FspW))).set cid
                              (⇓cris (afterTakeAny FspW))).set cid
                            (⇓cris (afterAny FspW ArgW))))
                            (i := cid) (by simp [List.length_set]; omega)
                            (⇓cris (afterAssume FspW ArgW))
                      refine gsim_Assume_tgt (P := Passume) (k := afterAssumeCont)
                        (Hi := HassumeLookup) ?_
                      refine ⟨r_t, ?_, ?_, ?_⟩
                      · apply Own_wand_valid (a1 := r_s) (a2 := r_t) (VALID := WFR)
                        iintro S
                        imod RS $$ S with ⟨Hrs, Ht, Htid, Hyield⟩
                        iexact Ht
                      · dsimp [Passume, FspW]
                        iintro H
                        imod Hrt2.2 $$ H with ⟨HPcur, Hrt2Own⟩
                        imod Hpre arg $$ HPcur with HP'
                        imodintro
                        isplitl [HP']
                        · iexact HP'
                        · iexact Hrt2Own
                      · refine gsim_tau_tgt (k := postK (resultFor FspW ArgW))
                          (Hi := ?_) ?_
                        · simpa [afterAssumeCont] using
                            list_lookup_set_self
                              (l := (((((((((((tgts.set cid (⇓cris (contFsp Fsp))).set cid
                                                  (⇓cris (contFspBody Fsp))).set cid
                                                (⇓cris (contArg arg))).set cid
                                              (⇓cris contArgBody)).set cid
                                            (⇓cris (contAfterGuarantee ()))).set cid
                                          (⇓cris (Tau restAfterMid))).set cid
                                        (⇓cris restAfterMid)).set cid
                                      (⇓cris (afterFsp' FspW))).set cid
                                    (⇓cris (afterTakeAny FspW))).set cid
                                  (⇓cris (afterAny FspW ArgW))).set cid
                                (⇓cris (afterAssume FspW ArgW))))
                              (i := cid) (by simp [List.length_set]; omega)
                              (⇓cris (afterAssumeCont ()))
                        · have RSkey :
                              (Own r_s : iProp «Σ») ⊢ iprop(|==>
                                ((ownsList («Σ» := «Σ»)
                                    (rs_diff.set cid (cUnit «Σ»))) ∗ Own r_t ∗
                                  (TIDAUTH cid) ∗
                                  (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length))) := by
                            simpa [ownsList_set_same rs_diff cid x2, List.length_set] using RS
                          have Hrel :
                              elim_rel (Γ := Γ) (α := α) (β := β) sp
                                (Any.t.{g}) (cUnit «Σ») itrS
                                (ktrT (resultFor FspW ArgW)) := by
                            dsimp [elim_rel, resultFor, FspW, ArgW] at HrelUp ⊢
                            rcases HrelUp with Hrel | Hbot
                            · exact Hrel
                            · cases Hbot
                          have Trel :
                              thread_rel (Γ := Γ) (α := α) (β := β) sp cid cid
                                (cUnit «Σ») (⇓cris itrS)
                                (⇓cris (postK (resultFor FspW ArgW))) := by
                            refine thread_rel.thread_rel_body (sp := sp) (cid := cid)
                              (itrS := itrS) (itrT := ktrT (resultFor FspW ArgW))
                              (src := ⇓cris itrS)
                              (tgt := ⇓cris (postK (resultFor FspW ArgW)))
                              (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo'')
                              «RET» rfl Hrel rfl ?_
                            dsimp [postK]
                          have HsrcSet :
                              (((srcs.set cid (⇓cris (Tau (Tau itrS)))).set cid
                                    (⇓cris (Tau itrS))).set cid (⇓cris itrS)) =
                                srcs.set cid (⇓cris itrS) := by
                            rw [list_set_set_same
                              (l := srcs) (i := cid)
                              (a := ⇓cris (Tau (Tau itrS)))
                              (b := ⇓cris (Tau itrS))]
                            rw [list_set_set_same
                              (l := srcs) (i := cid)
                              (a := ⇓cris (Tau itrS)) (b := ⇓cris itrS)]
                          rw [HsrcSet]
                          simpa [list_set_set_same, afterAssumeCont] using
                            KEY (⇓cris itrS) (⇓cris (postK (resultFor FspW ArgW))) st
                              r_s r_t (cUnit «Σ») WFR WFST RSkey LEN Trel

end

end CRIS
