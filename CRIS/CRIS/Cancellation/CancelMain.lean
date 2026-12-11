/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.CancelAG
public import CRIS.Cancellation.CancelCore
public import CRIS.Cancellation.CancelGetTid
public import CRIS.Cancellation.CancelPG
public import CRIS.Cancellation.CancelPost
public import CRIS.Cancellation.CancelPre
public import CRIS.Cancellation.CancelSpawn
public import CRIS.Cancellation.CancelYield
public import CRIS.Cancellation.MInline
public import CRIS.Simulations.GSim.GSimAux
public import CRIS.Simulations.GSim.GSimMod
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Top-level cancellation simulation

Lean port of `theories/cancellation/CancelMain.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedTactic false

noncomputable section

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

private theorem cancel_list_set_id_of_getElem? {A : Type u} {l : List A} {i : Nat} {x : A}
    (h : l[i]? = some x) : l.set i x = l := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp h).1
  have hget : l[i]'hi = x := by
    exact (List.getElem?_eq_some_iff.mp h).2
  simpa [hget] using (List.set_getElem_self (α := A) (i := i) hi)

private theorem cancel_forall3i_set_current
    (sp : specmap.{g} «Σ») (cid : Nat)
    (rs_diff : List (GRAUR «Σ»))
    (srcs tgts : List (lmodThread.{g} «Σ»))
    (r_diff : GRAUR «Σ»)
    (itr_s itr_t : lmodThread.{g} «Σ»)
    (REL : Forall3i (thread_rel (Γ := Γ) (α := α) (β := β) sp cid)
      rs_diff srcs tgts)
    (LEN : cid < srcs.length)
    (HREL : thread_rel (Γ := Γ) (α := α) (β := β) sp cid cid r_diff itr_s itr_t) :
    Forall3i (thread_rel (Γ := Γ) (α := α) (β := β) sp cid)
      (rs_diff.set cid r_diff) (srcs.set cid itr_s) (tgts.set cid itr_t) := by
  rcases REL with ⟨HLrs, HLtgts, REL⟩
  constructor
  · simp [List.length_set, HLrs]
  constructor
  · simp [List.length_set, HLtgts]
  intro i x y z Hz Hx Hy
  by_cases Hi : i = cid
  · subst i
    have HrsLen : cid < rs_diff.length := by omega
    have HtLen : cid < tgts.length := by omega
    have Hx' : x = r_diff := by
      have Hset := List.getElem?_set_self (l := rs_diff) (i := cid) (a := r_diff) HrsLen
      rw [Hset] at Hz
      exact (Option.some.inj Hz).symm
    have Hy' : y = itr_s := by
      have Hset := List.getElem?_set_self (l := srcs) (i := cid) (a := itr_s) LEN
      rw [Hset] at Hx
      exact (Option.some.inj Hx).symm
    have Hz' : z = itr_t := by
      have Hset := List.getElem?_set_self (l := tgts) (i := cid) (a := itr_t) HtLen
      rw [Hset] at Hy
      exact (Option.some.inj Hy).symm
    subst x
    subst y
    subst z
    exact HREL
  · have Hne : cid ≠ i := by
      intro H
      exact Hi H.symm
    have Hz0 : rs_diff[i]? = some x := by
      simpa [List.getElem?_set, Hne] using Hz
    have Hx0 : srcs[i]? = some y := by
      simpa [List.getElem?_set, Hne] using Hx
    have Hy0 : tgts[i]? = some z := by
      simpa [List.getElem?_set, Hne] using Hy
    exact REL i x y z Hz0 Hx0 Hy0

private theorem cancel_interpThread_state_triggerUB_tail {«Σ» : GRA.{g+1}}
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
          (trigger (E := coreE.{g})
            (F := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
            (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
          (fun h => False.elim h.down.down))
        k =
      ITree.bind
        (trigger (E := coreE.{g})
          (F := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
          (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
        (fun h => False.elim h.down.down) := by
    rw [itreeS.bind_bind]
    apply congrArg (fun f =>
      ITree.bind
        (trigger (E := coreE.{g})
          (F := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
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

private theorem cancel_interpThread_state_tau_triggerUB_tail {«Σ» : GRA.{g+1}}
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
  rw [cancel_interpThread_state_triggerUB_tail]

private theorem cancel_interpThread_none {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»))
    (Hi : tp[tid]? = none) :
    interpThread prog tid tp st =
      Tau (triggerUB (E := coreE.{g}) (A := threadRet.{g} «Σ»)) := by
  unfold interpThread
  rw [unfold_iterV]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi, itreeV_itree]
  rw [itreeS.bind_tau]
  rw [cancel_interpThread_state_tau_triggerUB_tail]

private theorem cancel_interpThread_ret_zero {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ»)
    (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»))
    (rv : Any.t.{g})
    (Hi : tp[0]? = some (⇓cris (Ret (E := crisE.{g} «Σ») rv))) :
    interpThread prog 0 tp st =
      Tau (Ret (E := coreE.{g}) (R := threadRet.{g} «Σ»)
        (st, rv)) := by
  unfold crisTrans at Hi
  rw [Red.ret] at Hi
  unfold interpThread
  rw [unfold_iterV]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi]
  rw [show observe (Ret (E := lmodE.{g} (GRAUR «Σ»))
        (R := lmodThreadRet.{g}) rv) =
        itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp only [ite_true, itreeV_itree]
  simp [LModTr.interp_stateE, itreeS.bind_tau, itreeS.bind_ret_l,
    itreeS.interp_state_tau, itreeS.interp_state_ret]

private theorem cancel_interpThread_ret_succ {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ») (tid : Nat)
    (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»))
    (rv : Any.t.{g})
    (Hi : tp[tid.succ]? = some (⇓cris (Ret (E := crisE.{g} «Σ») rv))) :
    interpThread prog tid.succ tp st =
      Tau (triggerUB (E := coreE.{g}) (A := threadRet.{g} «Σ»)) := by
  unfold crisTrans at Hi
  rw [Red.ret] at Hi
  unfold interpThread
  rw [unfold_iterV]
  unfold handleCallE LModTr.handle_callE
  simp only [Hi]
  rw [show observe (Ret (E := lmodE.{g} (GRAUR «Σ»))
        (R := lmodThreadRet.{g}) rv) =
        itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp only [Nat.succ_ne_zero, reduceIte, itreeV_itree]
  rw [itreeS.bind_tau]
  rw [cancel_interpThread_state_tau_triggerUB_tail]

private def cancel_unit_arg : Any.t.{g} :=
  Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())

private theorem cancel_compile_none_eq_triggerUB
    (ms : LMod.t.{g} (GRAUR «Σ»)) (arg : Any.t.{g})
    (ENTRY : PartialMap.get? (LMod.fnsems ms) fname.entry = none) :
    LMod.compile.{g} ms arg =
      triggerUB (E := coreE.{g}) (A := Any.t.{g}) := by
  unfold LMod.compile
  rw [ENTRY]
  simp [unwrapU, impossibleU_bind]
  rfl

omit [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»] in
private theorem cancel_compile_some_eq_thread
    (ms : LMod.t.{g} (GRAUR «Σ»))
    (it : Any.t.{g} → lmodThread.{g} «Σ»)
    (arg : Any.t.{g})
    (ENTRY : PartialMap.get? (LMod.fnsems ms) fname.entry = some it) :
    LMod.compile.{g} ms arg =
      ITree.bind
        (interpThread (LMod.prog ms) 0 [it arg] (LMod.initial_st ms))
        (fun ret : threadRet.{g} «Σ» =>
          Ret (E := coreE.{g}) (R := Any.t.{g}) ret.2) := by
  unfold LMod.compile LModTr.trans LModTr.interp_callE interpThread
  rw [ENTRY]
  simp [unwrapU, itreeS.bind_ret_l]
  rfl

omit [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»] in
private theorem cancel_gsim_triggerUB_src
    (ps pt : smj) (itr_tgt : Beh.L.{g}) :
    @gsim (Any.t.{g}) (Any.t.{g})
      (@retEq) ps pt
      (triggerUB (E := coreE.{g}) (A := Any.t.{g})) itr_tgt := by
  unfold triggerUB unwrapU impossibleU
  pstep
  apply _gsim.gsim_takeL (ps0 := ps)
  intro x
  cases x.down.down

private def cancelElimSchedRel (md : SMod.t.{g} «Σ») : GSimRel.{g,g+1,g+1} :=
  fun R_src R_tgt RR psG ptG itr_src itr_tgt =>
    ∃ hRsrc : R_src = threadRet.{g} «Σ»,
    ∃ hRtgt : R_tgt = threadRet.{g} «Σ»,
    HEq RR (@cancel_eq.{g} «Σ») ∧
    ∃ (r_i r_s r_t : GRAUR «Σ»)
      (rs_diff : List (GRAUR «Σ»))
      (srcs tgts : List (lmodThread.{g} «Σ»))
      (cid : Nat)
      (st : GMap key (Option (Any.t.{g})))
      (ps pt : smj),
      psG = ps ∧ ptG = pt ∧
      HEq itr_src
        (interpThread
          (LMod.prog (Mod.to_lmod
            (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
          cid srcs (st, r_s)) ∧
      HEq itr_tgt
        (interpThread
          (LMod.prog (Mod.to_lmod
            (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
              (SMod.sp_from md) md)) r_i))
          cid tgts (st, r_t)) ∧
      SMod.cancellable md ∧
      Forall3i (thread_rel (Γ := Γ) (α := α) (β := β)
        (SMod.sp_from md) cid) rs_diff srcs tgts ∧
      ✓ r_s ∧
      FinMap.map_Forall (fun _ x => x.isSome) st ∧
      ((Own r_s : iProp «Σ») ⊢ iprop(|==>
        ((ownsList («Σ» := «Σ») rs_diff) ∗ Own r_t ∗
          (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length))))

@[rocq_alias cancel_elim]
theorem cancel_elim (md : SMod.t.{g} «Σ»)
    (r_i r_s r_t : GRAUR «Σ»)
    (rs_diff : List (GRAUR «Σ»))
    (srcs tgts : List (lmodThread.{g} «Σ»))
    (cid : Nat)
    (st : GMap key (Option (Any.t.{g})))
    (ps pt : smj)
    (WFS : SMod.cancellable md)
    (REL : Forall3i (thread_rel (Γ := Γ) (α := α) (β := β)
      (SMod.sp_from md) cid) rs_diff srcs tgts)
    (WFR : ✓ r_s)
    (WFST : FinMap.map_Forall (fun _ x => x.isSome) st)
    (RS : (Own r_s : iProp «Σ») ⊢ iprop(|==>
      ((ownsList («Σ» := «Σ») rs_diff) ∗ Own r_t ∗
        (TIDAUTH cid) ∗ (YIELDAUTH rs_diff.length)))) :
    gsim (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq ps pt
      (interpThread
        (LMod.prog (Mod.to_lmod
          (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
        cid srcs (st, r_s))
      (interpThread
        (LMod.prog (Mod.to_lmod
          (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
            (SMod.sp_from md) md)) r_i))
        cid tgts (st, r_t)) := by
  apply Paco.gpaco7_init
    (gf := @_gsim.{g,g+1,g+1})
    (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
    (gf_mon := gsim_mon)
    (wcom := Paco.cpn7_wcompat (@_gsim.{g,g+1,g+1}) gsim_mon)
  apply Paco.gpaco7_cofix
    (gf := @_gsim.{g,g+1,g+1})
    (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
    (gf_mon := gsim_mon)
    (l := cancelElimSchedRel (Γ := Γ) (α := α) (β := β) md)
  · intro rr _ CIH
    intro R_src R_tgt RR psG ptG itr_src itr_tgt Hrel
    rcases Hrel with ⟨hRsrc, hRtgt, hRR, r_i, r_s, r_t, rs_diff, srcs, tgts,
      cid, st, ps, pt, hps, hpt, hsrc, htgt, WFS, REL, WFR, WFST, RS⟩
    cases hRsrc
    cases hRtgt
    cases hRR
    cases hps
    cases hpt
    cases hsrc
    cases htgt
    by_cases LEN : cid < srcs.length
    · have LENrs : cid < rs_diff.length := by
        rcases REL with ⟨HLrs, _HLtgt, _REL⟩
        omega
      rcases Forall3i_nth cid rs_diff srcs tgts
          (thread_rel (Γ := Γ) (α := α) (β := β) (SMod.sp_from md) cid)
          REL LENrs with
        ⟨r_diff, itr_s, itr_t, Hdiff, Hsrc, Htgt, Hcidrel⟩
      have EQLEN2 : rs_diff.length = srcs.length := REL.1
      have EQLEN : srcs.length = tgts.length := REL.2.1
      have RELfun :
          ∀ i x y z, srcs[i]? = some x → tgts[i]? = some y →
            rs_diff[i]? = some z →
            thread_rel (Γ := Γ) (α := α) (β := β) (SMod.sp_from md) cid i z x y := by
        intro i x y z Hs Ht Hr
        exact REL.2.2 i z x y Hr Hs Ht
      have KEY :
          ∀ (itr_s itr_t : lmodThread.{g} «Σ») st0
            (r_s0 r_t0 r_diff0 : GRAUR «Σ»),
            ✓ r_s0 →
            FinMap.map_Forall (fun _ x => x.isSome) st0 →
            (Own r_s0 ⊢ |==>
              ((ownsList («Σ» := «Σ») (rs_diff.set cid r_diff0)) ∗ Own r_t0 ∗
                (TIDAUTH cid) ∗ (YIELDAUTH (rs_diff.set cid r_diff0).length))) →
            cid < srcs.length →
            thread_rel (Γ := Γ) (α := α) (β := β) (SMod.sp_from md) cid cid
              r_diff0 itr_s itr_t →
            gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) Bot7 rr
              (threadRet.{g} «Σ») (threadRet.{g} «Σ») cancel_eq
              smj_top smj_top
              (interpThread
                (LMod.prog (Mod.to_lmod
                  (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
                cid (srcs.set cid itr_s) (st0, r_s0))
              (interpThread
                (LMod.prog (Mod.to_lmod
                  (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                    (SMod.sp_from md) md)) r_i))
                cid (tgts.set cid itr_t) (st0, r_t0)) := by
        intro itr_s0 itr_t0 st0 r_s0 r_t0 r_diff0 WFR0 WFST0 RS0 LEN0 Hthread
        apply Paco.gpaco7_step (gf_mon := gsim_mon)
        apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
        · gbase
          apply CIH
          refine ⟨rfl, rfl, HEq.rfl, r_i, r_s0, r_t0,
            rs_diff.set cid r_diff0, srcs.set cid itr_s0, tgts.set cid itr_t0,
            cid, st0, smj_mid, smj_mid, rfl, rfl, HEq.rfl, HEq.rfl,
            WFS, ?_, WFR0, WFST0, RS0⟩
          exact cancel_forall3i_set_current (Γ := Γ) (α := α) (β := β)
            (sp := SMod.sp_from md) cid rs_diff srcs tgts r_diff0 itr_s0 itr_t0
            REL LEN0 Hthread
        · exact smj_lt_mid_top
        · exact smj_lt_mid_top
      cases Hcidrel with
      | thread_rel_body itrS itrT src tgt rdiff tid Qo «RET» TEQ RELbody SRC TGT =>
          cases TEQ
          unfold elim_rel at RELbody
          replace RELbody := Paco.paco4_unfold
            (@elim_rel_def.{g} Γ «Σ» α β _ _ _ (SMod.sp_from md))
            (elim_rel_def_mon (Γ := Γ) (α := α) (β := β)
              (SMod.sp_from md)) Bot4
            (Any.t.{g}) r_diff itrS itrT RELbody
          cases RELbody with
          | elim_take_false ktrS0 itrT0 =>
              refine gsim_Take_src (X := EventProp.{g} False) (k := ktrS0)
                (Hi := by
                  simpa [SRC, ElimRel.takeFalse, trigger, crisTake, crisCore] using Hsrc) ?_
              intro x
              cases x.down.down
          | elim_tau_take_false ktrS0 itrT0 =>
              refine gsim_tau_src
                (k := ITree.bind ElimRel.takeFalse
                  (fun x : EventProp.{g} False => ktrS0 x))
                (Hi := by
                  simpa [SRC, ElimRel.takeFalse, trigger, crisTake, crisCore] using Hsrc) ?_
              refine gsim_Take_src (X := EventProp.{g} False) (k := ktrS0)
                (Hi := ?_) ?_
              · have Hset := List.getElem?_set_self (l := srcs) (i := cid)
                  (a := ModTr.trans (Any.t.{g})
                    (ITree.bind ElimRel.takeFalse
                      (fun x : EventProp.{g} False =>
                        ktrS0 x))) LEN
                simpa [ElimRel.takeFalse, trigger, crisTake, crisCore] using Hset
              · intro x
                cases x.down.down
          | elim_choose_false itrS0 ktrT0 =>
              refine gsim_Choose_tgt (X := EventProp.{g} False)
                (k := fun x : EventProp.{g} False =>
                  ITree.bind (ktrT0 x)
                    (fun vret : Any.t.{g} =>
                      elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                        Qo vret))
                (Hi := by
                  simpa [TGT, ElimRel.chooseFalse, trigger, crisChoose, crisCore,
                    itreeS.bind_bind] using Htgt) ?_
              intro x
              cases x.down.down
            | elim_rel_ret v =>
                cases cid with
                | zero =>
                    have Hsrc_ret :
                        srcs[0]? = some (⇓cris (Ret (E := crisE.{g} «Σ») v)) := by
                      simpa [SRC] using Hsrc
                    rw [cancel_interpThread_ret_zero
                      (prog := LMod.prog (Mod.to_lmod
                        (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                          (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
                      (tp := srcs) (st := (st, r_s)) (rv := v) (Hi := Hsrc_ret)]
                    cases Qo with
                    | none =>
                        have Htgt_ret :
                            tgts[0]? =
                              some (⇓cris (Ret (E := crisE.{g} «Σ») v)) := by
                          simpa [TGT, elim_spawnee_postcond, ElimRel.cRet,
                            itreeS.bind_ret_l, ULift.up_down] using Htgt
                        rw [cancel_interpThread_ret_zero
                          (prog := LMod.prog (Mod.to_lmod
                            (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α)
                              (β := β) (SMod.sp_from md) md)) r_i))
                          (tp := tgts) (st := (st, r_t)) (rv := v) (Hi := Htgt_ret)]
                        apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                        apply _gsim.gsim_tauL (ps0 := psG)
                        apply _gsim.gsim_tauR (pt0 := ptG)
                        apply _gsim.gsim_ret
                        exact ⟨st, r_s, r_t, rfl, rfl, rfl⟩
                    | some Q =>
                        let tgtGuaranteeK
                            (ret : Any.t.{g}) :
                            Unit → crisAnyThread.{g} «Σ» :=
                          fun _ =>
                            Tau (ElimRel.cRet («Σ» := «Σ») ret)
                        let tgtChooseK :
                            Any.t.{g} →
                              crisAnyThread.{g} «Σ» :=
                          fun ret =>
                            Tau (crisGuarantee
                              (Q v ret) (tgtGuaranteeK ret))
                        have Htgt_choose :
                            tgts[0]? = some (⇓cris
                              (crisChoose (Any.t.{g}) tgtChooseK)) := by
                          dsimp only [tgtChooseK, tgtGuaranteeK]
                          simpa [TGT, elim_spawnee_postcond, ElimRel.chooseAny,
                            ElimRel.triggerGuarantee, ElimRel.cRet, crisChoose,
                            crisCore, crisGuarantee, itreeS.bind_ret_l,
                            itreeS.bind_bind, itreeS.bind_tau] using Htgt
                        apply Paco.gpaco7_uclo
                          (gf := @_gsim.{g,g+1,g+1})
                          (uclo := @gsim_indC.{g,g+1,g+1})
                          (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
                          (gf_mon := gsim_mon) (r := Bot7) (rg := rr)
                          (leclo := gsim_indC_spec)
                        apply gsim_def.gsim_tauL (ps0 := smj_top)
                        refine gsim_Choose_tgt
                          (X := Any.t.{g})
                          (k := tgtChooseK) (Hi := Htgt_choose) ?_
                        intro ret
                        refine gsim_tau_tgt
                          (k := crisGuarantee
                            (Q v ret) (tgtGuaranteeK ret))
                          (Hi := ?_) ?_
                        · have Hlen :
                              0 < tgts.length := by
                            omega
                          simpa [tgtChooseK] using
                            (List.getElem?_set_self
                              (l := tgts) (i := 0) (a := ⇓cris (tgtChooseK ret)) Hlen)
                        · refine gsim_Guarantee_tgt
                            (P := Q v ret) (k := tgtGuaranteeK ret)
                            (Hi := ?_) ?_
                          · have Hlen :
                                0 <
                                  (tgts.set 0 (⇓cris (tgtChooseK ret))).length := by
                              simp [List.length_set]
                              omega
                            simpa [crisGuarantee] using
                              (List.getElem?_set_self
                                (l := tgts.set 0 (⇓cris (tgtChooseK ret)))
                                (i := 0)
                                (a := ⇓cris (crisGuarantee
                                  (Q v ret) (tgtGuaranteeK ret))) Hlen)
                          · intro rt2 Hrt2
                            refine gsim_tau_tgt
                              (k := ElimRel.cRet («Σ» := «Σ») ret)
                              (Hi := ?_) ?_
                            · have Hlen :
                                  0 <
                                    ((tgts.set 0 (⇓cris (tgtChooseK ret))).set 0
                                      (⇓cris (crisGuarantee
                                        (Q v ret) (tgtGuaranteeK ret)))).length := by
                                simp [List.length_set]
                                omega
                              simpa [tgtGuaranteeK] using
                                (List.getElem?_set_self
                                  (l := ((tgts.set 0 (⇓cris (tgtChooseK ret))).set 0
                                    (⇓cris (crisGuarantee
                                      (Q v ret) (tgtGuaranteeK ret)))))
                                  (i := 0) (a := ⇓cris (tgtGuaranteeK ret ())) Hlen)
                            · let finalRet : Any.t.{g} :=
                                ret
                              have Hret_eq : v = ret := by
                                apply (Own_pure_soundness (a := r_s) WFR)
                                iintro S
                                ihave HRS := RS $$ S
                                imod HRS with ⟨_Rdiff, Rt, _TA, _YA⟩
                                ihave Hrt := Hrt2.2 $$ Rt
                                imod Hrt with ⟨HQ, _Rt2⟩
                                iapply («RET» rfl v ret)
                                iexact HQ
                              have Htgt_ret :
                                  ((((tgts.set 0 (⇓cris (tgtChooseK ret))).set 0
                                        (⇓cris (crisGuarantee
                                          (Q v ret) (tgtGuaranteeK ret)))).set 0
                                      (⇓cris (tgtGuaranteeK ret ()))).set 0
                                      (⇓cris (ElimRel.cRet («Σ» := «Σ») finalRet)))[0]? =
                                    some (⇓cris
                                      (Ret (E := crisE.{g} «Σ») finalRet)) := by
                                have Hlen :
                                    0 <
                                      (((tgts.set 0 (⇓cris (tgtChooseK ret))).set 0
                                          (⇓cris (crisGuarantee
                                            (Q v ret) (tgtGuaranteeK ret)))).set 0
                                        (⇓cris (tgtGuaranteeK ret ()))).length := by
                                  simp [List.length_set]
                                  omega
                                simpa [ElimRel.cRet, finalRet] using
                                  (List.getElem?_set_self
                                    (l := (((tgts.set 0 (⇓cris (tgtChooseK ret))).set 0
                                      (⇓cris (crisGuarantee
                                        (Q v ret) (tgtGuaranteeK ret)))).set 0
                                      (⇓cris (tgtGuaranteeK ret ()))))
                                    (i := 0) (a := ⇓cris (ElimRel.cRet («Σ» := «Σ») finalRet)) Hlen)
                              rw [cancel_interpThread_ret_zero
                                (prog := LMod.prog (Mod.to_lmod
                                  (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α)
                                    (β := β) (SMod.sp_from md) md)) r_i))
                                (tp := ((((tgts.set 0 (⇓cris (tgtChooseK ret))).set 0
                                    (⇓cris (crisGuarantee
                                      (Q v ret) (tgtGuaranteeK ret)))).set 0
                                  (⇓cris (tgtGuaranteeK ret ()))).set 0
                                  (⇓cris (ElimRel.cRet («Σ» := «Σ») finalRet))))
                                (st := (st, rt2)) (rv := finalRet) (Hi := Htgt_ret)]
                              apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                              refine _gsim.gsim_tauR (ps := smj_top) (pt := smj_top)
                                (pt0 := smj_top)
                                (itr_src0 := Ret (E := coreE.{g}) (R := threadRet.{g} «Σ»)
                                  ((st, r_s), v))
                                (itr_tgt0 := Ret (E := coreE.{g}) (R := threadRet.{g} «Σ»)
                                  ((st, rt2), finalRet)) ?_
                              apply _gsim.gsim_ret
                              exact ⟨st, r_s, rt2, rfl, rfl, Hret_eq⟩
                | succ cid0 =>
                    have Hsrc_ret :
                        srcs[cid0.succ]? =
                          some (⇓cris (Ret (E := crisE.{g} «Σ») v)) := by
                      simpa [SRC] using Hsrc
                    rw [cancel_interpThread_ret_succ
                      (prog := LMod.prog (Mod.to_lmod
                        (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                          (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
                      (tid := cid0) (tp := srcs) (st := (st, r_s)) (rv := v)
                      (Hi := Hsrc_ret)]
                    apply (Paco.gpaco7_step (gf_mon := gsim_mon))
                    apply _gsim.gsim_tauL (ps0 := psG)
                    unfold triggerUB unwrapU impossibleU
                    apply _gsim.gsim_takeL (ps0 := psG)
                    intro x
                    cases x.down.down
          | elim_rel_tau itrS0 itrT0 RELnext =>
              have RELpaco : elim_rel (Γ := Γ) (α := α) (β := β)
                  (SMod.sp_from md) (Any.t.{g})
                  (cUnit «Σ») itrS0 itrT0 := by
                rcases RELnext with RELnext | RELnext
                · exact RELnext
                · cases RELnext
              have RSset :
                  (Own r_s : iProp «Σ») ⊢ iprop(|==>
                    ((ownsList («Σ» := «Σ») (rs_diff.set cid (cUnit «Σ»))) ∗
                      Own r_t ∗ (TIDAUTH cid) ∗
                      (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length))) := by
                simpa [cancel_list_set_id_of_getElem? Hdiff] using RS
              refine gsim_tau_src (Hi := by simpa [SRC] using Hsrc) ?_
              refine gsim_tau_tgt (Hi := by simpa [TGT, itreeS.bind_tau] using Htgt) ?_
              exact KEY (⇓cris itrS0)
                (⇓cris (ITree.bind itrT0
                  (fun vret : Any.t.{g} =>
                    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                      Qo vret)))
                st r_s r_t (cUnit «Σ») WFR WFST RSset LEN
                (thread_rel.thread_rel_body (Γ := Γ) (α := α) (β := β)
                  (sp := SMod.sp_from md) (cid := cid)
                  (itrS := itrS0) (itrT := itrT0)
                  (src := ⇓cris itrS0)
                  (tgt := ⇓cris (ITree.bind itrT0
                    (fun vret : Any.t.{g} =>
                      elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                        Qo vret)))
                  (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo)
                  «RET» rfl RELpaco rfl rfl)
          | elim_rel_core ev ktrS0 ktrT0 RELnext =>
              have KTRpaco :
                  ∀ x : _, paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _
                    (SMod.sp_from md)) Bot4
                    (Any.t.{g}) (cUnit «Σ»)
                    (ktrS0 x) (ktrT0 x) := by
                intro x
                rcases RELnext x with h | h
                · exact h
                · cases h
              refine cancel_core (Γ := Γ) (α := α) (β := β)
                md (SMod.sp_from md) _ ev
                r_i r_s r_t rs_diff srcs tgts cid st psG ptG
                (fun x => ktrS0 x) (fun x => ktrT0 x)
                Qo rr WFS rfl ?_ KEY EQLEN EQLEN2 RELfun
                WFR WFST RS LEN ?_ ?_ Hdiff «RET» KTRpaco
              · intro r_s1 r_t1 rs_diff1 srcs1 tgts1 cid1 st1 ps1 pt1
                  REL1 WFR1 WFST1 RS1
                exact CIH _ _ _ _ _ _ _
                  ⟨rfl, rfl, HEq.rfl, r_i, r_s1, r_t1, rs_diff1, srcs1, tgts1,
                    cid1, st1, ps1, pt1, rfl, rfl, HEq.rfl, HEq.rfl,
                    WFS, REL1, WFR1, WFST1, RS1⟩
              · simpa [SRC, ElimRel.triggerCore] using Hsrc
              · simpa [TGT, ElimRel.triggerCore, itreeS.bind_bind] using Htgt
          | elim_rel_pg ev ktrS0 ktrT0 RELnext =>
              have KTRpaco :
                  ∀ x : _, paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _
                    (SMod.sp_from md)) Bot4
                    (Any.t.{g}) (cUnit «Σ»)
                    (ktrS0 x) (ktrT0 x) := by
                intro x
                rcases RELnext x with h | h
                · exact h
                · cases h
              refine cancel_pg (Γ := Γ) (α := α) (β := β) md (SMod.sp_from md) _ ev
                r_i r_s r_t rs_diff srcs tgts cid st psG ptG
                (fun x => ktrS0 x) (fun x => ktrT0 x)
                Qo rr WFS rfl ?_ KEY EQLEN EQLEN2 RELfun
                WFR WFST RS LEN ?_ ?_ Hdiff «RET» KTRpaco
              · intro r_s1 r_t1 rs_diff1 srcs1 tgts1 cid1 st1 ps1 pt1
                  REL1 WFR1 WFST1 RS1
                exact CIH _ _ _ _ _ _ _
                  ⟨rfl, rfl, HEq.rfl, r_i, r_s1, r_t1, rs_diff1, srcs1, tgts1,
                    cid1, st1, ps1, pt1, rfl, rfl, HEq.rfl, HEq.rfl,
                    WFS, REL1, WFR1, WFST1, RS1⟩
              · simpa [SRC, ElimRel.triggerPg] using Hsrc
              · simpa [TGT, ElimRel.triggerPg, itreeS.bind_bind] using Htgt
          | elim_rel_ag ev ktrS0 ktrT0 RELnext =>
              have KTRpaco :
                  ∀ x : _, paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _
                    (SMod.sp_from md)) Bot4
                    (Any.t.{g}) (cUnit «Σ»)
                    (ktrS0 x) (ktrT0 x) := by
                intro x
                rcases RELnext x with h | h
                · exact h
                · cases h
              refine cancel_ag (Γ := Γ) (α := α) (β := β)
                md (SMod.sp_from md) ev
                r_i r_s r_t rs_diff srcs tgts cid st psG ptG
                (fun x => ktrS0 x) (fun x => ktrT0 x)
                Qo rr WFS rfl ?_ KEY EQLEN EQLEN2 RELfun
                WFR WFST RS LEN ?_ ?_ Hdiff «RET» KTRpaco
              · intro r_s1 r_t1 rs_diff1 srcs1 tgts1 cid1 st1 ps1 pt1
                  REL1 WFR1 WFST1 RS1
                exact CIH _ _ _ _ _ _ _
                  ⟨rfl, rfl, HEq.rfl, r_i, r_s1, r_t1, rs_diff1, srcs1, tgts1,
                    cid1, st1, ps1, pt1, rfl, rfl, HEq.rfl, HEq.rfl,
                    WFS, REL1, WFR1, WFST1, RS1⟩
              · simpa [SRC, ElimRel.triggerAg] using Hsrc
              · simpa [TGT, ElimRel.triggerAg, itreeS.bind_bind] using Htgt
            | elim_rel_yield ntid ktrS0 ktrT0 itrS0 itrT0 SRC0 TGT0 RELnext =>
                have KTRpaco :
                    ∀ x : EventUnit.{g},
                      paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _
                        (SMod.sp_from md)) Bot4
                      (Any.t.{g}) (cUnit «Σ»)
                      (ktrS0 x) (ktrT0 x) := by
                  intro x
                  rcases RELnext x with h | h
                  · exact h
                  · cases h
                refine cancel_yield (Γ := Γ) (α := α) (β := β)
                  md (SMod.sp_from md) ntid
                  r_i r_s r_t rs_diff srcs tgts cid st psG ptG
                  ktrS0 ktrT0 Qo rr WFS rfl ?_ KEY EQLEN EQLEN2 RELfun
                  WFR WFST RS LEN ?_ ?_ Hdiff «RET» KTRpaco
                · intro r_s1 r_t1 rs_diff1 srcs1 tgts1 cid1 st1 ps1 pt1
                    REL1 WFR1 WFST1 RS1
                  exact CIH _ _ _ _ _ _ _
                    ⟨rfl, rfl, HEq.rfl, r_i, r_s1, r_t1, rs_diff1, srcs1, tgts1,
                      cid1, st1, ps1, pt1, rfl, rfl, HEq.rfl, HEq.rfl,
                      WFS, REL1, WFR1, WFST1, RS1⟩
                · simpa [SRC, SRC0] using Hsrc
                · simpa [TGT, TGT0, itreeS.bind_bind] using Htgt
            | elim_rel_spawn fn args ktrS0 ktrT0 itrS0 itrT0 SRC0 TGT0 RELnext =>
                have KTRpaco :
                    ∀ x : EventNat.{g},
                      paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _
                        (SMod.sp_from md)) Bot4
                      (Any.t.{g}) (cUnit «Σ»)
                      (ktrS0 x) (ktrT0 x) := by
                  intro x
                  rcases RELnext x with h | h
                  · exact h
                  · cases h
                refine cancel_spawn (Γ := Γ) (α := α) (β := β)
                  md (SMod.sp_from md) fn args
                  r_i r_s r_t rs_diff srcs tgts cid st psG ptG
                  ktrS0 ktrT0 Qo rr WFS rfl ?_ KEY EQLEN EQLEN2 RELfun
                  WFR WFST RS LEN ?_ ?_ Hdiff «RET» KTRpaco
                · intro r_s1 r_t1 rs_diff1 srcs1 tgts1 cid1 st1 ps1 pt1
                    REL1 WFR1 WFST1 RS1
                  exact CIH _ _ _ _ _ _ _
                    ⟨rfl, rfl, HEq.rfl, r_i, r_s1, r_t1, rs_diff1, srcs1, tgts1,
                      cid1, st1, ps1, pt1, rfl, rfl, HEq.rfl, HEq.rfl,
                      WFS, REL1, WFR1, WFST1, RS1⟩
                · simpa [SRC, SRC0] using Hsrc
                · simpa [TGT, TGT0, itreeS.bind_bind] using! Htgt
            | elim_rel_precond fspo fspo' varg itrS0 itrT0 ktrT0 RELnext TGT0 =>
                refine cancel_pre (Γ := Γ) (α := α) (β := β)
                  md (SMod.sp_from md)
                  r_i r_s r_t rs_diff srcs tgts cid st psG ptG
                  varg fspo fspo' Qo itrS0 ktrT0 rr WFS KEY EQLEN2 EQLEN
                  ?_ WFR WFST RS LEN Hdiff ?_ ?_ «RET» RELnext
                · intro i z x y Hr Hs Ht
                  exact REL.2.2 i z x y Hr Hs Ht
                · simpa [SRC] using Hsrc
                · simpa [TGT, TGT0, itreeS.bind_bind] using Htgt
            | elim_rel_postcond Qo0 Qo' vret itrS0 itrT0 ktrT0 RELnext TGT0 =>
                let ktrTAny : Any.t.{g} → crisAnyThread.{g} «Σ» :=
                  fun x => ktrT0 x
                have RELany :
                    ∃ Q, (Qo0 = some Q ∨
                          (Qo0 = none ∧ Q = fun varg arg => iprop(⌜varg = arg⌝))) ∧
                      ∃ Q', (Qo' = some Q' ∨
                            (Qo' = none ∧ Q' = fun varg arg => iprop(⌜varg = arg⌝))) ∧
                        (∀ ret, Q' vret ret ⊢ |==> Q vret ret) ∧
                        upaco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _
                          (SMod.sp_from md)) Bot4
                          (Any.t.{g}) (cUnit «Σ»)
                          itrS0 (ktrTAny vret) := by
                  simpa [ktrTAny] using RELnext
                refine cancel_post (Γ := Γ) (α := α) (β := β)
                  md (SMod.sp_from md)
                  r_i r_s r_t srcs tgts cid st psG ptG
                  vret Qo0 Qo' Qo itrS0 ktrTAny rs_diff rr WFS KEY
                  EQLEN2 EQLEN ?_ WFR WFST RS LEN Hdiff ?_ ?_ «RET» RELany
                · intro i x y z Hr Hs Ht
                  exact REL.2.2 i z x y Hr Hs Ht
                · simpa [SRC] using Hsrc
                · simpa [TGT, TGT0, ktrTAny, itreeS.bind_bind, ULift.up_down] using Htgt
            | elim_rel_gettid ktrS0 ktrT0 itrS0 itrT0 SRC0 TGT0 RELnext =>
                have KTRpaco :
                    ∀ x : EventNat.{g},
                      paco4 (@elim_rel_def.{g} Γ «Σ» α β _ _ _
                        (SMod.sp_from md)) Bot4
                      (Any.t.{g}) (cUnit «Σ»)
                      (ktrS0 x) (ktrT0 x) := by
                  intro x
                  rcases RELnext x with h | h
                  · exact h
                  · cases h
                refine cancel_gettid (Γ := Γ) (α := α) (β := β)
                  md (SMod.sp_from md)
                  r_i r_s r_t rs_diff srcs tgts cid st psG ptG
                  ktrS0 ktrT0 Qo rr WFS rfl ?_ KEY EQLEN EQLEN2 RELfun
                  WFR WFST RS LEN ?_ ?_ Hdiff «RET» KTRpaco
                · intro r_s1 r_t1 rs_diff1 srcs1 tgts1 cid1 st1 ps1 pt1
                    REL1 WFR1 WFST1 RS1
                  exact CIH _ _ _ _ _ _ _
                    ⟨rfl, rfl, HEq.rfl, r_i, r_s1, r_t1, rs_diff1, srcs1, tgts1,
                      cid1, st1, ps1, pt1, rfl, rfl, HEq.rfl, HEq.rfl,
                      WFS, REL1, WFR1, WFST1, RS1⟩
                · simpa [SRC, SRC0] using Hsrc
                · simpa [TGT, TGT0, itreeS.bind_bind] using Htgt
      | thread_rel_spawn src tgt rdiff tid itrS fspo varg arg bd NEQ0 NEQ
          SRC TGT PRE RELbody =>
          contradiction
      | thread_rel_yield src tgt rdiff tid itrS itrT Qo NEQ «RET» SRC TGT RELbody =>
          contradiction
    · have Hsrc_none : srcs[cid]? = none := by
        exact Iris.Std.List.lookup_ge_None_2 (by omega)
      rw [cancel_interpThread_none
        (prog := LMod.prog (Mod.to_lmod
          (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g} «Σ») (SMod.cancel md))) r_i))
        (tid := cid) (tp := srcs) (st := (st, r_s)) (Hi := Hsrc_none)]
      apply (Paco.gpaco7_step (gf_mon := gsim_mon))
      apply _gsim.gsim_tauL (ps0 := psG)
      unfold triggerUB unwrapU impossibleU
      apply _gsim.gsim_takeL (ps0 := psG)
      intro x
      cases x.down.down
  · exact ⟨rfl, rfl, HEq.rfl, r_i, r_s, r_t, rs_diff, srcs, tgts, cid, st,
      ps, pt, rfl, rfl, HEq.rfl, HEq.rfl, WFS, REL, WFR, WFST, RS⟩

set_option maxHeartbeats 8000000 in
@[rocq_alias cancel_main]
theorem cancel_main (md : SMod.t.{g} «Σ») (rs rt : GRAUR «Σ»)
    (WFS : SMod.cancellable md)
    (WF : Mod.wf (SMod.to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g} «Σ») (SMod.cancel md)))
    (VALID : ✓ rs)
    (MAIN :
      ∃ P Q, fspec_flat (PartialMap.get? (SMod.sp_from md).1 fname.entry) P Q ∧
        ((Own rs : iProp «Σ») ⊢ iprop(|==>
          ((P (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))
              (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())) ∗ Own rt) ∗
            (TIDAUTH 0) ∗ (YIELDAUTH 1)))) ∧
        ∀ varg arg, Q varg arg ⊢ iprop(⌜varg = arg⌝)) :
    gsim (Any.t.{g}) (Any.t.{g}) Eq smj_bot smj_bot
      (LMod.compile
        (Mod.to_lmod
          (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g} «Σ») (SMod.cancel md))) rs)
        (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
      (LMod.compile
        (Mod.to_lmod
          (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
            (SMod.sp_from md) md)) rt)
        (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))) := by
  cases hfind : PartialMap.get? (SMod.fnsems md) fname.entry with
  | none =>
      have Hraw : (SMod.fnsems md)[fname.entry]? = none := by
        simpa [PartialMap.get?, SMod.fnsems] using hfind
      have Hsrc :
          PartialMap.get?
            (LMod.fnsems (Mod.to_lmod
              (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g} «Σ») (SMod.cancel md))) rs))
            fname.entry = none := by
        unfold Mod.to_lmod MInline.inline SMod.to_mod SMod.cancel SMod.fnsems
          Mod.fnsems LMod.fnsems
        simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hraw]
      rw [cancel_compile_none_eq_triggerUB _ _ Hsrc]
      exact cancel_gsim_triggerUB_src smj_bot smj_bot
        (LMod.compile
          (Mod.to_lmod
            (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
              (SMod.sp_from md) md)) rt)
          cancel_unit_arg)
  | some opt =>
      cases opt with
      | none =>
          have Hraw : (SMod.fnsems md)[fname.entry]? = some none := by
            simpa [PartialMap.get?, SMod.fnsems] using hfind
          have Hsrc :
              PartialMap.get?
                (LMod.fnsems (Mod.to_lmod
                  (MInline.inline (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g} «Σ») (SMod.cancel md))) rs))
                fname.entry = none := by
            unfold Mod.to_lmod MInline.inline SMod.to_mod SMod.cancel SMod.fnsems
              Mod.fnsems LMod.fnsems
            simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hraw]
          rw [cancel_compile_none_eq_triggerUB _ _ Hsrc]
          exact cancel_gsim_triggerUB_src smj_bot smj_bot
            (LMod.compile
              (Mod.to_lmod
                (MInline.inline (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                  (SMod.sp_from md) md)) rt)
              cancel_unit_arg)
      | some sem =>
          rcases sem with ⟨msk, fspo, bd⟩
          set unitArg : Any.t.{g} :=
            Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()) with hunitArg
          set srcMod : Mod.t.{g} «Σ» :=
            SMod.to_mod (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g} «Σ») (SMod.cancel md) with hsrcMod
          set tgtMod : Mod.t.{g} «Σ» :=
            SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
              (SMod.sp_from md) md with htgtMod
          set srcEntry : Any.t.{g} → lmodThread.{g} «Σ» :=
            ModTr.trans_fnsem
              (SB.sandbox_body
                (inline_fsem srcMod
                  (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g} «Σ») (none, bd)))) with hsrcEntry
          set tgtEntry : Any.t.{g} → lmodThread.{g} «Σ» :=
            ModTr.trans_fnsem
              (SB.sandbox_body
                (inline_fsem tgtMod
                  (msk, SModTr.trans_cancel (Γ := Γ) (α := α) (β := β)
                    (SMod.sp_from md) (msk, (fspo, bd))))) with htgtEntry
          have Hraw :
              (SMod.fnsems md)[fname.entry]? = some (some (msk, (fspo, bd))) := by
            simpa [PartialMap.get?, SMod.fnsems] using hfind
          have Hsrc :
              PartialMap.get?
                (LMod.fnsems (Mod.to_lmod (MInline.inline srcMod) rs))
                fname.entry = some srcEntry := by
            subst srcEntry
            subst srcMod
            unfold Mod.to_lmod MInline.inline SMod.to_mod SMod.cancel
              SMod.fnsems Mod.fnsems LMod.fnsems
            simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hraw,
              SMod.cancel_fnsem, SMod.fnsem_to_mod]
          have Htgt :
              PartialMap.get?
                (LMod.fnsems (Mod.to_lmod (MInline.inline tgtMod) rt))
                fname.entry = some tgtEntry := by
            subst tgtEntry
            subst tgtMod
            unfold Mod.to_lmod MInline.inline SMod.to_mod_cancel SMod.fnsems
              Mod.fnsems LMod.fnsems
            simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hraw,
              SMod.fnsem_to_mod_cancel]
          rw [cancel_compile_some_eq_thread _ srcEntry unitArg Hsrc,
            cancel_compile_some_eq_thread _ tgtEntry unitArg Htgt]
          apply Paco.gpaco7_init
            (gf := @_gsim.{g,g+1,g+1})
            (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
            (gf_mon := gsim_mon)
            (wcom := Paco.cpn7_wcompat (@_gsim.{g,g+1,g+1}) gsim_mon)
          apply Paco.gpaco7_uclo
            (gf := @_gsim.{g,g+1,g+1})
            (uclo := @bindC.{g,g+1,g+1})
            (clo := Paco.cpn7 (@_gsim.{g,g+1,g+1}))
            (gf_mon := gsim_mon) (r := Bot7) (rg := Bot7)
            (leclo := bindC_spec)
          unfold bindC
          apply bindR.bindR_intro (RR := @cancel_eq.{g} «Σ»)
          · rw [hsrcEntry, htgtEntry]
            unfold ModTr.trans_fnsem
            have Hlookup_omap :
                PartialMap.get? (omap_id (SMod.fnsems md)) fname.entry =
                  some (msk, (fspo, bd)) := by
              rw [lookup_omap_id, hfind]
              rfl
            have WFscope :=
              SMod.well_scoped_fns md fname.entry (msk, (fspo, bd)) Hlookup_omap
            have WFS_entry : img_msk msk ∧ call_msk msk := by
              exact WFS fname.entry (some (msk, (fspo, bd))) hfind
            rw [sandbox_inline_commute
              (ms := srcMod) (msk := msk)
              (bd := SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
                (∅ : specmap.{g} «Σ») (none, bd))
              (arg := unitArg) WFS_entry.1]
            · rw [sandbox_inline_commute
                (ms := tgtMod) (msk := msk)
                (bd := SModTr.trans_cancel (Γ := Γ) (α := α) (β := β)
                  (SMod.sp_from md) (msk, (fspo, bd)))
                (arg := unitArg) WFS_entry.1]
              · have FINDcancel :
                    PartialMap.get? (SMod.fnsems (SMod.cancel md)) fname.entry =
                      some (some (msk, (none, bd))) := by
                  unfold SMod.cancel SMod.fnsems
                  simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hraw,
                    SMod.cancel_fnsem]
                rw [hsrcMod, htgtMod]
                unfold SModTr.trans_fnsem SModTr.trans_cancel
                rw [MIRed_HoareFun (SMod.cancel md)
                  (∅ : specmap.{g} «Σ») msk bd none unitArg fname.entry
                  FINDcancel WFS_entry.1]
                rw [MIRed_HoareFun_cancel md (SMod.sp_from md) msk bd fspo
                  unitArg fname.entry hfind WFS_entry.1]
                unfold elim_spawnee_precond ElimRel.cRet
                rw [itreeS.bind_tau]
                rw [itreeS.bind_tau]
                rw [itreeS.bind_ret_l]
                apply gsim_tau_src
                · rfl
                · apply gsim_tau_src
                  · rfl
                  · simp
                    unfold elim_spawnee_postcond ElimRel.cRet
                    rw [itreeS.bind_ret_r]
                    cases fspo with
                    | none =>
                        simp [itreeS.bind_tau, itreeS.bind_ret_l]
                        apply gsim_tau_tgt
                        · rfl
                        · apply gsim_tau_tgt
                          · rfl
                          · apply Paco.gpaco7_final
                              (@_gsim.{g,g+1,g+1})
                              (Paco.cpn7 (@_gsim.{g,g+1,g+1}))
                              gsim_mon Bot7 Bot7
                            right
                            let srcItr : crisAnyThread.{g} «Σ» :=
                              inline_body
                                (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                  (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                                (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                    (∅ : specmap.{g} «Σ») (bd unitArg)))
                            let tgtItr : crisAnyThread.{g} «Σ» :=
                              inline_body
                                (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                                  (SMod.sp_from md) md))
                                (SB.sandbox msk (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                    (SMod.sp_from md) (some msk) (bd unitArg)))
                            let tgtThread : lmodThread.{g} «Σ» :=
                              ⇓cris (ITree.bind tgtItr
                                (fun vret : Any.t.{g} =>
                                  elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                                    none vret))
                            have Hrel : Forall3i
                                (thread_rel (Γ := Γ) (α := α) (β := β)
                                  (SMod.sp_from md) 0)
                                [cUnit «Σ»] [⇓cris srcItr] [tgtThread] := by
                              refine ⟨rfl, rfl, ?_⟩
                              intro i x y z Hx Hy Hz
                              cases i with
                              | zero =>
                                  simp only [List.getElem?_cons_zero] at Hx Hy Hz
                                  cases Hx
                                  cases Hy
                                  cases Hz
                                  exact thread_rel.thread_rel_body (Γ := Γ) (α := α)
                                    (β := β) (sp := SMod.sp_from md) (cid := 0)
                                    (itrS := srcItr) (itrT := tgtItr)
                                    (src := ⇓cris srcItr) (tgt := tgtThread)
                                    (r_diff := cUnit «Σ») (tid := 0) (Qo := none)
                                    (by intro _; trivial) rfl
                                    (elim_rel_cancel (Γ := Γ) (α := α) (β := β) md
                                      (Any.t.{g}) msk (bd unitArg)
                                      WFS WFS_entry.1 WFS_entry.2)
                                    rfl rfl
                              | succ i =>
                                  simp only [List.getElem?_cons_succ, List.getElem?_nil] at Hx
                                  cases Hx
                            have Hwfst :
                                FinMap.map_Forall
                                  (fun _ x => x.isSome) (Mod.initial_st srcMod) :=
                              Mod.nodup_init srcMod WF.wf_scopes
                            have Hrs :
                                (Own rs : iProp «Σ») ⊢ iprop(|==>
                                  ((ownsList («Σ» := «Σ») [cUnit «Σ»]) ∗ Own rt ∗
                                    (TIDAUTH 0) ∗ (YIELDAUTH [cUnit «Σ»].length))) := by
                              have Hsp_none :
                                  PartialMap.get? (SMod.sp_from md).1 fname.entry = none := by
                                change PartialMap.get? (SMod.sp_core_from md) fname.entry = none
                                unfold SMod.sp_core_from
                                rw [lookup_omap_id]
                                simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hraw]
                              rcases MAIN with ⟨P, Q, Hflat, Hp, _Hq⟩
                              rw [Hsp_none] at Hflat
                              unfold fspec_flat or_else fspec_to_rel idx_to_rel
                                fspec_trivial at Hflat
                              rcases Hflat with ⟨x, rfl, rfl⟩
                              iintro HrsOwn
                              imod Hp $$ HrsOwn with ⟨⟨_Hpre, HrtOwn⟩, Htid, Hyield⟩
                              imodintro
                              isplitl []
                              · dsimp [ownsList]
                                isplitl []
                                · iapply Own_unit
                                · iemp_intro
                              · isplitl [HrtOwn]
                                · iexact HrtOwn
                                · isplitl [Htid]
                                  · iexact Htid
                                  · iexact Hyield
                            simpa [srcItr, tgtItr, tgtThread, LMod.prog, LMod.initial_st,
                              Mod.to_lmod, elim_spawnee_postcond, ElimRel.cRet] using!
                              (cancel_elim (Γ := Γ) (α := α) (β := β) md rt rs rt [cUnit «Σ»] [⇓cris srcItr] [tgtThread]
                                0 (Mod.initial_st srcMod) smj_top smj_top
                                WFS Hrel VALID Hwfst Hrs)
                    | some fsp =>
                        simp [itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l]
                        have Hsp :
                            PartialMap.get? (SMod.sp_from md).1 fname.entry = some fsp := by
                          change PartialMap.get? (SMod.sp_core_from md) fname.entry =
                            some fsp
                          unfold SMod.sp_core_from
                          rw [lookup_omap_id]
                          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Hraw]
                        rcases MAIN with ⟨P, Q, Hflat0, Hp, Hq⟩
                        rw [Hsp] at Hflat0
                        have Hflat : fsp P Q := by
                          simpa [fspec_flat, or_else] using Hflat0
                        have Hp_split :
                            (Own rs : iProp «Σ») ⊢ iprop(|==>
                              ((P unitArg unitArg ∗ Own rt) ∗
                                ((TIDAUTH 0) ∗ (YIELDAUTH 1)))) := by
                          iintro HrsOwn
                          imod Hp $$ HrsOwn with ⟨⟨HP, HrtOwn⟩, Htid, Hyield⟩
                          imodintro
                          isplitl [HP HrtOwn]
                          · isplitl [HP]
                            · iexact HP
                            · iexact HrtOwn
                          · isplitl [Htid]
                            · iexact Htid
                            · iexact Hyield
                        rcases Own_bupd_split (a := rs)
                            (P := iprop(P unitArg unitArg ∗ Own rt))
                            (Q := iprop((TIDAUTH 0) ∗ (YIELDAUTH 1)))
                            Hp_split VALID with
                          ⟨rs1, rs2, HrsSplit, Hrs1, Hrs2, _Hrs_valid⟩
                        have Hrs1_valid : ✓ rs1 := by
                          apply Own_wand_valid (a1 := rs) (a2 := rs1) (VALID := VALID)
                          iintro HrsOwn
                          imod HrsSplit $$ HrsOwn with ⟨Hrs1Own, _Hrs2Own⟩
                          imodintro
                          iexact Hrs1Own
                        have Hrs1_assume :
                            (Own rs1 : iProp «Σ») ⊢
                              iprop(|==> (P unitArg unitArg ∗ Own rt)) := by
                          iintro Hrs1Own
                          ihave Hpre_rt := Hrs1 $$ Hrs1Own
                          imodintro
                          iexact Hpre_rt
                        let srcItr : crisAnyThread.{g} «Σ» :=
                          inline_body
                            (sandboxed_prog (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                              (∅ : specmap.{g} «Σ») (SMod.cancel md)))
                            (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                (∅ : specmap.{g} «Σ») (bd unitArg)))
                        let tgtItr (arg : Any.t.{g}) : crisAnyThread.{g} «Σ» :=
                          inline_body
                            (sandboxed_prog (SMod.to_mod_cancel (Γ := Γ) (α := α)
                              (β := β) (SMod.sp_from md) md))
                            (SB.sandbox msk (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                (SMod.sp_from md) (some msk) (bd arg)))
                        let tgtBody (Q' : postRel.{g} «Σ») (arg : Any.t.{g}) :
                            crisAnyThread.{g} «Σ» :=
                          ITree.bind (tgtItr arg)
                            (fun vret : Any.t.{g} =>
                              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                                (some Q') vret)
                        let FspW : FSpec.{g} «Σ» fsp :=
                          FSpec_mk P Q Hflat
                        let ArgW : Any.t.{g} := unitArg
                        let afterAssumeK
                            (PQ : FSpec.{g} «Σ» fsp)
                            (arg : Any.t.{g}) :
                            Unit → crisAnyThread.{g} «Σ» :=
                          fun _ => Tau (tgtBody PQ.Postcond arg)
                        let afterAny (PQ : FSpec.{g} «Σ» fsp)
                            (arg : Any.t.{g}) :
                            crisAnyThread.{g} «Σ» :=
                          Tau (crisAssume
                            (PQ.Precond arg unitArg) (afterAssumeK PQ arg))
                        let afterTakeAny
                            (PQ : FSpec.{g} «Σ» fsp) :
                            crisAnyThread.{g} «Σ» :=
                          crisTake (Any.t.{g}) (afterAny PQ)
                        let afterFsp :
                            FSpec.{g} «Σ» fsp →
                              crisAnyThread.{g} «Σ» :=
                          fun PQ => Tau (afterTakeAny PQ)
                        refine gsim_Take_tgt
                          (X := FSpec.{g} «Σ» fsp)
                          (k := afterFsp) (Hi := ?_) (SIM := ?_)
                        · simp [afterFsp, afterTakeAny, afterAny, afterAssumeK,
                            tgtBody, tgtItr, ElimRel.takeFSpec, ElimRel.takeAny,
                            elim_spawnee_postcond, ElimRel.chooseAny,
                            ElimRel.triggerAssume, ElimRel.triggerGuarantee,
                            ElimRel.cRet, crisTake, crisCore, crisAssume]
                        · refine ⟨FspW, ?_⟩
                          refine gsim_tau_tgt (k := afterTakeAny FspW) (Hi := ?_)
                            (SIM := ?_)
                          · simp [afterFsp]
                          · refine gsim_Take_tgt (X := Any.t.{g})
                              (k := afterAny FspW) (Hi := ?_) (SIM := ?_)
                            · simp [afterTakeAny]
                            · refine ⟨ArgW, ?_⟩
                              refine gsim_tau_tgt (k := crisAssume
                                  (FspW.Precond ArgW unitArg)
                                  (afterAssumeK FspW ArgW)) (Hi := ?_) (SIM := ?_)
                              · simp [afterAny]
                              · let Passume : iProp «Σ» :=
                                  FspW.Precond ArgW unitArg
                                refine gsim_Assume_tgt (P := Passume)
                                  (k := afterAssumeK FspW ArgW) (Hi := ?_)
                                  (SIM := ?_)
                                · dsimp [Passume]
                                  rfl
                                · refine ⟨rs1, Hrs1_valid, ?_, ?_⟩
                                  · dsimp [Passume, FspW, ArgW]
                                    exact Hrs1_assume
                                  · refine gsim_tau_tgt (k := tgtBody Q unitArg)
                                      (Hi := ?_) (SIM := ?_)
                                    · simp [afterAssumeK, tgtBody, FspW, ArgW]
                                    · apply Paco.gpaco7_final
                                        (@_gsim.{g,g+1,g+1})
                                        (Paco.cpn7 (@_gsim.{g,g+1,g+1}))
                                        gsim_mon Bot7 Bot7
                                      right
                                      let tgtItr0 : crisAnyThread.{g} «Σ» :=
                                        tgtItr unitArg
                                      let tgtThread : lmodThread.{g} «Σ» :=
                                        ⇓cris (tgtBody Q unitArg)
                                      have Hrel : Forall3i
                                          (thread_rel (Γ := Γ) (α := α) (β := β)
                                            (SMod.sp_from md) 0)
                                          [cUnit «Σ»] [⇓cris srcItr] [tgtThread] := by
                                        refine ⟨rfl, rfl, ?_⟩
                                        intro i x y z Hx Hy Hz
                                        cases i with
                                        | zero =>
                                            simp only [List.getElem?_cons_zero] at Hx Hy Hz
                                            cases Hx
                                            cases Hy
                                            cases Hz
                                            exact thread_rel.thread_rel_body (Γ := Γ)
                                              (α := α) (β := β) (sp := SMod.sp_from md)
                                              (cid := 0) (itrS := srcItr)
                                              (itrT := tgtItr0) (src := ⇓cris srcItr)
                                              (tgt := tgtThread) (r_diff := cUnit «Σ»)
                                              (tid := 0) (Qo := some Q)
                                              (by intro _; exact Hq) rfl
                                              (elim_rel_cancel (Γ := Γ) (α := α)
                                                (β := β) md
                                                (Any.t.{g}) msk
                                                (bd unitArg) WFS WFS_entry.1
                                                WFS_entry.2)
                                              rfl (by dsimp [tgtThread, tgtBody, tgtItr0])
                                        | succ i =>
                                            simp only [List.getElem?_cons_succ,
                                              List.getElem?_nil] at Hx
                                            cases Hx
                                      have Hwfst :
                                          FinMap.map_Forall
                                            (fun _ x => x.isSome)
                                            (Mod.initial_st srcMod) :=
                                        Mod.nodup_init srcMod WF.wf_scopes
                                      have Hrs :
                                          (Own rs : iProp «Σ») ⊢ iprop(|==>
                                            ((ownsList («Σ» := «Σ») [cUnit «Σ»]) ∗
                                              Own rs1 ∗ (TIDAUTH 0) ∗
                                                (YIELDAUTH [cUnit «Σ»].length))) := by
                                        iintro HrsOwn
                                        imod HrsSplit $$ HrsOwn with ⟨Hrs1Own, Hrs2Own⟩
                                        ihave Htok := Hrs2 $$ Hrs2Own
                                        ihave ⟨Htid, Hyield⟩ := Htok
                                        imodintro
                                        isplitl []
                                        · dsimp [ownsList]
                                          isplitl []
                                          · iapply Own_unit
                                          · iemp_intro
                                        · isplitl [Hrs1Own]
                                          · iexact Hrs1Own
                                          · isplitl [Htid]
                                            · iexact Htid
                                            · iexact Hyield
                                      simpa [srcItr, tgtItr, tgtItr0, tgtBody, tgtThread,
                                        FspW, ArgW, afterFsp, afterTakeAny, afterAny,
                                        afterAssumeK, LMod.prog, LMod.initial_st,
                                        Mod.to_lmod] using!
                                        (cancel_elim (Γ := Γ) (α := α) (β := β)
                                          md rt rs rs1 [cUnit «Σ»]
                                          [⇓cris srcItr] [tgtThread] 0
                                          (Mod.initial_st srcMod) smj_top smj_top
                                          WFS Hrel VALID Hwfst Hrs)
              · rw [htgtMod]
                simpa [SMod.to_mod_cancel, Mod.scopes, SMod.scopes] using WFscope
            · rw [hsrcMod]
              simpa [SMod.to_mod, SMod.cancel, Mod.scopes, SMod.scopes] using WFscope
          · intro vret_src vret_tgt Hret
            apply (Paco.gpaco7_step (gf_mon := gsim_mon))
            apply _gsim.gsim_ret
            rcases Hret with ⟨_, _, _, _, _, Hret_eq⟩
            exact Hret_eq
