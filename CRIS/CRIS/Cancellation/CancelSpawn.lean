/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.ElimRel

@[expose] public section

/-!
# Spawn cancellation

Lean port of `theories/cancellation/CancelSpawn.v`.
-/

set_option linter.unusedVariables false

universe g

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open Paco
open scoped itreeS.ITreeNotations

noncomputable section

private theorem cancelSpawn_interp_stateE_triggerUB_tail {«Σ» : GRA.{g+1}}
    {A : Type u}
    (k : A →
      Citree.{g} (lstateE.{g} (GRAUR «Σ») +' coreE.{g}) lmodThreadRet.{g})
    (st : lstateT.{g} (GRAUR «Σ»)) :
    LModTr.interp_stateE (E := coreE.{g}) lmodThreadRet.{g}
      (ITree.bind
        (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
          (A := A)) k)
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

private theorem cancelSpawn_spawnThreadCont_none {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ») (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Nat → Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (Hfn : prog fn = none) :
    spawnThreadCont prog tid tp st fn args k =
      triggerUB (E := coreE.{g}) (A := threadRet.{g} «Σ») := by
  unfold spawnThreadCont
  rw [Hfn]
  change
    LModTr.interp_stateE (E := coreE.{g}) lmodThreadRet.{g}
      (ITree.bind
        (triggerUB (E := lstateE.{g} (GRAUR «Σ») +' coreE.{g})
          (A := Any.t.{g} → lmodThread.{g} «Σ»)) _)
      st =
    triggerUB (E := coreE.{g}) (A := threadRet.{g} «Σ»)
  rw [cancelSpawn_interp_stateE_triggerUB_tail]

private theorem cancelSpawn_spawnThreadCont_some {«Σ» : GRA.{g+1}}
    (prog : lmodProg.{g} «Σ») (tid : Nat) (tp : List (lmodThread.{g} «Σ»))
    (st : lstateT.{g} (GRAUR «Σ»)) (fn : String) (args : Any.t.{g})
    (k : Nat → Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (bd : Any.t.{g} → lmodThread.{g} «Σ») (Hfn : prog fn = some bd) :
    spawnThreadCont prog tid tp st fn args k =
      interpThread prog tid ((tp.set tid (⇓cris (k tp.length))) ++ [bd args]) st := by
  unfold spawnThreadCont interpThread
  rw [Hfn]
  simp [unwrapU, itreeS.bind_ret_l]

private theorem cancelSpawn_gsim_triggerUB_src {«Σ» : GRA.{g+1}}
    {rel co : GSimRel.{g,g+1,g+1}}
    {RR : threadRet.{g} «Σ» → threadRet.{g} «Σ» → Prop}
    (ps pt : smj) (itr_tgt : Citree.{g} coreE.{g} (threadRet.{g} «Σ»)) :
    gpaco7 (@_gsim.{g,g+1,g+1}) (cpn7 (@_gsim.{g,g+1,g+1})) rel co
      (threadRet.{g} «Σ») (threadRet.{g} «Σ») RR ps pt
      (triggerUB (E := coreE.{g}) (A := threadRet.{g} «Σ»)) itr_tgt := by
  apply gpaco7_step (gf := @_gsim.{g,g+1,g+1}) (clo := cpn7 (@_gsim.{g,g+1,g+1})) gsim_mon
  unfold triggerUB unwrapU impossibleU
  apply _gsim.gsim_takeL (ps0 := ps)
  intro x
  cases x.down.down

private abbrev cancelSpawn_spawnTargetK {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}}
    [α : GAT.t.{g+1}] [β : GATIntp.t (iProp «Σ») α]
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (fspo : Option (fspec_rel.{g} «Σ»)) (args varg : Any.t.{g})
    (ktrT : EventNat.{g} → crisAnyThread.{g} «Σ»)
    (Qo : Option (postRel.{g} «Σ»)) (tid : Nat) : crisAnyThread.{g} «Σ» :=
  Tau <| ITree.bind (ElimRel.triggerAssume (YIELD tid)) fun _ =>
  Tau <| ITree.bind
    (ElimRel.chooseFSpec (or_else fspo (fspec_to_rel fspec_trivial))) fun PQ =>
  Tau <| ITree.bind
    (ElimRel.triggerGuarantee
      (iprop((YIELD tid) -∗ (TID tid) -∗
        (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))) -∗
        (PQ.Precond args varg)))) fun _ =>
  Tau <| ITree.bind (ktrT (ULift.up tid)) fun vret =>
    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret

private theorem cancelSpawn_rsgen {«Σ» : GRA.{g+1}} [concGS «Σ»]
    (r_s r_t : GRAUR «Σ») (rs_diff : List (GRAUR «Σ»)) (cid : Nat)
    (RS : (Own r_s : iProp «Σ») ⊢
      iprop(|==> (ownsList rs_diff ∗ (Own r_t) ∗ (TIDAUTH cid) ∗
        (YIELDAUTH rs_diff.length)))) :
    (Own r_s : iProp «Σ») ⊢
      iprop(|==>
        (((ownsList rs_diff ∗ (TIDAUTH cid)) ∗
            (YieldTokenAuth («Σ» := «Σ») (rs_diff.length + 1))) ∗
          ((Own r_t) ∗ (YieldToken («Σ» := «Σ») rs_diff.length)))) := by
  iintro S
  imod RS $$ S with ⟨D, R, TA, YA⟩
  ihave ⟨YA, NY⟩ := (YieldToken_gen (nths := rs_diff.length)) $$ YA
  imodintro
  isplitl [D TA YA]
  · isplitl [D TA]
    · isplitl [D]
      · iexact D
      · iexact TA
    · iexact YA
  · isplitl [R]
    · iexact R
    · iexact NY

private theorem cancelSpawn_split_valid_right {«Σ» : GRA.{g+1}}
    {a a₁ a₂ : GRAUR «Σ»}
    (Hsplit : (Own a : iProp «Σ») ⊢ iprop(|==> (Own a₁ ∗ Own a₂)))
    (VALID : ✓ a) : ✓ a₂ := by
  have Hop : (Own a : iProp «Σ») ⊢ iprop(|==> Own (a₁ • a₂)) := by
    iintro Hown
    imod Hsplit $$ Hown with ⟨H1, H2⟩
    imodintro
    rw [Own_op]
    isplitl [H1]
    · iexact H1
    · iexact H2
  exact Discrete.CMRA.valid_op_right (Own_wand_valid Hop VALID)

@[simp] private theorem cancelSpawn_list_set_set_same {α : Type u}
    (l : List α) (i : Nat) (a b : α) :
    (l.set i a).set i b = l.set i b := by
  apply List.ext_getElem?
  intro j
  simp [List.getElem?_set]

private theorem cancelSpawn_list_set_append_left {α : Type u}
    (l : List α) {i : Nat} (h : i < l.length) (a b c : α) :
    ((l.set i a) ++ [b]).set i c = (l.set i c) ++ [b] := by
  apply List.ext_getElem?
  intro j
  simp [List.getElem?_set, List.getElem?_append, h]

set_option maxHeartbeats 2000000 in
@[rocq_alias cancel_spawn]
theorem cancel_spawn {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [α : GAT.t.{g+1}]
    [β : GATIntp.t (iProp «Σ») α]
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ»)
    (fn : String) (args : Any.t.{g}) :
    CANCEL_GOAL (Γ := Γ) (α := α) (β := β) md sp
      EventNat.{g}
      (HoareSpawnE (Γ := Γ) (α := α) (β := β)
        (fspo := none) (sspo := false) fn args)
      (HoareSpawnE (Γ := Γ) (α := α) (β := β)
        (fspo := (SMod.sp_from md).1[fname.funid fn]?) (sspo := true) fn args) := by
  unfold CANCEL_GOAL
  intro r_i r_s r_t rs_diff srcs tgts cid st ps pt ktrS ktrT Qo r WFS VP CIH KEY
    EQLEN EQLEN2 REL WFR WFST RS LEN x0 x1 x2 «RET» KTR
  subst VP
  have hsrc : srcs[cid]? =
      some (⇓cris (crisSpawn fn args (fun tid => Tau (ktrS (ULift.up tid))))) := by
    simpa [HoareSpawnE, ElimRel.triggerSpawn, crisSpawn, crisCallCore, itreeS.bind_bind,
      itreeS.bind_tau, itreeS.bind_ret_l, ElimRel.cRet] using x0
  apply gsim_Spawn_src
  · exact hsrc
  · cases hfn : (SMod.fnsems md)[fname.funid fn]?
    case none =>
      have hprog :
          LMod.prog
            (Mod.to_lmod
              (MInline.inline
                (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap «Σ») (SMod.cancel md))) r_i) fn = none := by
        unfold LMod.prog
        rw [Mod.to_lmod_fnsems]
        simp [MInline.inline, Mod.fnsems, SMod.to_mod, SMod.cancel, SMod.fnsems,
          PartialMap.get?, Std.ExtTreeMap.getElem?_map, hfn]
      rw [cancelSpawn_spawnThreadCont_none
        (prog := LMod.prog
          (Mod.to_lmod
            (MInline.inline
              (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                (∅ : specmap «Σ») (SMod.cancel md))) r_i))
        (tid := cid) (tp := srcs) (st := (st, r_s)) (fn := fn) (args := args)
        (k := fun tid => Tau (ktrS (ULift.up tid))) hprog]
      exact cancelSpawn_gsim_triggerUB_src (rel := Bot7) (co := r) (RR := cancel_eq)
        smj_top pt _
    case some opt =>
      cases opt with
      | none =>
          have hprog :
              LMod.prog
                (Mod.to_lmod
                  (MInline.inline
                    (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap «Σ») (SMod.cancel md))) r_i) fn = none := by
            unfold LMod.prog
            rw [Mod.to_lmod_fnsems]
            simp [MInline.inline, Mod.fnsems, SMod.to_mod, SMod.cancel, SMod.fnsems,
              PartialMap.get?, Std.ExtTreeMap.getElem?_map, hfn]
          rw [cancelSpawn_spawnThreadCont_none
            (prog := LMod.prog
              (Mod.to_lmod
                (MInline.inline
                  (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap «Σ») (SMod.cancel md))) r_i))
            (tid := cid) (tp := srcs) (st := (st, r_s)) (fn := fn) (args := args)
            (k := fun tid => Tau (ktrS (ULift.up tid))) hprog]
          exact cancelSpawn_gsim_triggerUB_src (rel := Bot7) (co := r) (RR := cancel_eq)
            smj_top pt _
      | some kb =>
          rcases kb with ⟨msk, fspo, bd⟩
          have FIND :
              PartialMap.get? (SMod.fnsems md) (fname.funid fn) =
                some (some (msk, (fspo, bd))) := by
            simpa [PartialMap.get?] using hfn
          let progS :=
            LMod.prog
              (Mod.to_lmod
                (MInline.inline
                  (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap «Σ») (SMod.cancel md))) r_i)
          have hprogS : ∃ bdS : Any.t.{g} → lmodThread.{g} «Σ»,
              progS fn = some bdS := by
            unfold progS LMod.prog
            rw [Mod.to_lmod_fnsems]
            simp [MInline.inline, Mod.fnsems, SMod.to_mod, SMod.cancel,
              SMod.cancel_fnsem, SMod.fnsem_to_mod, SMod.fnsems, PartialMap.get?,
              Std.ExtTreeMap.getElem?_map, hfn]
          rcases hprogS with ⟨bdS, hprogS⟩
          rw [cancelSpawn_spawnThreadCont_some (prog := progS) (tid := cid) (tp := srcs)
            (st := (st, r_s)) (fn := fn) (args := args)
            (k := fun tid => Tau (ktrS (ULift.up tid))) bdS hprogS]
          apply gsim_tau_src (k := ktrS (ULift.up srcs.length))
          · simp [List.getElem?_append, LEN]
          · have Hfnsp : (SMod.sp_from md).1[fname.funid fn]? = fspo := by
              change PartialMap.get? (SMod.sp_core_from md) (fname.funid fn) = fspo
              unfold SMod.sp_core_from SMod.fnsems
              simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, hfn]
            rw [Hfnsp] at x1
            apply gsim_Choose_tgt (X := Any.t.{g})
              (k := fun varg : Any.t.{g} =>
                Tau <| ITree.bind (ElimRel.triggerSpawn («Σ» := «Σ») fn varg) fun tid =>
                Tau <| ITree.bind (ElimRel.triggerAssume (YIELD tid.down)) fun _ =>
                Tau <| ITree.bind
                  (ElimRel.chooseFSpec (or_else fspo (fspec_to_rel fspec_trivial))) fun PQ =>
                Tau <| ITree.bind
                  (ElimRel.triggerGuarantee
                    (iprop((YIELD tid.down) -∗ (TID tid.down) -∗
                      (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))) -∗
                      (PQ.Precond args varg)))) fun _ =>
                Tau <| ITree.bind (ktrT tid) fun vret =>
                  elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)
            · simpa [HoareSpawnE, ElimRel.chooseAny, crisChoose, crisCore, crisTrans,
                itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l, ElimRel.cRet] using x1
            · intro varg
              apply gsim_tau_tgt (k := ITree.bind
                (ElimRel.triggerSpawn («Σ» := «Σ») fn varg) fun tid =>
                Tau <| ITree.bind (ElimRel.triggerAssume (YIELD tid.down)) fun _ =>
                Tau <| ITree.bind
                  (ElimRel.chooseFSpec (or_else fspo (fspec_to_rel fspec_trivial))) fun PQ =>
                Tau <| ITree.bind
                  (ElimRel.triggerGuarantee
                    (iprop((YIELD tid.down) -∗ (TID tid.down) -∗
                      (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))) -∗
                      (PQ.Precond args varg)))) fun _ =>
                Tau <| ITree.bind (ktrT tid) fun vret =>
                  elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)
              · have LENT : cid < tgts.length := by simpa [EQLEN] using LEN
                simp [LENT]
              · apply gsim_Spawn_tgt (fn := fn) (args := varg)
                  (k := cancelSpawn_spawnTargetK (Γ := Γ) (α := α) (β := β)
                    fspo args varg ktrT Qo)
                · have LENT : cid < tgts.length := by simpa [EQLEN] using LEN
                  simp [crisSpawn, crisCallCore, cancelSpawn_spawnTargetK, LENT]
                · have hprogT : ∃ bdT : Any.t.{g} → lmodThread.{g} «Σ»,
                      LMod.prog (Mod.to_lmod (MInline.inline
                        (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                          (SMod.sp_from md) md)) r_i) fn = some bdT := by
                    unfold LMod.prog
                    rw [Mod.to_lmod_fnsems]
                    simp [MInline.inline, Mod.fnsems, SMod.to_mod_cancel,
                      SMod.fnsem_to_mod_cancel, SMod.fnsems, PartialMap.get?,
                      Std.ExtTreeMap.getElem?_map, hfn]
                  rcases hprogT with ⟨bdT, hprogT⟩
                  rw [cancelSpawn_spawnThreadCont_some
                    (prog := LMod.prog (Mod.to_lmod (MInline.inline
                      (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
                        (SMod.sp_from md) md)) r_i))
                    (tid := cid) (tp := _) (st := (st, r_t)) (fn := fn)
                    (args := varg)
                    (k := cancelSpawn_spawnTargetK (Γ := Γ) (α := α) (β := β)
                      fspo args varg ktrT Qo)
                    (bd := bdT) (Hfn := hprogT)]
                  apply gsim_tau_tgt (k := ITree.bind
                    (ElimRel.triggerAssume (YIELD tgts.length)) fun _ =>
                    Tau <| ITree.bind
                      (ElimRel.chooseFSpec (or_else fspo (fspec_to_rel fspec_trivial))) fun PQ =>
                    Tau <| ITree.bind
                      (ElimRel.triggerGuarantee
                        (iprop((YIELD tgts.length) -∗ (TID tgts.length) -∗
                          (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))) -∗
                          (PQ.Precond args varg)))) fun _ =>
                    Tau <| ITree.bind (ktrT (ULift.up tgts.length)) fun vret =>
                      elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)
                  · have LENT : cid < tgts.length := by simpa [EQLEN] using LEN
                    simp [cancelSpawn_spawnTargetK, List.getElem?_append, LENT]
                  · have RSgen : (Own r_s : iProp «Σ») ⊢
                        iprop(|==>
                          (((ownsList rs_diff ∗ (TIDAUTH cid)) ∗
                              (YieldTokenAuth («Σ» := «Σ») (rs_diff.length + 1))) ∗
                            ((Own r_t) ∗ (YieldToken («Σ» := «Σ») rs_diff.length)))) :=
                      cancelSpawn_rsgen (r_s := r_s) (r_t := r_t) (rs_diff := rs_diff)
                        (cid := cid) RS
                    rcases Own_bupd_split RSgen WFR with
                      ⟨r_t1, r_t2, Hr_t, Hr_t1, Hr_t2, Hr_t_valid⟩
                    have RES : ✓ r_t2 ∧
                        ((Own r_t2 : iProp «Σ») ⊢
                          iprop(|==> ((YIELD tgts.length) ∗ Own r_t))) := by
                      constructor
                      · exact Discrete.CMRA.valid_op_right Hr_t_valid
                      · rw [← EQLEN, ← EQLEN2]
                        iintro H
                        ihave ⟨R, Y⟩ := Hr_t2 $$ H
                        imodintro
                        isplitl [Y]
                        · iexact Y
                        · iexact R
                    apply gsim_Assume_tgt (P := YIELD tgts.length)
                      (k := fun _ : Unit =>
                        Tau <| ITree.bind
                          (ElimRel.chooseFSpec
                            (or_else fspo (fspec_to_rel fspec_trivial))) fun PQ =>
                        Tau <| ITree.bind
                          (ElimRel.triggerGuarantee
                            (iprop((YIELD tgts.length) -∗ (TID tgts.length) -∗
                              (winv (α := α) (β := β)
                                ((⊤ : CoPset), (⊤ : CoPset))) -∗
                              (PQ.Precond args varg)))) fun _ =>
                        Tau <| ITree.bind
                          (ktrT (ULift.up tgts.length)) fun vret =>
                          elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                            Qo vret)
                    · have LENT : cid < tgts.length := by simpa [EQLEN] using LEN
                      simp [List.getElem?_append, ElimRel.triggerAssume, LENT]
                    · refine ⟨r_t2, RES.1, RES.2, ?_⟩
                      apply gsim_tau_tgt (k := ITree.bind
                        (ElimRel.chooseFSpec
                          (or_else fspo (fspec_to_rel fspec_trivial))) fun PQ =>
                        Tau <| ITree.bind
                          (ElimRel.triggerGuarantee
                            (iprop((YIELD tgts.length) -∗ (TID tgts.length) -∗
                              (winv (α := α) (β := β)
                                ((⊤ : CoPset), (⊤ : CoPset))) -∗
                              (PQ.Precond args varg)))) fun _ =>
                        Tau <| ITree.bind
                          (ktrT (ULift.up tgts.length)) fun vret =>
                          elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                            Qo vret)
                      · have LENT : cid < tgts.length := by simpa [EQLEN] using LEN
                        simp [List.getElem?_append, LENT]
                      · apply gpaco7_step (gf := @_gsim.{g,g+1,g+1})
                          (clo := cpn7 (@_gsim.{g,g+1,g+1})) gsim_mon
                        apply _gsim.gsim_progress (ps0 := smj_mid) (pt0 := smj_mid)
                        · apply gsim_Choose_tgt
                            (X := FSpec.{g} «Σ»
                              (or_else fspo (fspec_to_rel fspec_trivial)))
                            (k := fun PQ : FSpec.{g} «Σ»
                                (or_else fspo (fspec_to_rel fspec_trivial)) =>
                              Tau <| ITree.bind
                                (ElimRel.triggerGuarantee
                                  (iprop((YIELD tgts.length) -∗ (TID tgts.length) -∗
                                    (winv (α := α) (β := β)
                                      ((⊤ : CoPset), (⊤ : CoPset))) -∗
                                    (PQ.Precond args varg)))) fun _ =>
                              Tau <| ITree.bind
                                (ktrT (ULift.up tgts.length)) fun vret =>
                                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                                  Qo vret)
                          · have LENT : cid < tgts.length := by simpa [EQLEN] using LEN
                            simp [List.getElem?_append, ElimRel.chooseFSpec, crisChoose,
                              crisCore, LENT]
                          · intro PQ
                            apply gsim_tau_tgt (k := ITree.bind
                              (ElimRel.triggerGuarantee
                                (iprop((YIELD tgts.length) -∗ (TID tgts.length) -∗
                                  (winv (α := α) (β := β)
                                    ((⊤ : CoPset), (⊤ : CoPset))) -∗
                                  (PQ.Precond args varg)))) fun _ =>
                              Tau <| ITree.bind
                                (ktrT (ULift.up tgts.length)) fun vret =>
                                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                                  Qo vret)
                            · have LENT : cid < tgts.length := by simpa [EQLEN] using LEN
                              simp [List.getElem?_append, LENT]
                            · apply gsim_Guarantee_tgt
                                (P := iprop((YIELD tgts.length) -∗ (TID tgts.length) -∗
                                  (winv (α := α) (β := β)
                                    ((⊤ : CoPset), (⊤ : CoPset))) -∗
                                  (PQ.Precond args varg)))
                                (k := fun _ : Unit =>
                                  Tau <| ITree.bind
                                    (ktrT (ULift.up tgts.length)) fun vret =>
                                    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                                      Qo vret)
                              · have LENT : cid < tgts.length := by simpa [EQLEN] using LEN
                                simp [List.getElem?_append, ElimRel.triggerGuarantee,
                                  crisGuarantee, LENT]
                              · intro r_t3 Hr_t3
                                apply gsim_tau_tgt
                                  (k := ITree.bind
                                    (ktrT (ULift.up tgts.length)) fun vret =>
                                    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                                      Qo vret)
                                · have LENT : cid < tgts.length := by simpa [EQLEN] using LEN
                                  simp [List.getElem?_append, LENT]
                                · rcases Hr_t3 with ⟨WFr_t3, Hr_t3own⟩
                                  rcases Own_bupd_split Hr_t3own RES.1 with
                                    ⟨r_t21, r_t22, Hr_t2', Hr_t21, Hr_t22,
                                      Hr_t2_valid⟩
                                  simp
                                  rw [cancelSpawn_list_set_append_left srcs LEN]
                                  have LENT : cid < tgts.length := by
                                    simpa [EQLEN] using LEN
                                  rw [cancelSpawn_list_set_append_left tgts LENT]
                                  gbase
                                  refine CIH r_s r_t3
                                    ((rs_diff.set cid (cUnit «Σ»)) ++ [r_t21])
                                    ((srcs.set cid
                                      (⇓cris (ktrS (ULift.up srcs.length)))) ++
                                      [bdS args])
                                    ((tgts.set cid
                                      (⇓cris (ITree.bind
                                        (ktrT (ULift.up tgts.length)) fun vret =>
                                        elim_spawnee_postcond (Γ := Γ) (α := α) (β := β)
                                          Qo vret))) ++
                                      [bdT varg])
                                    cid st smj_mid smj_top ?_ WFR WFST ?_
                                  · refine ⟨?_, ?_, ?_⟩
                                    · simp [EQLEN, EQLEN2]
                                    · simp [EQLEN]
                                    · intro i x y z Hx Hy Hz
                                      by_cases hcid : i = cid
                                      · subst i
                                        have LENR : cid < rs_diff.length := by omega
                                        simp [List.getElem?_append, LEN, LENT, LENR] at Hx Hy Hz
                                        subst x
                                        subst y
                                        subst z
                                        apply thread_rel.thread_rel_body
                                        · exact «RET»
                                        · rfl
                                        · simpa [EQLEN] using!
                                            KTR (ULift.up srcs.length)
                                        · rfl
                                        · rfl
                                      · by_cases hlt : i < srcs.length
                                        · have hcid' : cid ≠ i := by
                                            intro h
                                            exact hcid h.symm
                                          have hltT : i < tgts.length := by omega
                                          have hltR : i < rs_diff.length := by omega
                                          have Hx_old : rs_diff[i]? = some x := by
                                            simpa [List.getElem?_append, List.getElem?_set,
                                              hcid, hcid', hltR] using Hx
                                          have Hy_old : srcs[i]? = some y := by
                                            simpa [List.getElem?_append, List.getElem?_set,
                                              hcid, hcid', hlt] using Hy
                                          have Hz_old : tgts[i]? = some z := by
                                            simpa [List.getElem?_append, List.getElem?_set,
                                              hcid, hcid', hltT] using Hz
                                          exact REL i y z x Hy_old Hz_old Hx_old
                                        · have hi : i = srcs.length := by
                                            have hsrcLen :=
                                              (List.getElem?_eq_some_iff.mp Hy).1
                                            simp at hsrcLen
                                            omega
                                          subst i
                                          have Hx_new : r_t21 = x := by
                                            simpa [List.getElem?_append, EQLEN2] using Hx
                                          have Hy_new : bdS args = y := by
                                            simpa [List.getElem?_append] using Hy
                                          have Hz_new : bdT varg = z := by
                                            simpa [List.getElem?_append, EQLEN] using Hz
                                          rw [← Hx_new, ← Hy_new, ← Hz_new]
                                          have Hcanc :=
                                            WFS (fname.funid fn) (some (msk, (fspo, bd))) FIND
                                          rcases Hcanc with ⟨IMG, CALL⟩
                                          have hlookup_omap :
                                              PartialMap.get? (omap_id (SMod.fnsems md))
                                                  (fname.funid fn) =
                                                some (msk, (fspo, bd)) := by
                                            rw [lookup_omap_id, FIND]
                                            rfl
                                          have SCP :=
                                            SMod.well_scoped_fns md (fname.funid fn)
                                              (msk, (fspo, bd)) hlookup_omap
                                          refine thread_rel.thread_rel_spawn
                                            (sp := SMod.sp_from md) (cid := cid)
                                            (src := bdS args) (tgt := bdT varg)
                                            (r_diff := r_t21) (tid := srcs.length)
                                            (itrS := inline_body
                                              (sandboxed_prog
                                                (SMod.to_mod (Γ := Γ) (α := α) (β := β)
                                                  (∅ : specmap «Σ») (SMod.cancel md)))
                                              (SB.sandbox msk
                                                (SModTr.trans (Γ := Γ) (α := α) (β := β)
                                                  (∅ : specmap «Σ») (bd args))))
                                            (fspo := fspo) (varg := args) (arg := varg)
                                            (bd := fun a => inline_body
                                              (sandboxed_prog
                                                (SMod.to_mod_cancel (Γ := Γ) (α := α)
                                                  (β := β) (SMod.sp_from md) md))
                                              (SB.sandbox msk
                                                (SModTr._trans (Γ := Γ) (α := α) (β := β)
                                                  (SMod.sp_from md) (some msk) (bd a))))
                                            ?_ ?_ ?_ ?_ ?_ ?_
                                          · omega
                                          · omega
                                          · have hprogS' :
                                                ModTr.trans_fnsem (SB.sandbox_body
                                                  (inline_fsem
                                                    (SMod.to_mod (Γ := Γ) (α := α)
                                                      (β := β) (∅ : specmap «Σ»)
                                                      (SMod.cancel md))
                                                    (msk,
                                                      SModTr.trans_fnsem (Γ := Γ)
                                                        (α := α) (β := β)
                                                        (∅ : specmap «Σ») (none, bd)))) =
                                                  bdS := by
                                              unfold progS LMod.prog at hprogS
                                              rw [Mod.to_lmod_fnsems] at hprogS
                                              simpa [MInline.inline, Mod.fnsems,
                                                SMod.to_mod, SMod.cancel,
                                                SMod.cancel_fnsem, SMod.fnsem_to_mod,
                                                SMod.fnsems, PartialMap.get?,
                                                Std.ExtTreeMap.getElem?_map, hfn]
                                                using hprogS
                                            rw [← hprogS']
                                            unfold ModTr.trans_fnsem
                                            rw [sandbox_inline_commute
                                              (ms := SMod.to_mod (Γ := Γ) (α := α)
                                                (β := β) (∅ : specmap «Σ»)
                                                (SMod.cancel md))
                                              (msk := msk)
                                              (bd := SModTr.trans_fnsem (Γ := Γ)
                                                (α := α) (β := β) (∅ : specmap «Σ»)
                                                (none, bd))
                                              (arg := args) IMG SCP]
                                            unfold SModTr.trans_fnsem SModTr.HoareFun
                                              SB.sandbox_body
                                            rw [SBRed.tau, MIRed.tau]
                                          · have hprogT' :
                                                ModTr.trans_fnsem (SB.sandbox_body
                                                  (inline_fsem
                                                    (SMod.to_mod_cancel (Γ := Γ)
                                                      (α := α) (β := β)
                                                      (SMod.sp_from md) md)
                                                    (msk,
                                                      SModTr.trans_cancel (Γ := Γ)
                                                        (α := α) (β := β)
                                                        (SMod.sp_from md)
                                                        (msk, (fspo, bd))))) =
                                                  bdT := by
                                              unfold LMod.prog at hprogT
                                              rw [Mod.to_lmod_fnsems] at hprogT
                                              simpa [MInline.inline, Mod.fnsems,
                                                SMod.to_mod_cancel,
                                                SMod.fnsem_to_mod_cancel, SMod.fnsems,
                                                PartialMap.get?,
                                                Std.ExtTreeMap.getElem?_map, hfn]
                                                using hprogT
                                            rw [← hprogT']
                                            unfold ModTr.trans_fnsem
                                            rw [sandbox_inline_commute
                                              (ms := SMod.to_mod_cancel (Γ := Γ)
                                                (α := α) (β := β) (SMod.sp_from md) md)
                                              (msk := msk)
                                              (bd := SModTr.trans_cancel (Γ := Γ)
                                                (α := α) (β := β) (SMod.sp_from md)
                                                (msk, (fspo, bd)))
                                              (arg := varg) IMG SCP]
                                            unfold SModTr.trans_cancel
                                            rw [MIRed_HoareFun_cancel md (SMod.sp_from md)
                                              msk bd fspo varg (fname.funid fn)
                                              FIND IMG]
                                          · refine ⟨PQ.Precond, PQ.Postcond,
                                              PQ.related, ?_⟩
                                            rw [EQLEN]
                                            exact Hr_t21
                                          · exact elim_rel_cancel (Γ := Γ) (α := α)
                                              (β := β) (md := md)
                                              (T := Any.t.{g})
                                              (msk := msk) (itr := bd args) WFS IMG CALL
                                  · have hset :
                                        rs_diff.set cid (cUnit «Σ») = rs_diff := by
                                      have hltR : cid < rs_diff.length :=
                                        (List.getElem?_eq_some_iff.mp x2).1
                                      have hget : rs_diff[cid] = cUnit «Σ» :=
                                        (List.getElem?_eq_some_iff.mp x2).2
                                      simpa [hget] using
                                        (List.set_getElem_self hltR :
                                          rs_diff.set cid rs_diff[cid] = rs_diff)
                                    rw [hset]
                                    rw [show (rs_diff ++ [r_t21]).length =
                                        rs_diff.length + 1 by simp]
                                    have Hpre :
                                        (Own r_t1 ∗ Own r_t2 : iProp «Σ») ⊢
                                          iprop((((ownsList rs_diff ∗ (TIDAUTH cid)) ∗
                                              (YIELDAUTH (rs_diff.length + 1))) ∗
                                            Own r_t2)) := by
                                      iintro H
                                      ihave ⟨H1, H2⟩ := H
                                      ihave Hstatic := Hr_t1 $$ H1
                                      isplitl [Hstatic]
                                      · iexact Hstatic
                                      · iexact H2
                                    have Hframe :
                                        iprop((((ownsList rs_diff ∗ (TIDAUTH cid)) ∗
                                              (YIELDAUTH (rs_diff.length + 1))) ∗
                                            Own r_t2)) ⊢
                                          iprop((((ownsList rs_diff ∗ (TIDAUTH cid)) ∗
                                              (YIELDAUTH (rs_diff.length + 1))) ∗
                                            (|==> (Own r_t21 ∗ Own r_t22)))) := by
                                      iintro H
                                      ihave ⟨Hstatic, H2⟩ := H
                                      isplitl [Hstatic]
                                      · iexact Hstatic
                                      · iapply Hr_t2'
                                        iexact H2
                                    have Hpost :
                                        iprop((((ownsList rs_diff ∗ (TIDAUTH cid)) ∗
                                              (YIELDAUTH (rs_diff.length + 1))) ∗
                                            (Own r_t21 ∗ Own r_t22))) ⊢
                                          iprop(ownsList (rs_diff ++ [r_t21]) ∗ Own r_t3 ∗
                                            (TIDAUTH cid) ∗
                                            (YIELDAUTH (rs_diff.length + 1))) := by
                                      iintro H
                                      ihave ⟨⟨⟨HD, HTA⟩, HYA⟩, ⟨H21, H22⟩⟩ := H
                                      ihave Ht3 := Hr_t22 $$ H22
                                      unfold ownsList
                                      rw [Iris.BI.equiv_iff.mpr
                                        (Iris.BI.BigSepL.bigSepL_snoc
                                          (Φ := fun _ r => Own r))]
                                      isplitl [HD H21]
                                      · isplitl [HD]
                                        · iexact HD
                                        · iexact H21
                                      · isplitl [Ht3]
                                        · iexact Ht3
                                        · isplitl [HTA]
                                          · iexact HTA
                                          · iexact HYA
                                    have Hinner :
                                        (Own r_t1 ∗ Own r_t2 : iProp «Σ») ⊢
                                          iprop(|==> (ownsList (rs_diff ++ [r_t21]) ∗
                                            Own r_t3 ∗ (TIDAUTH cid) ∗
                                            (YIELDAUTH (rs_diff.length + 1)))) :=
                                      Hpre.trans <|
                                        Hframe.trans <|
                                          bupd_frame_left.trans <|
                                            BIUpdate.mono Hpost
                                    exact Hr_t.trans <|
                                      (BIUpdate.mono Hinner).trans
                                        (BIUpdate.trans (P :=
                                          iprop(ownsList (rs_diff ++ [r_t21]) ∗
                                            Own r_t3 ∗ (TIDAUTH cid) ∗
                                            (YIELDAUTH (rs_diff.length + 1)))))
                        · exact smj_lt_mid_top
                        · exact smj_lt_mid_top

end

end CRIS
