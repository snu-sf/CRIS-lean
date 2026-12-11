/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.EliminationStack.StackIANewStack
public import CRIS.Examples.Concurrent.EliminationStack.StackIACommon
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemTactics
public import CRIS.Library.Helping.HelpingFacts
public import CRIS.Library.Helping.HelpingTactics
public import CRIS.Library.Scheduler.SchTactics
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.ProofMode.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Elimination stack concrete-to-abstract `push` proof

Lean port of `concurrent/elimination_stack/StackIAPush.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

attribute [local simp] subevent_call_cris_eq
attribute [local instance_reducible] val_type_sem val_types_sem

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000

noncomputable section

namespace StackIM

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [schGS Γ «Σ» α] [stackGS.{g} Γ.toGRA]

@[rocq_alias StackIM.push_simF]
theorem push_simF (mn : String) (sp : specmap.{g+1} «Σ») :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := StackIM.StackMMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
      (Kt := StackIM.StackIMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
      (Ist := Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn sp)
      (fname.funid (fn_name StackHdr.push.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %STATE %WFS %WFT %fs %Hfs
  have Hsrc :
      PartialMap.get?
          (sandbox_fnsemmap (Mod.fnsems
            (StackIM.StackMMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) mn sp)))
          (fname.funid (fn_name StackHdr.push.{g+1})) =
        some (some (StackIMCommon.stackM_push_body (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) mn)) := by
    simpa [StackIM.StackMMod, StackIM.HelpingOn, StackIM.MemA, StackIM.SchI,
      StackIMCommon.StackMMod, StackIMCommon.HelpingOn, StackIMCommon.MemA,
      StackIMCommon.SchI] using
      StackIMCommon.stackM_fl_src_lookup_push (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp
  rw [Hsrc] at Hfs
  cases Hfs
  iexists (StackIMCommon.stackI_push_body (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)
  isplitl []
  · ipure_intro
    have Htgt :=
      StackIMCommon.stackI_fl_tgt_lookup_push (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp
    simpa [StackIM.StackIMod, StackIM.HelpingDummy, StackIM.MemA, StackIM.SchI,
      StackIMCommon.StackIMod, StackIMCommon.HelpingDummy,
      StackIMCommon.MemA, StackIMCommon.SchI] using Htgt
  · _cStart_fun_body
    rename_i arg
    irename: (Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp STATE) => IST
    unfold StackIMCommon.stackM_push_body StackIMCommon.stackI_push_body
    unfold StackIMCommon.stackM_push_fnsem StackIMCommon.stackI_push_fnsem
    unfold StackIMCommon.stackI_filtered_fnsem
    unfold StackIMCommon.stackI_push_raw_fnsem
    try unfold SB.sandbox_body
    try dsimp only [Prod.fst, Prod.snd]
    try unfold SMod.fnsem_to_mod
    try dsimp only [Prod.fst, Prod.snd]
    try unfold SModTr.trans_fnsem
    try unfold SModTr.HoareFun
    try unfold cfunU
    try unfold CFilter.filter_fnsem
    try dsimp only
    unfold CRIS.StackM.push CRIS.StackI.push
    cStepsS
    cStepsT
    iapply atomic_fun_src
    iintro %N
    iintro %xU
    iintro ASM
    rcases xU.down with ⟨v, γs⟩
    icases ASM as (s) ASM
    icases ASM with ⟨%Harg, Hstack⟩
    subst arg
    icases Hstack as (n) Hstack
    iunfold is_stack in Hstack
    icases Hstack as (stackb) Hstack
    icases Hstack as (stackofs) Hstack
    icases Hstack as (γh) Hstack
    icases Hstack with ⟨%Hs, Hinv⟩
    subst s
    cStepsS
    simp only [Any.upcast_downcast]
    cStepsT
    letI : helpingGS.{g} «Σ» :=
      subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
        (inferInstance : helpingGS.{g} Γ.toGRA)
    letI : concGS «Σ» :=
      crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    have HfindRun :
        PartialMap.get?
            (sandbox_fnsemmap (Mod.fnsems
              (StackIM.StackMMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) mn sp)))
            (fname.funid (Helping.run mn)) =
          some (some (StackIMCommon.helpingOn_run_body (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) mn)) := by
      simpa [StackIM.StackMMod, StackIM.HelpingOn, StackIM.MemA,
        StackIM.SchI, StackIMCommon.StackMMod, StackIMCommon.HelpingOn,
        StackIMCommon.MemA, StackIMCommon.SchI] using
        StackIMCommon.stackM_fl_src_lookup_helping_run (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) mn sp
    letI hRunSpec : COptionNorm
        (PartialMap.get? ((∅ : specmap.{g+1} «Σ»).1)
          (fname.funid (Helping.run mn))) none :=
      ⟨by
        change PartialMap.get?
          (∅ : GMap fname (fspec_rel.{g+1} «Σ»))
          (fname.funid (Helping.run mn)) = none
        exact Iris.Std.lookup_empty⟩
    cStepsS
    _atomicRewriteS (rw [hRunSpec.eq])
    _atomicRewriteS (unfold SModTr.HoareCall)
    _atomicRewriteS (simp only)
    _atomicRewriteS (unfold SModTr.triggerCall)
    _atomicRewriteS
      (unfold itreeS.trigger ITree.trigger
       rw [SBRed.vis])
    _atomicRewriteS
      (simp [msk_scp, msk_true, SB.msk_default, subevent_call_cris_eq,
        SBRed.ret, SRed.ret, itreeS.bind_ret_l])
    _atomicRewriteS (rw [itreeS.bind_vis])
    _atomicRewriteS (simp only [itreeS.bind_ret_l])
    _atomicRewriteS
      (exact (by
        simpa [itreeS.vis, subevent_call_cris_eq] using
          (bind_trigger_vis (E := callE.{g+1})
            (F := crisE.{g+1} «Σ»)
            (callE.Call (Helping.run mn)
              (Any.upcast (T := Option Namespace × SAny.t.{g})
                (some N, stack_help_arg_sany v γs))) _).symm))
    iapply (wsim_helping_run (Γ := Γ) (α := α) (β := β)
      (jobs := CRIS.StackM.jobCode (Γ := Γ) («Σ» := «Σ»))
      (mn := mn) (sp := (∅ : specmap.{g+1} «Σ»))
      (N := some N) (parg := stack_help_arg_sany v γs)
      (k_s := fun _ : Any.t.{g+1} =>
        SB.sandbox (msk_scp CRIS.StackM.scopes msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (Sch.yield_namespace (E := crisE.{g+1} «Σ»)
                («Σ» := «Σ») (α := α) (β := β) (some N) ;;;
              Ret (E := crisE.{g+1} «Σ»)
                (R := Any.t.{g+1} × StackUnitMeta.{g})
                (((Vundef : val.{g+1})↑), (ULift.up () : StackUnitMeta.{g})))))
      (Hfind := HfindRun))
    iintro %req_id
    iintro Tkn
    cStepsS
    iapply wsim_reset
    cCoind CIH g' LEg with (req_id)
    istart
    iintro Hloop
    icases Hloop with ⟨⟨IST, #Hinv⟩, Help⟩
    letI hArgs : COptionNorm
        (pargs [Tptr, Tuntyped] [Vptr (stackb, stackofs), v])
        (some (ULift.up (stackb, stackofs), v)) := ⟨rfl⟩
    aUnfoldT
    unfold CRIS.StackI._push
    rw [hArgs.eq]
    cStepsT
    cHideT
    try simp only [Iris.Std.LawfulSet.union_empty_left]
    iapply (wsim_yield_namespace_ir (Γ := Γ) (α := α) (β := β)
      (τ := τ) N (g := g')
      (msk_s := msk_scp (CRIS.HelpingOn.scopes mn) msk_true)
      (msk_t := CFilter.msk_filter_out (Helping.exports mn)
        (msk_real (msk_scp CRIS.StackI.scopes msk_true)))
      (sp_s := (∅ : specmap.{g+1} «Σ»))
      (sp_t := (∅ : specmap.{g+1} «Σ»)))
    · exact Iris.Std.lookup_empty
    · exact Iris.Std.lookup_empty
    · simp [CFilter.msk_filter_out, msk_real, msk_scp, msk_true,
        subevent_call_cris_eq, SchHdr.yield, fn_name, fnsig]
      rw [bool_decide_eq_true]
      exact StackIMCommon.sch_yield_not_mem_helping_exports mn
    · isplitl [IST]
      · iexact IST
      · iintro IST
        cStepsT
        _atomicRewriteT (rw [SRed.bind])
        _atomicRewriteT (rw [SBRed.bind])
        _atomicRewriteT (rw [itreeS.bind_bind])
        _atomicRewriteT (rw [SRed.bind])
        _atomicRewriteT (rw [SBRed.bind])
        _atomicRewriteT (rw [itreeS.bind_bind])
        _atomicRewriteT (simp only [SRed.ret, SBRed.ret])
        cNormT
        iapply (wsim_yield_namespace_ir (Γ := Γ) (α := α) (β := β)
          (τ := τ) N (g := g')
          (msk_s := msk_scp (CRIS.HelpingOn.scopes mn) msk_true)
          (msk_t := CFilter.msk_filter_out (Helping.exports mn)
            (msk_real (msk_scp CRIS.StackI.scopes msk_true)))
          (sp_s := (∅ : specmap.{g+1} «Σ»))
          (sp_t := (∅ : specmap.{g+1} «Σ»)))
        · exact Iris.Std.lookup_empty
        · exact Iris.Std.lookup_empty
        · simp [CFilter.msk_filter_out, msk_real, msk_scp, msk_true,
            subevent_call_cris_eq, SchHdr.yield, fn_name, fnsig]
          rw [bool_decide_eq_true]
          exact StackIMCommon.sch_yield_not_mem_helping_exports mn
        · isplitl [IST]
          · iexact IST
          · iintro IST
            ihave ISTnested := (IstHelp_nested_equiv
              (IstEq (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) mn) STATE)
              (IstEq
                (StackIM.MemA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    (τ := τ) mn sp ★
                  StackIM.SchI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    (τ := τ) mn)
                STATE) ⊤).mp $$ IST
            iunfold IstHelp in ISTnested
            icases ISTnested with ⟨HE, IST⟩
            have HstackN :
                (↑(stackN N) : CoPset) ⊆ (nclose N : CoPset) := by
              exact nclose_subseteq N "stack"
            have HstackTop :
                (↑(stackN N) : CoPset) ⊆ (⊤ : CoPset) := by
              intro i _
              exact CoPset.mem_full
            ihave Hacc := (hinv_acc (Γ := Γ) («Σ» := «Σ») (τ := τ)
              (α := α) (β := β) (Ew := nclose N) (E := nclose N)
              (F := ⊤) (N := stackN N) (γ := γh)
              (P := syn_stack_inv N γs stackb stackofs)
              HstackN HstackTop (by exact Iris.Std.LawfulSet.subset_refl))
              $$ Hinv HE
            iapply (Iris.ProofMode.elim_modal (io := .out)
              (self := elim_fupd_wsim_simple (Γ := Γ) (α := α) (β := β)
                (fl_s := sandbox_fnsemmap (Mod.fnsems
                  (StackIM.StackMMod (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) mn sp)))
                (fl_t := sandbox_fnsemmap (Mod.fnsems
                  (StackIM.StackIMod (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) mn sp)))
                (Ist := Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mn sp STATE)
                (R_s := Any.t.{g+1} × StackUnitMeta.{g})
                (R_t := Any.t.{g+1}) (g := g') (RR := _) (ps := true)
                (pt := true) (Ew := nclose N) (Ew' := nclose N)
                (E0 := nclose N)
                (E1 := (nclose N : CoPset) \ (↑(stackN N) : CoPset))
                (n := n + 1) (P := _) (p := false) (i_s := _) (i_t := _))
              (by exact Iris.Std.LawfulSet.subset_refl))
            isplitl [Hacc]
            · iexact Hacc
            · iintro Hopened
              iunfold BI.intuitionisticallyIf in Hopened
              ieval (simp only [Bool.false_eq_true, ↓reduceIte]) in Hopened
              icases Hopened with ⟨Hstack, HEdiff, Hclose⟩
              letI : memGS «Σ» :=
                subHG_memGS (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : memGS Γ.toGRA)
              letI : stackG.{g} «Σ» :=
                subHG_stackG (Γ := Γ) («Σ» := «Σ»)
                  (inferInstance : stackG.{g} Γ.toGRA)
              ihave HstackInv := (sl_red (β := β)
                (syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) (n := n) N γs stackb stackofs)
                (stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) n N γs stackb stackofs)).mp $$ Hstack
              iunfold stack_inv in HstackInv
              icases HstackInv as (stack_rep) HstackInv
              icases HstackInv as (offer_rep) HstackInv
              icases HstackInv as (l) HstackInv
              icases HstackInv with ⟨Hs, «H↦», Hlist, Hoffer⟩
              letI hLoadSpec : COptionNorm
                  (PartialMap.get?
                    (∅ : specmap.{g+1} «Σ»).1
                    (fname.funid (fn_name MemHdr.load.{g+1}))) none :=
                ⟨Iris.Std.lookup_empty⟩
              letI cMaskPassLoad :
                  CMaskPass
                    (CFilter.msk_filter_out (Helping.exports mn)
                      (msk_real (msk_scp CRIS.StackI.scopes msk_true)))
                    (subevent (E := callE.{g+1})
                      (F := crisE.{g+1} «Σ») Any.t.{g+1}
                      (callE.Call (fn_name MemHdr.load.{g+1})
                        ((([Vptr (stackb, stackofs)] : List val.{g+1})↑) :
                          Any.t.{g+1}))) :=
                { eq := by
                    simp [CFilter.msk_filter_out, msk_real, msk_scp,
                      msk_true, MemHdr.load, fn_name, fnsig]
                    rw [bool_decide_eq_true]
                    exact StackIMCommon.mem_load_not_mem_helping_exports mn }
              cStepsT
              replace_t
              · exact CProgNormT.eq
              · have hMemCall
                    (k : Any.t.{g+1} →
                      itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
                    msim_call_tgt (fn_name MemHdr.load.{g+1})
                        ((([Vptr (stackb, stackofs)] : List val.{g+1})↑) :
                          Any.t.{g+1}) k =
                      (x <- MemTactics.mem_call («Σ» := «Σ»)
                          MemHdr.load.{g+1} [Vptr (stackb, stackofs)] ;;
                        k x) := by
                  rfl
                rw [hMemCall]
                iapply (MemTactics.wsim_mem_load_memA (Γ := Γ)
                  («Σ» := «Σ») (α := α) (β := β) (τ := τ) (sp := sp)
                  (b := stackb) (ofs := stackofs) (q := (1 : Qp))
                  (v := stack_rep) (E1 := nclose N)
                  (E2 := (nclose N : CoPset) \
                    (↑(stackN N) : CoPset)) (grel := g')) $$ %?_ «H↦»
                · exact StackIMCommon.stackI_fl_tgt_lookup_mem_load
                    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                    mn sp
                · iintro «H↦»
                  ihave HlistRep :=
                    (StackIMCommon.list_inv_rep_comparable (Γ := Γ)
                      («Σ» := «Σ») l stack_rep) $$ Hlist
                  icases HlistRep with ⟨Hlist, %HstackRepComparable⟩
                  ihave HlistParts := (list_inv_comparable (Γ := Γ)
                    («Σ» := «Σ») l stack_rep) $$ Hlist
                  icases HlistParts with ⟨Hlist, Hval, #Hcomp⟩
                  ihave HstackClose : stack_inv (Γ := Γ) («Σ» := «Σ»)
                      (α := α) (β := β) (τ := τ) n N γs stackb stackofs $$
                      [Hs «H↦» Hlist Hoffer]
                  · iunfold stack_inv
                    iexists stack_rep
                    iexists offer_rep
                    iexists l
                    isplitl [Hs]
                    · iexact Hs
                    · isplitl [«H↦»]
                      · iexact «H↦»
                      · isplitl [Hlist]
                        · iexact Hlist
                        · iexact Hoffer
                  ihave Hstack := (sl_red (β := β)
                    (syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) (τ := τ) (n := n) N γs stackb stackofs)
                    (stack_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                      (β := β) (τ := τ) n N γs stackb stackofs)).mpr $$
                    HstackClose
                  ihave Hclose1 := BI.and_elim_l $$ Hclose
                  ihave HE := Hclose1 $$ Hstack HEdiff
                  iapply (Iris.ProofMode.elim_modal (io := .out)
                    (self := elim_fupd_wsim_simple (Γ := Γ) (α := α)
                      (β := β)
                      (fl_s := sandbox_fnsemmap (Mod.fnsems
                        (StackIM.StackMMod (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) (τ := τ) mn sp)))
                      (fl_t := sandbox_fnsemmap (Mod.fnsems
                        (StackIM.StackIMod (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) (τ := τ) mn sp)))
                      (Ist := Ist (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) (τ := τ) mn sp STATE)
                      (R_s := Any.t.{g+1} × StackUnitMeta.{g})
                      (R_t := Any.t.{g+1}) (g := g') (RR := _)
                      (ps := true) (pt := true) (Ew := nclose N)
                      (Ew' := nclose N)
                      (E0 := (nclose N : CoPset) \
                        (↑(stackN N) : CoPset)) (E1 := nclose N)
                      (n := n + 1)
                      (P := hinv_ownE (hhelp := inferInstance) ⊤)
                      (p := false) (i_s := _) (i_t := _))
                    (by exact Iris.Std.LawfulSet.subset_refl))
                  isplitl [HE]
                  · iexact HE
                  · iintro HE
                    iunfold BI.intuitionisticallyIf in HE
                    ieval (simp only [Bool.false_eq_true, ↓reduceIte]) in HE
                    ihave ISTnested : IstHelp (hhelp := inferInstance)
                        iprop(IstEq
                            (StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α)
                              (β := β) (τ := τ) mn) STATE ∗
                          IstEq
                            (StackIM.MemA (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ) mn sp ★
                              StackIM.SchI (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ) mn)
                            STATE) ⊤ $$ [HE IST]
                    · iunfold IstHelp
                      isplitl [HE]
                      · iexact HE
                      · iexact IST
                    ihave IST := (IstHelp_nested_equiv
                      (IstEq (StackHelpM (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ) mn) STATE)
                      (IstEq
                        (StackIM.MemA (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) mn sp ★
                          StackIM.SchI (Γ := Γ) («Σ» := «Σ»)
                        (α := α) (β := β) (τ := τ) mn)
                        STATE) ⊤).mpr $$ ISTnested
                    cStepsT
                    iapply (wsim_yield_namespace_ir (Γ := Γ) (α := α)
                      (β := β) (τ := τ) N (g := g')
                      (msk_s := msk_scp (CRIS.HelpingOn.scopes mn) msk_true)
                      (msk_t := CFilter.msk_filter_out (Helping.exports mn)
                        (msk_real (msk_scp CRIS.StackI.scopes msk_true)))
                      (sp_s := (∅ : specmap.{g+1} «Σ»))
                      (sp_t := (∅ : specmap.{g+1} «Σ»)))
                    · exact Iris.Std.lookup_empty
                    · exact Iris.Std.lookup_empty
                    · simp [CFilter.msk_filter_out, msk_real, msk_scp,
                        msk_true, SchHdr.yield, fn_name, fnsig]
                      rw [bool_decide_eq_true]
                      exact StackIMCommon.sch_yield_not_mem_helping_exports mn
                    · isplitl [IST]
                      · iexact IST
                      · iintro IST
                        cStepsT
                        letI hAllocSpec : COptionNorm
                            (PartialMap.get?
                              (∅ : specmap.{g+1} «Σ»).1
                              (fname.funid
                                (fn_name MemHdr.alloc.{g+1}))) none :=
                          ⟨Iris.Std.lookup_empty⟩
                        letI cMaskPassAlloc :
                            CMaskPass
                              (CFilter.msk_filter_out (Helping.exports mn)
                                (msk_real
                                  (msk_scp CRIS.StackI.scopes msk_true)))
                              (subevent (E := callE.{g+1})
                                (F := crisE.{g+1} «Σ») Any.t.{g+1}
                                (callE.Call
                                  (fn_name MemHdr.alloc.{g+1})
                                  ((([Vint 2] : List val.{g+1})↑) :
                                    Any.t.{g+1}))) :=
                          { eq := by
                              simp [CFilter.msk_filter_out, msk_real,
                                msk_scp, msk_true, MemHdr.alloc, fn_name,
                                fnsig]
                              rw [bool_decide_eq_true]
                              exact
                                StackIMCommon.mem_alloc_not_mem_helping_exports
                                  mn }
                        replace_t
                        · exact CProgNormT.eq
                        · have hMemAllocCall
                              (k : Any.t.{g+1} →
                                itree (crisE.{g+1} «Σ») Any.t.{g+1}) :
                              msim_call_tgt
                                  (fn_name MemHdr.alloc.{g+1})
                                  ((([Vint 2] : List val.{g+1})↑) :
                                    Any.t.{g+1}) k =
                                (x <- MemTactics.mem_call («Σ» := «Σ»)
                                    MemHdr.alloc.{g+1} [Vint 2] ;;
                                  k x) := by
                            rfl
                          rw [hMemAllocCall]
                          iapply (MemTactics.wsim_mem_alloc (Γ := Γ)
                            («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                            (sp := sp) (sz := 2)
                            (msk := CRIS.MemA.mask («Σ» := «Σ»)))
                          · exact
                              StackIMCommon.stackI_fl_tgt_lookup_mem_alloc
                                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                                (τ := τ) mn sp
                          · exact
                              StackIMCommon.stack_memA_mask_img («Σ» := «Σ»)
                          · exact StackIMCommon.mem_alloc_two_size
                          · iintro %blkhead
                            iintro Hpts
                            ihave Hcells : iprop(
                                mem_points_to_singleton («Σ» := «Σ»)
                                    (blkhead, 0) (DFrac.own (1 : Qp))
                                    Vundef ∗
                                  mem_points_to_singleton («Σ» := «Σ»)
                                    (blkhead, 1) (DFrac.own (1 : Qp))
                                    Vundef) $$ [Hpts]
                            · iapply (StackIMCommon.mem_points_to_two_of_list
                                («Σ» := «Σ») blkhead)
                              isimp only [show Int.toNat (2 : Int) = 2 by rfl,
                                List.replicate_succ, List.replicate_zero] at Hpts
                              iexact Hpts
                            icases Hcells with ⟨«↦head», «↦offer»⟩
                            cStepsT
                            iapply (wsim_yield_namespace_ir (Γ := Γ)
                              (α := α) (β := β) (τ := τ) N (g := g')
                              (msk_s := msk_scp
                                (CRIS.HelpingOn.scopes mn) msk_true)
                              (msk_t := CFilter.msk_filter_out
                                (Helping.exports mn)
                                (msk_real
                                  (msk_scp CRIS.StackI.scopes msk_true)))
                              (sp_s := (∅ : specmap.{g+1} «Σ»))
                              (sp_t := (∅ : specmap.{g+1} «Σ»)))
                            · exact Iris.Std.lookup_empty
                            · exact Iris.Std.lookup_empty
                            · simp [CFilter.msk_filter_out, msk_real,
                                msk_scp, msk_true, SchHdr.yield, fn_name,
                                fnsig]
                              rw [bool_decide_eq_true]
                              exact
                                StackIMCommon.sch_yield_not_mem_helping_exports
                                  mn
                            · isplitl [IST]
                              · iexact IST
                              · iintro IST
                                letI hHeadNewPtr : COptionNorm
                                    (pargs [Tptr]
                                      [Vptr (blkhead, (0 : Int))])
                                    (some (ULift.up
                                      (blkhead, (0 : Int)))) := ⟨rfl⟩
                                _atomicRewriteT (rw [hHeadNewPtr.eq])
                                cStepsT
                                _atomicRewriteT (rw [SRed.bind])
                                _atomicRewriteT (rw [SBRed.bind])
                                _atomicRewriteT (rw [itreeS.bind_bind])
                                cNormT
                                iapply (wsim_yield_namespace_ir (Γ := Γ)
                                  (α := α) (β := β) (τ := τ) N (g := g')
                                  (msk_s := msk_scp
                                    (CRIS.HelpingOn.scopes mn) msk_true)
                                  (msk_t := CFilter.msk_filter_out
                                    (Helping.exports mn)
                                    (msk_real
                                      (msk_scp CRIS.StackI.scopes msk_true)))
                                  (sp_s := (∅ : specmap.{g+1} «Σ»))
                                  (sp_t := (∅ : specmap.{g+1} «Σ»)))
                                · exact Iris.Std.lookup_empty
                                · exact Iris.Std.lookup_empty
                                · simp [CFilter.msk_filter_out, msk_real,
                                    msk_scp, msk_true, SchHdr.yield, fn_name,
                                    fnsig]
                                  rw [bool_decide_eq_true]
                                  exact
                                    StackIMCommon.sch_yield_not_mem_helping_exports
                                      mn
                                · isplitl [IST]
                                  · iexact IST
                                  · iintro IST
                                    cStepsT
                                    letI hStoreSpec : COptionNorm
                                        (PartialMap.get?
                                          (∅ : specmap.{g+1} «Σ»).1
                                          (fname.funid
                                            (fn_name MemHdr.store.{g+1})))
                                        none := ⟨Iris.Std.lookup_empty⟩
                                    letI cMaskPassStoreHead :
                                        CMaskPass
                                          (CFilter.msk_filter_out
                                            (Helping.exports mn)
                                            (msk_real
                                              (msk_scp CRIS.StackI.scopes
                                                msk_true)))
                                          (subevent (E := callE.{g+1})
                                            (F := crisE.{g+1} «Σ»)
                                            Any.t.{g+1}
                                            (callE.Call
                                              (fn_name MemHdr.store.{g+1})
                                              ((([Vptr (blkhead, 0), v] :
                                                  List val.{g+1})↑) :
                                                Any.t.{g+1}))) :=
                                      { eq := by
                                          simp [CFilter.msk_filter_out,
                                            msk_real, msk_scp, msk_true,
                                            MemHdr.store, fn_name, fnsig]
                                          rw [bool_decide_eq_true]
                                          exact
                                            StackIMCommon.mem_store_not_mem_helping_exports
                                              mn }
                                    replace_t
                                    · exact CProgNormT.eq
                                    · have hMemStoreCall
                                          (k : Any.t.{g+1} →
                                            itree (crisE.{g+1} «Σ»)
                                              Any.t.{g+1}) :
                                          msim_call_tgt
                                              (fn_name MemHdr.store.{g+1})
                                              ((([Vptr (blkhead, 0), v] :
                                                  List val.{g+1})↑) :
                                                Any.t.{g+1}) k =
                                            (x <- MemTactics.mem_call
                                                («Σ» := «Σ»)
                                                MemHdr.store.{g+1}
                                                [Vptr (blkhead, 0), v] ;;
                                              k x) := by
                                        rfl
                                      rw [hMemStoreCall]
                                      iapply (MemTactics.wsim_mem_store
                                        (Γ := Γ) («Σ» := «Σ») (α := α)
                                        (β := β) (τ := τ)
                                        (fl_s := sandbox_fnsemmap (Mod.fnsems
                                          (StackIM.StackMMod (Γ := Γ)
                                            («Σ» := «Σ») (α := α) (β := β)
                                            (τ := τ) mn sp)))
                                        (fl_t := sandbox_fnsemmap (Mod.fnsems
                                          (StackIM.StackIMod (Γ := Γ)
                                            («Σ» := «Σ») (α := α) (β := β)
                                            (τ := τ) mn sp)))
                                        (Ist := Ist (Γ := Γ) («Σ» := «Σ»)
                                          (α := α) (β := β) (τ := τ) mn sp
                                          STATE)
                                        (RR := _) (ps := true) (pt := true)
                                        (sp := sp) (k_s := _) (k_t := _)
                                        (b := blkhead) (ofs := 0) (v := v)
                                        (v' := Vundef) (E1 := nclose N)
                                        (E2 := nclose N) (grel := g')
                                        (msk := CRIS.MemA.mask («Σ» := «Σ»))
                                        (StackIMCommon.stackI_fl_tgt_lookup_mem_store
                                          (Γ := Γ) («Σ» := «Σ») (α := α)
                                          (β := β) (τ := τ) mn sp)
                                        (StackIMCommon.stack_memA_mask_img
                                          («Σ» := «Σ»))) $$ «↦head» [-]
                                      iintro «↦head»
                                      cStepsT
                                      iapply (wsim_yield_namespace_ir
                                        (Γ := Γ) (α := α) (β := β)
                                        (τ := τ) N (g := g')
                                        (msk_s := msk_scp
                                          (CRIS.HelpingOn.scopes mn)
                                          msk_true)
                                        (msk_t := CFilter.msk_filter_out
                                          (Helping.exports mn)
                                          (msk_real (msk_scp
                                            CRIS.StackI.scopes msk_true)))
                                        (sp_s :=
                                          (∅ : specmap.{g+1} «Σ»))
                                        (sp_t :=
                                          (∅ : specmap.{g+1} «Σ»)))
                                      · exact Iris.Std.lookup_empty
                                      · exact Iris.Std.lookup_empty
                                      · simp [CFilter.msk_filter_out,
                                          msk_real, msk_scp, msk_true,
                                          SchHdr.yield, fn_name, fnsig]
                                        rw [bool_decide_eq_true]
                                        exact
                                          StackIMCommon.sch_yield_not_mem_helping_exports
                                            mn
                                      · isplitl [IST]
                                        · iexact IST
                                        · iintro IST
                                          cStepsT
                                          letI cMaskPassStoreLink :
                                              CMaskPass
                                                (CFilter.msk_filter_out
                                                  (Helping.exports mn)
                                                  (msk_real (msk_scp
                                                    CRIS.StackI.scopes
                                                    msk_true)))
                                                (subevent
                                                  (E := callE.{g+1})
                                                  (F := crisE.{g+1} «Σ»)
                                                  Any.t.{g+1}
                                                  (callE.Call
                                                    (fn_name
                                                      MemHdr.store.{g+1})
                                                    ((([Vptr (blkhead, 1),
                                                          stack_rep] :
                                                        List val.{g+1})↑) :
                                                      Any.t.{g+1}))) :=
                                            { eq := by
                                                simp
                                                  [CFilter.msk_filter_out,
                                                    msk_real, msk_scp,
                                                    msk_true, MemHdr.store,
                                                    fn_name, fnsig]
                                                rw [bool_decide_eq_true]
                                                exact
                                                  StackIMCommon.mem_store_not_mem_helping_exports
                                                    mn }
                                          replace_t
                                          · exact CProgNormT.eq
                                          · have hMemStoreLinkCall
                                                (k : Any.t.{g+1} →
                                                  itree
                                                    (crisE.{g+1} «Σ»)
                                                    Any.t.{g+1}) :
                                                msim_call_tgt
                                                    (fn_name
                                                      MemHdr.store.{g+1})
                                                    ((([Vptr (blkhead, 1),
                                                          stack_rep] :
                                                        List val.{g+1})↑) :
                                                      Any.t.{g+1}) k =
                                                  (x <-
                                                      MemTactics.mem_call
                                                        («Σ» := «Σ»)
                                                        MemHdr.store.{g+1}
                                                        [Vptr (blkhead, 1),
                                                          stack_rep] ;;
                                                    k x) := by
                                              rfl
                                            rw [hMemStoreLinkCall]
                                            iapply
                                              (MemTactics.wsim_mem_store
                                                (Γ := Γ) («Σ» := «Σ»)
                                                (α := α) (β := β) (τ := τ)
                                                (fl_s := sandbox_fnsemmap
                                                  (Mod.fnsems
                                                    (StackIM.StackMMod
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      (α := α) (β := β)
                                                      (τ := τ) mn sp)))
                                                (fl_t := sandbox_fnsemmap
                                                  (Mod.fnsems
                                                    (StackIM.StackIMod
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      (α := α) (β := β)
                                                      (τ := τ) mn sp)))
                                                (Ist := Ist (Γ := Γ)
                                                  («Σ» := «Σ») (α := α)
                                                  (β := β) (τ := τ) mn sp
                                                  STATE)
                                                (RR := _) (ps := true)
                                                (pt := true) (sp := sp)
                                                (k_s := _) (k_t := _)
                                                (b := blkhead) (ofs := 1)
                                                (v := stack_rep)
                                                (v' := Vundef)
                                                (E1 := nclose N)
                                                (E2 := nclose N)
                                                (grel := g')
                                                (msk := CRIS.MemA.mask
                                                  («Σ» := «Σ»))
                                                (StackIMCommon.stackI_fl_tgt_lookup_mem_store
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β)
                                                  (τ := τ) mn sp)
                                                (StackIMCommon.stack_memA_mask_img
                                                  («Σ» := «Σ»))) $$
                                                «↦offer» [-]
                                            iintro «↦offer»
                                            cStepsT
                                            iapply
                                              (wsim_yield_namespace_ir
                                                (Γ := Γ) (α := α)
                                                (β := β) (τ := τ) N
                                                (g := g')
                                                (msk_s := msk_scp
                                                  (CRIS.HelpingOn.scopes mn)
                                                  msk_true)
                                                (msk_t :=
                                                  CFilter.msk_filter_out
                                                    (Helping.exports mn)
                                                    (msk_real (msk_scp
                                                      CRIS.StackI.scopes
                                                      msk_true)))
                                                (sp_s :=
                                                  (∅ : specmap.{g+1} «Σ»))
                                                (sp_t :=
                                                  (∅ : specmap.{g+1} «Σ»)))
                                            · exact Iris.Std.lookup_empty
                                            · exact Iris.Std.lookup_empty
                                            · simp
                                                [CFilter.msk_filter_out,
                                                  msk_real, msk_scp,
                                                  msk_true, SchHdr.yield,
                                                  fn_name, fnsig]
                                              rw [bool_decide_eq_true]
                                              exact
                                                StackIMCommon.sch_yield_not_mem_helping_exports
                                                  mn
                                            · isplitl [IST]
                                              · iexact IST
                                              · iintro IST
                                                cStepsT
                                                ihave ISTnested :=
                                                  (IstHelp_nested_equiv
                                                    (IstEq
                                                      (StackHelpM (Γ := Γ)
                                                        («Σ» := «Σ»)
                                                        (α := α) (β := β)
                                                        (τ := τ) mn)
                                                      STATE)
                                                    (IstEq
                                                      (StackIM.MemA
                                                          (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ) mn sp ★
                                                        StackIM.SchI
                                                          (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ) mn)
                                                      STATE) ⊤).mp $$ IST
                                                iunfold IstHelp in ISTnested
                                                icases ISTnested with
                                                  ⟨HE, IST⟩
                                                ihave Hacc :=
                                                  (hinv_acc (Γ := Γ)
                                                    («Σ» := «Σ») (τ := τ)
                                                    (α := α) (β := β)
                                                    (Ew := nclose N)
                                                    (E := nclose N) (F := ⊤)
                                                    (N := stackN N) (γ := γh)
                                                    (P := syn_stack_inv N γs
                                                      stackb stackofs)
                                                    HstackN HstackTop
                                                    (by exact
                                                      Iris.Std.LawfulSet.subset_refl))
                                                    $$ Hinv HE
                                                iapply
                                                  (Iris.ProofMode.elim_modal (io := .out)
                                                    (self :=
                                                      elim_fupd_wsim_simple
                                                        (Γ := Γ) (α := α)
                                                        (β := β)
                                                        (fl_s :=
                                                          sandbox_fnsemmap
                                                            (Mod.fnsems
                                                              (StackIM.StackMMod
                                                                (Γ := Γ)
                                                                («Σ» := «Σ»)
                                                                (α := α)
                                                                (β := β)
                                                                (τ := τ) mn
                                                                sp)))
                                                        (fl_t :=
                                                          sandbox_fnsemmap
                                                            (Mod.fnsems
                                                              (StackIM.StackIMod
                                                                (Γ := Γ)
                                                                («Σ» := «Σ»)
                                                                (α := α)
                                                                (β := β)
                                                                (τ := τ) mn
                                                                sp)))
                                                        (Ist := Ist (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ) mn sp STATE)
                                                        (R_s :=
                                                          Any.t.{g+1} ×
                                                            StackUnitMeta.{g})
                                                        (R_t := Any.t.{g+1})
                                                        (g := g') (RR := _)
                                                        (ps := true)
                                                        (pt := true)
                                                        (Ew := nclose N)
                                                        (Ew' := nclose N)
                                                        (E0 := nclose N)
                                                        (E1 :=
                                                          (nclose N : CoPset) \
                                                            (↑(stackN N) :
                                                              CoPset))
                                                        (n := n + 1)
                                                        (P := _) (p := false)
                                                        (i_s := _)
                                                        (i_t := _))
                                                    (by exact
                                                      Iris.Std.LawfulSet.subset_refl))
                                                isplitl [Hacc]
                                                · iexact Hacc
                                                · iintro Hopened
                                                  iunfold
                                                    BI.intuitionisticallyIf
                                                    in Hopened
                                                  ieval
                                                    (simp only
                                                      [Bool.false_eq_true,
                                                        ↓reduceIte])
                                                    in Hopened
                                                  icases Hopened with
                                                    ⟨Hstack, HEdiff, Hclose⟩
                                                  ihave HstackInv :=
                                                    (sl_red (β := β)
                                                      (syn_stack_inv
                                                        (Γ := Γ)
                                                        («Σ» := «Σ»)
                                                        (α := α) (β := β)
                                                        (τ := τ) (n := n) N
                                                        γs stackb stackofs)
                                                      (stack_inv (Γ := Γ)
                                                        («Σ» := «Σ»)
                                                        (α := α) (β := β)
                                                        (τ := τ) n N γs
                                                        stackb stackofs)).mp
                                                      $$ Hstack
                                                  iunfold stack_inv
                                                    in HstackInv
                                                  icases HstackInv as
                                                    (stack_rep1) HstackInv
                                                  icases HstackInv as
                                                    (offer_rep1) HstackInv
                                                  icases HstackInv as
                                                    (l1) HstackInv
                                                  icases HstackInv with
                                                    ⟨Hs, «H↦», Hlist,
                                                      Hoffer⟩
                                                  ihave HlistParts :=
                                                    (list_inv_comparable
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      l1 stack_rep1) $$ Hlist
                                                  icases HlistParts with
                                                    ⟨Hlist, Hval2, #_Hcomp2⟩
                                                  ihave Hsucc :=
                                                    (StackIMCommon.list_inv_compare_preserve
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      stack_rep
                                                      HstackRepComparable l1
                                                      stack_rep1) $$ Hlist
                                                  iclear Hcomp
                                                  icases Hsucc with
                                                    ⟨Hlist, Hsucc⟩
                                                  ihave HlistRep1 :=
                                                    (StackIMCommon.list_inv_rep_comparable
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      l1 stack_rep1) $$ Hlist
                                                  icases HlistRep1 with
                                                    ⟨Hlist,
                                                      %HstackRep1Comparable⟩
                                                  icases Hsucc as
                                                    (succ) %Hcomp
                                                  ihave Hcmp : iprop(
                                                      (∃ q : Qp,
                                                        ∃ vv : val.{g+1},
                                                          MemA.val_r
                                                            («Σ» := «Σ»)
                                                            stack_rep q vv) ∗
                                                      (∃ q : Qp,
                                                        ∃ vv : val.{g+1},
                                                          MemA.val_r
                                                            («Σ» := «Σ»)
                                                            stack_rep1 q vv))
                                                      $$ [Hval Hval2]
                                                  · isplitl [Hval]
                                                    · iexact Hval
                                                    · iexact Hval2
                                                  letI hCasSpec : COptionNorm
                                                      (PartialMap.get?
                                                        (∅ :
                                                          specmap.{g+1} «Σ»).1
                                                        (fname.funid
                                                          (fn_name
                                                            MemHdr.cas.{g+1})))
                                                      none :=
                                                    ⟨Iris.Std.lookup_empty⟩
                                                  letI cMaskPassCas :
                                                      CMaskPass
                                                        (CFilter.msk_filter_out
                                                          (Helping.exports mn)
                                                          (msk_real (msk_scp
                                                            CRIS.StackI.scopes
                                                            msk_true)))
                                                        (subevent
                                                          (E := callE.{g+1})
                                                          (F :=
                                                            crisE.{g+1} «Σ»)
                                                          Any.t.{g+1}
                                                          (callE.Call
                                                            (fn_name
                                                              MemHdr.cas.{g+1})
                                                            ((([Vptr
                                                                  (stackb,
                                                                    stackofs),
                                                                stack_rep,
                                                                Vptr (blkhead,
                                                                  0)] :
                                                              List val.{g+1})↑) :
                                                              Any.t.{g+1}))) :=
                                                    { eq := by
                                                        simp
                                                          [CFilter.msk_filter_out,
                                                            msk_real,
                                                            msk_scp, msk_true,
                                                            MemHdr.cas,
                                                            fn_name, fnsig]
                                                        rw [bool_decide_eq_true]
                                                        exact
                                                          StackIMCommon.mem_cas_not_mem_helping_exports
                                                            mn }
                                                  replace_t
                                                  · exact CProgNormT.eq
                                                  · have hMemCasCall
                                                        (k : Any.t.{g+1} →
                                                          itree
                                                            (crisE.{g+1} «Σ»)
                                                            Any.t.{g+1}) :
                                                        msim_call_tgt
                                                            (fn_name
                                                              MemHdr.cas.{g+1})
                                                            ((([Vptr
                                                                  (stackb,
                                                                    stackofs),
                                                                stack_rep,
                                                                Vptr (blkhead,
                                                                  0)] :
                                                              List val.{g+1})↑) :
                                                              Any.t.{g+1}) k =
                                                          (x <-
                                                              MemTactics.mem_call
                                                                («Σ» := «Σ»)
                                                                MemHdr.cas.{g+1}
                                                                [Vptr
                                                                    (stackb,
                                                                      stackofs),
                                                                  stack_rep,
                                                                  Vptr
                                                                    (blkhead,
                                                                      0)] ;;
                                                            k x) := by
                                                      rfl
                                                    rw [hMemCasCall]
                                                    iapply
                                                      (MemTactics.wsim_mem_cas
                                                        (Γ := Γ) («Σ» := «Σ»)
                                                        (α := α) (β := β)
                                                        (τ := τ)
                                                        (fl_s :=
                                                          sandbox_fnsemmap
                                                            (Mod.fnsems
                                                              (StackIM.StackMMod
                                                                (Γ := Γ)
                                                                («Σ» := «Σ»)
                                                                (α := α)
                                                                (β := β)
                                                                (τ := τ) mn
                                                                sp)))
                                                        (fl_t :=
                                                          sandbox_fnsemmap
                                                            (Mod.fnsems
                                                              (StackIM.StackIMod
                                                                (Γ := Γ)
                                                                («Σ» := «Σ»)
                                                                (α := α)
                                                                (β := β)
                                                                (τ := τ) mn
                                                                sp)))
                                                        (Ist := Ist (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ) mn sp STATE)
                                                        (RR := _) (ps := true)
                                                        (pt := true)
                                                        (sp := sp)
                                                        (b := stackb)
                                                        (ofs := stackofs)
                                                        (v := stack_rep1)
                                                        (v_old := stack_rep)
                                                        (v_new :=
                                                          Vptr (blkhead, 0))
                                                        (succ := succ)
                                                        (E := iprop(
                                                          (∃ q : Qp,
                                                            ∃ vv : val.{g+1},
                                                              MemA.val_r
                                                                («Σ» := «Σ»)
                                                                stack_rep q
                                                                vv) ∗
                                                          (∃ q : Qp,
                                                            ∃ vv : val.{g+1},
                                                              MemA.val_r
                                                                («Σ» := «Σ»)
                                                                stack_rep1 q
                                                                vv)))
                                                        (k_s := _)
                                                        (k_t := _)
                                                        (E1 := nclose N)
                                                        (E2 :=
                                                          (nclose N :
                                                              CoPset) \
                                                            (↑(stackN N) :
                                                              CoPset))
                                                        (grel := g')
                                                        (msk :=
                                                          CRIS.MemA.mask
                                                            («Σ» := «Σ»))
                                                        (StackIMCommon.stackI_fl_tgt_lookup_mem_cas
                                                          (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ) mn sp)
                                                        (StackIMCommon.stack_memA_mask_img
                                                          («Σ» := «Σ»))
                                                        Hcomp) $$ «H↦» Hcmp
                                                    · iintro Hcmp
                                                      iintro !>
                                                      icases Hcmp with
                                                        ⟨Hval, Hval2⟩
                                                      icases Hval2 as
                                                        (q0) Hval2
                                                      icases Hval2 as
                                                        (v0) Hval2
                                                      icases Hval as
                                                        (q1) Hval
                                                      icases Hval as
                                                        (v1) Hval
                                                      iexists q0
                                                      iexists q1
                                                      iexists v0
                                                      iexists v1
                                                      isplitl [Hval2]
                                                      · iexact Hval2
                                                      · isplitl [Hval]
                                                        · iexact Hval
                                                        · iintro Hcmp
                                                          iintro !>
                                                          icases Hcmp with
                                                            ⟨Hval2, Hval⟩
                                                          isplitl [Hval]
                                                          · iexists q1
                                                            iexists v1
                                                            iexact Hval
                                                          · iexists q0
                                                            iexists v0
                                                            iexact Hval2
                                                    · iintro «H↦»
                                                      iintro Hcmp
                                                      icases Hcmp with
                                                        ⟨Hval, Hval2⟩
                                                      cStepsT
                                                      cHideT
                                                      by_cases Hsucc :
                                                          succ = 1
                                                      · subst succ
                                                        ieval (simp) in «H↦»
                                                        clear CIH
                                                        iapply
                                                          (wsim_mono_knowledge
                                                            (Γ := Γ)
                                                            («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (fl_s :=
                                                              sandbox_fnsemmap
                                                                (Mod.fnsems
                                                                  (StackIM.StackMMod
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α)
                                                                    (β := β)
                                                                    (τ := τ) mn
                                                                    sp)))
                                                            (fl_t :=
                                                              sandbox_fnsemmap
                                                                (Mod.fnsems
                                                                  (StackIM.StackIMod
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α)
                                                                    (β := β)
                                                                    (τ := τ) mn
                                                                    sp)))
                                                            (Ist :=
                                                              Ist (Γ := Γ)
                                                                («Σ» := «Σ»)
                                                                (α := α)
                                                                (β := β)
                                                                (τ := τ) mn
                                                                sp STATE)
                                                            (Ep :=
                                                              (nclose N,
                                                                (nclose N :
                                                                  CoPset) \
                                                                  (↑(stackN N) :
                                                                    CoPset)))
                                                            (g := g')
                                                            (g0 :=
                                                              ibot
                                                                («Σ» := «Σ»))
                                                            (RR := _)
                                                            (ps := true)
                                                            (pt := true)
                                                            (i_s := _)
                                                            (i_t := _))
                                                        · intro Rs Rt RR ps pt src tgt
                                                          iintro H
                                                          imodintro
                                                          iapply
                                                            (LEg Rs Rt RR ps pt
                                                              src tgt)
                                                          iexact H
                                                        · sYieldS
                                                          prependRetT ()
                                                          iapply (wsim_helping_pend_try_run_ibot
                                                            (Γ := Γ)
                                                            («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (τ := τ)
                                                            (fl_s :=
                                                              sandbox_fnsemmap
                                                                (Mod.fnsems
                                                                  (StackIM.StackMMod
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α)
                                                                    (β := β)
                                                                    (τ := τ) mn
                                                                    sp)))
                                                            (fl_t :=
                                                              sandbox_fnsemmap
                                                                (Mod.fnsems
                                                                  (StackIM.StackIMod
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α)
                                                                    (β := β)
                                                                    (τ := τ) mn
                                                                    sp)))
                                                            (jobs :=
                                                              CRIS.StackM.jobCode
                                                                (Γ := Γ)
                                                                («Σ» := «Σ»))
                                                            (mn := mn)
                                                            (sp :=
                                                              (∅ :
                                                                specmap.{g+1}
                                                                  «Σ»))
                                                            (R_s :=
                                                              Any.t.{g+1} ×
                                                                StackUnitMeta.{g})
                                                            (R_t :=
                                                              Any.t.{g+1})
                                                            (RR := _)
                                                            (reqid := req_id)
                                                            (N := some N)
                                                            (arg :=
                                                              stack_help_arg_sany
                                                                v γs)
                                                            (Ist :=
                                                              Ist (Γ := Γ)
                                                                («Σ» := «Σ»)
                                                                (α := α)
                                                                (β := β)
                                                                (τ := τ) mn
                                                                sp STATE)
                                                            (ps := true)
                                                            (pt := true)
                                                            (ktr_s := _)
                                                            (itr_t := Ret
                                                              (E := crisE.{g+1} «Σ»)
                                                              PUnit.unit)
                                                            (ktr_t := _)
                                                            (E1 := nclose N)
                                                            (E2 :=
                                                              (nclose N :
                                                                  CoPset) \
                                                                (↑(stackN N) :
                                                                  CoPset))) $$
                                                            Help [-]
                                                          aUnfoldS
                                                          cNormS
                                                          sYieldS
                                                          cStepsS
                                                          replace_s
                                                          · unfold CRIS.StackM.jobCode
                                                            rfl
                                                          · letI hHelpArgDown : COptionNorm
                                                                (SAny.downcast
                                                                  (T := StackJobArgSAny.{g})
                                                                  (stack_help_arg_sany
                                                                    v γs))
                                                                (some
                                                                  (StackHdr.val_shrink v,
                                                                    γs)) :=
                                                              ⟨by
                                                                exact
                                                                  SAny.upcast_downcast
                                                                    (T :=
                                                                      StackJobArgSAny.{g})
                                                                    (StackHdr.val_shrink v,
                                                                      γs)⟩
                                                            rw [hHelpArgDown.eq]
                                                            cNormS
                                                            rw [StackHdr.val_lift_shrink]
                                                            cNormS
                                                            letI cMaskPassInnerTake :
                                                                CMaskPass
                                                                  (msk_pure
                                                                    («Σ» := «Σ»))
                                                                  (subevent
                                                                    (E := coreE.{g+1})
                                                                    (F := crisE.{g+1} «Σ»)
                                                                    StackListMeta.{g}
                                                                    (coreE.Take
                                                                      StackListMeta.{g})) :=
                                                              { eq := by
                                                                  simp [msk_pure,
                                                                    SB.msk_default,
                                                                    subevent_core_cris_eq] }
                                                            letI cMaskPassOuterTake :
                                                                CMaskPass
                                                                  (msk_scp
                                                                    (HelpingOn.scopes mn)
                                                                    (msk_true
                                                                      («Σ» := «Σ»)))
                                                                  (subevent
                                                                    (E := coreE.{g+1})
                                                                    (F := crisE.{g+1} «Σ»)
                                                                    StackListMeta.{g}
                                                                    (coreE.Take
                                                                      StackListMeta.{g})) :=
                                                              { eq := by
                                                                  simp [msk_scp,
                                                                    msk_true,
                                                                    SB.msk_default,
                                                                    subevent_core_cris_eq] }
                                                            simp only [cMaskPassInnerTake.eq]
                                                            cNormS
                                                            iapply wsim_take_src
                                                            iintro %lU
                                                            change StackListMeta.{g} at lU
                                                            cNormS
                                                            letI cMaskPassInnerAssume :
                                                                CMaskPass
                                                                  (msk_pure
                                                                    («Σ» := «Σ»))
                                                                  (subevent
                                                                    (E := agE.{g+1} «Σ»)
                                                                    (F := crisE.{g+1} «Σ»)
                                                                    EventUnit.{g+1}
                                                                    (agE.Assume
                                                                      (stack_content γs
                                                                        lU.down))) :=
                                                              { eq := by
                                                                  simp [msk_pure,
                                                                    SB.msk_default,
                                                                    subevent_ag_cris_eq] }
                                                            letI cMaskPassOuterAssume :
                                                                CMaskPass
                                                                  (msk_scp
                                                                    (HelpingOn.scopes mn)
                                                                    (msk_true
                                                                      («Σ» := «Σ»)))
                                                                  (subevent
                                                                    (E := agE.{g+1} «Σ»)
                                                                    (F := crisE.{g+1} «Σ»)
                                                                    EventUnit.{g+1}
                                                                    (agE.Assume
                                                                      (stack_content γs
                                                                        lU.down))) :=
                                                              { eq := by
                                                                  simp [msk_scp,
                                                                    msk_true,
                                                                    SB.msk_default,
                                                                    subevent_ag_cris_eq] }
                                                            simp [msk_pure, subevent_ag_cris_eq]
                                                            cNormS
                                                            iapply wsim_assume_src
                                                            iintro ASM
                                                            ihave %HlU : ⌜lU.down = l1⌝ $$
                                                                [Hs ASM]
                                                            · iapply
                                                                (StackIMCommon.stack_state_auth_frag_agree
                                                                  (Γ := Γ)
                                                                  («Σ» := «Σ»)
                                                                  γs l1 lU.down) $$
                                                                  Hs ASM
                                                            rw [HlU]
                                                            imod
                                                              (StackIMCommon.stack_state_push_update
                                                                (Γ := Γ)
                                                                («Σ» := «Σ»)
                                                                γs l1 v) $$
                                                                [Hs ASM] with
                                                                ⟨Hs, ASM⟩
                                                            · iframe Hs ASM
                                                            cNormS
                                                            iapply wsim_guarantee_src
                                                            isplitl [ASM]
                                                            · iexact ASM
                                                            · cNormS
                                                              cForcesS
                                                              iframe
                                                              simp [ITree.on_left]
                                                              iapply wsim_unfold
                                                              iintro WINV
                                                              cStep
                                                              iframe
                                                              iintro #Done
                                                              cStepsS
                                                              have HstackRepEq :
                                                                  stack_rep1 =
                                                                    stack_rep :=
                                                                StackIMCommon.compare_val_eq_of_one
                                                                  stack_rep1
                                                                  stack_rep
                                                                  HstackRep1Comparable
                                                                  HstackRepComparable
                                                                  Hcomp
                                                              subst stack_rep1
                                                              ihave HlistNew :
                                                                  list_inv
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (v :: l1)
                                                                    (Vptr
                                                                      (blkhead,
                                                                        0)) $$
                                                                  [«↦head»
                                                                    «↦offer»
                                                                    Hlist]
                                                              · iunfold list_inv
                                                                iexists blkhead
                                                                iexists
                                                                  (0 : ptrofs)
                                                                iexists stack_rep
                                                                iexists (1 : Qp)
                                                                iexists (1 : Qp)
                                                                isplitl []
                                                                · ipure_intro
                                                                  rfl
                                                                · isplitl [«↦head»]
                                                                  · iexact «↦head»
                                                                  · isplitl [«↦offer»]
                                                                    · ieval (simp)
                                                                      iexact «↦offer»
                                                                    · iexact Hlist
                                                              ihave HstackClose :
                                                                  stack_inv
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α)
                                                                    (β := β)
                                                                    (τ := τ) n N
                                                                    γs stackb
                                                                    stackofs $$
                                                                  [Hs «H↦»
                                                                    HlistNew
                                                                    Hoffer]
                                                              · iunfold stack_inv
                                                                iexists
                                                                  (Vptr
                                                                    (blkhead,
                                                                      0))
                                                                iexists offer_rep1
                                                                iexists (v :: l1)
                                                                isplitl [Hs]
                                                                · iexact Hs
                                                                · isplitl [«H↦»]
                                                                  · iexact «H↦»
                                                                  · isplitl [HlistNew]
                                                                    · iexact HlistNew
                                                                    · iexact Hoffer
                                                              ihave Hstack :=
                                                                (sl_red
                                                                  (β := β)
                                                                  (syn_stack_inv
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α)
                                                                    (β := β)
                                                                    (τ := τ)
                                                                    (n := n) N
                                                                    γs stackb
                                                                    stackofs)
                                                                  (stack_inv
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α)
                                                                    (β := β)
                                                                    (τ := τ) n N
                                                                    γs stackb
                                                                    stackofs)).mpr $$
                                                                  HstackClose
                                                              ihave Hclose1 :=
                                                                BI.and_elim_l $$
                                                                  Hclose
                                                              ihave HE :=
                                                                Hclose1 $$ Hstack
                                                                  HEdiff
                                                              iapply
                                                                (Iris.ProofMode.elim_modal (io := .out)
                                                                  (self :=
                                                                    elim_fupd_wsim_simple
                                                                      (Γ := Γ)
                                                                      (α := α)
                                                                      (β := β)
                                                                      (fl_s :=
                                                                        sandbox_fnsemmap
                                                                          (Mod.fnsems
                                                                            (StackIM.StackMMod
                                                                              (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (α := α)
                                                                              (β := β)
                                                                              (τ := τ)
                                                                              mn sp)))
                                                                      (fl_t :=
                                                                        sandbox_fnsemmap
                                                                          (Mod.fnsems
                                                                            (StackIM.StackIMod
                                                                              (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (α := α)
                                                                              (β := β)
                                                                              (τ := τ)
                                                                              mn sp)))
                                                                      (Ist :=
                                                                        Ist
                                                                          (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α)
                                                                          (β := β)
                                                                          (τ := τ)
                                                                          mn sp
                                                                          STATE)
                                                                      (R_s :=
                                                                        Any.t.{g+1} ×
                                                                          StackUnitMeta.{g})
                                                                      (R_t :=
                                                                        Any.t.{g+1})
                                                                      (g :=
                                                                        ibot
                                                                          («Σ» := «Σ»))
                                                                      (RR := _)
                                                                      (ps := true)
                                                                      (pt := false)
                                                                      (Ew :=
                                                                        nclose N)
                                                                      (Ew' :=
                                                                        nclose N)
                                                                      (E0 :=
                                                                        (nclose N :
                                                                            CoPset) \
                                                                          (↑(stackN N) :
                                                                            CoPset))
                                                                      (E1 :=
                                                                        nclose N)
                                                                      (n := n + 1)
                                                                      (P :=
                                                                        hinv_ownE
                                                                          (hhelp :=
                                                                            inferInstance)
                                                                          ⊤)
                                                                      (p := false)
                                                                      (i_s := _)
                                                                      (i_t := _))
                                                                  (by exact
                                                                    Iris.Std.LawfulSet.subset_refl))
                                                              isplitl [HE]
                                                              · iexact HE
                                                              · iintro HE
                                                                iunfold
                                                                  BI.intuitionisticallyIf
                                                                  in HE
                                                                ieval
                                                                  (simp only
                                                                    [Bool.false_eq_true,
                                                                      ↓reduceIte])
                                                                  in HE
                                                                ihave ISTnested :
                                                                    IstHelp
                                                                      (hhelp :=
                                                                        inferInstance)
                                                                      iprop(
                                                                        IstEq
                                                                          (StackHelpM
                                                                            (Γ := Γ)
                                                                            («Σ» := «Σ»)
                                                                            (α := α)
                                                                            (β := β)
                                                                            (τ := τ)
                                                                            mn)
                                                                          STATE ∗
                                                                        IstEq
                                                                          (StackIM.MemA
                                                                              (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (α := α)
                                                                              (β := β)
                                                                              (τ := τ)
                                                                              mn sp ★
                                                                            StackIM.SchI
                                                                              (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (α := α)
                                                                              (β := β)
                                                                              (τ := τ)
                                                                              mn)
                                                                          STATE)
                                                                      ⊤ $$ [HE IST]
                                                                · iunfold IstHelp
                                                                  isplitl [HE]
                                                                  · iexact HE
                                                                  · iexact IST
                                                                ihave IST :=
                                                                  (IstHelp_nested_equiv
                                                                    (IstEq
                                                                      (StackHelpM
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α)
                                                                        (β := β)
                                                                        (τ := τ) mn)
                                                                      STATE)
                                                                    (IstEq
                                                                      (StackIM.MemA
                                                                          (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α)
                                                                          (β := β)
                                                                          (τ := τ) mn
                                                                          sp ★
                                                                        StackIM.SchI
                                                                          (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α)
                                                                          (β := β)
                                                                          (τ := τ) mn)
                                                                      STATE) ⊤).mpr $$
                                                                    ISTnested
                                                                cStepsT
                                                                cHideT
                                                                iapply
                                                                  tac_wsim_yield_N_r.{g,
                                                                    g+2, g+2}
                                                                · exact Iris.Std.lookup_empty
                                                                · exact Iris.Std.lookup_empty
                                                                · simp [CFilter.msk_filter_out,
                                                                    msk_real, msk_scp,
                                                                    msk_true, SchHdr.yield,
                                                                    fn_name, fnsig]
                                                                  rw [bool_decide_eq_true]
                                                                  exact
                                                                    StackIMCommon.sch_yield_not_mem_helping_exports
                                                                      mn
                                                                · isplitl [IST]
                                                                  · iexact IST
                                                                  · iintro IST
                                                                    ihave HEcmp :
                                                                        iprop(
                                                                          (∃ q : Qp,
                                                                            ∃ vv : val.{g+1},
                                                                              MemA.val_r
                                                                                («Σ» := «Σ»)
                                                                                stack_rep q vv) ∗
                                                                          (∃ q : Qp,
                                                                            ∃ vv : val.{g+1},
                                                                              MemA.val_r
                                                                                («Σ» := «Σ»)
                                                                                stack_rep q vv)) $$
                                                                        [Hval2 Hval]
                                                                    · isplitl [Hval2]
                                                                      · iexact Hval2
                                                                      · iexact Hval
                                                                    letI hCmpSpec : COptionNorm
                                                                        (PartialMap.get?
                                                                          (∅ : GMap fname
                                                                            (fspec_rel.{g+1}
                                                                              «Σ»))
                                                                          (fname.funid
                                                                            (fn_name
                                                                              MemHdr.cmp.{g+1})))
                                                                        none :=
                                                                      ⟨Iris.Std.lookup_empty⟩
                                                                    letI cMaskPassCmp :
                                                                        CMaskPass
                                                                          (CFilter.msk_filter_out
                                                                            (Helping.exports mn)
                                                                            (msk_real
                                                                              (msk_scp
                                                                                CRIS.StackI.scopes
                                                                                msk_true)))
                                                                          (subevent
                                                                            (E := callE.{g+1})
                                                                            (F := crisE.{g+1}
                                                                              «Σ»)
                                                                            Any.t.{g+1}
                                                                            (callE.Call
                                                                              (fn_name
                                                                                MemHdr.cmp.{g+1})
                                                                              ((([stack_rep,
                                                                                  stack_rep] :
                                                                                List val.{g+1})↑) :
                                                                                Any.t.{g+1}))) :=
                                                                      { eq := by
                                                                          simp
                                                                            [CFilter.msk_filter_out,
                                                                              msk_real, msk_scp,
                                                                              msk_true, MemHdr.cmp,
                                                                              fn_name, fnsig]
                                                                          rw [bool_decide_eq_true]
                                                                          exact
                                                                            StackIMCommon.mem_cmp_not_mem_helping_exports
                                                                              mn }
                                                                    cStepsT
                                                                    replace_t
                                                                    all_goals
                                                                      try exact CProgNormT.eq
                                                                    have hMemCmpCall
                                                                        (k : Any.t.{g+1} →
                                                                          itree
                                                                            (crisE.{g+1} «Σ»)
                                                                            Any.t.{g+1}) :
                                                                        msim_call_tgt
                                                                            (fn_name
                                                                              MemHdr.cmp.{g+1})
                                                                            ((([stack_rep,
                                                                                stack_rep] :
                                                                              List val.{g+1})↑) :
                                                                              Any.t.{g+1}) k =
                                                                          (x <-
                                                                              MemTactics.mem_call
                                                                                («Σ» := «Σ»)
                                                                                MemHdr.cmp.{g+1}
                                                                                [stack_rep,
                                                                                  stack_rep] ;;
                                                                            k x) := by
                                                                      rfl
                                                                    rw [hMemCmpCall]
                                                                    iapply
                                                                      (MemTactics.wsim_mem_cmp
                                                                        (Γ := Γ) («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ)
                                                                        (fl_s :=
                                                                          sandbox_fnsemmap
                                                                            (Mod.fnsems
                                                                              (StackIM.StackMMod
                                                                                (Γ := Γ)
                                                                                («Σ» := «Σ»)
                                                                                (α := α)
                                                                                (β := β)
                                                                                (τ := τ) mn sp)))
                                                                        (fl_t :=
                                                                          sandbox_fnsemmap
                                                                            (Mod.fnsems
                                                                              (StackIM.StackIMod
                                                                                (Γ := Γ)
                                                                                («Σ» := «Σ»)
                                                                                (α := α)
                                                                                (β := β)
                                                                                (τ := τ) mn sp)))
                                                                        (Ist :=
                                                                          Ist (Γ := Γ)
                                                                            («Σ» := «Σ»)
                                                                            (α := α)
                                                                            (β := β)
                                                                            (τ := τ) mn sp
                                                                            STATE)
                                                                        (RR := _) (ps := true)
                                                                        (pt := true) (sp := sp)
                                                                        (v1 := stack_rep)
                                                                        (v2 := stack_rep)
                                                                        (succ := 1)
                                                                        (E := iprop(
                                                                          (∃ q : Qp,
                                                                            ∃ vv : val.{g+1},
                                                                              MemA.val_r
                                                                                («Σ» := «Σ»)
                                                                                stack_rep q vv) ∗
                                                                          (∃ q : Qp,
                                                                            ∃ vv : val.{g+1},
                                                                              MemA.val_r
                                                                                («Σ» := «Σ»)
                                                                                stack_rep q vv)))
                                                                        (k_s := _) (k_t := _)
                                                                        (E1 := nclose N)
                                                                        (E2 := nclose N)
                                                                        (grel := ibot)
                                                                        (msk := CRIS.MemA.mask
                                                                          («Σ» := «Σ»))
                                                                        (by
                                                                          simpa
                                                                            [StackIMCommon.stackMemA_cmp]
                                                                            using
                                                                              (StackIMCommon.stackI_fl_tgt_lookup_mem_cmp
                                                                                (Γ := Γ)
                                                                                («Σ» := «Σ»)
                                                                                (α := α)
                                                                                (β := β)
                                                                                (τ := τ) mn sp))
                                                                        (StackIMCommon.stack_memA_mask_img
                                                                          («Σ» := «Σ»))
                                                                        Hcomp) $$ HEcmp
                                                                    · iintro HcmpRes
                                                                      iintro !>
                                                                      icases HcmpRes with
                                                                        ⟨HvalCur, HvalOld⟩
                                                                      icases HvalCur as
                                                                        (q0) HvalCur
                                                                      icases HvalCur as
                                                                        (v0) HvalCur
                                                                      icases HvalOld as
                                                                        (q1) HvalOld
                                                                      icases HvalOld as
                                                                        (v1) HvalOld
                                                                      iexists q0
                                                                      iexists q1
                                                                      iexists v0
                                                                      iexists v1
                                                                      isplitl [HvalCur]
                                                                      · iexact HvalCur
                                                                      · isplitl [HvalOld]
                                                                        · iexact HvalOld
                                                                        · iintro HcmpRes
                                                                          iintro !>
                                                                          icases HcmpRes with
                                                                            ⟨HvalCurBack,
                                                                              HvalOldBack⟩
                                                                          isplitl [HvalCurBack]
                                                                          · iexists q0
                                                                            iexists v0
                                                                            iexact HvalCurBack
                                                                          · iexists q1
                                                                            iexists v1
                                                                            iexact HvalOldBack
                                                                    · iintro HEcmpBack
                                                                      iclear HEcmpBack
                                                                      letI hCmpDown : COptionNorm
                                                                          (Any.downcast
                                                                            (T := val.{g+1})
                                                                            ((((Vint 1) :
                                                                                val.{g+1})↑) :
                                                                              Any.t.{g+1}))
                                                                          (some ((Vint 1) :
                                                                            val.{g+1})) :=
                                                                        ⟨Any.upcast_downcast
                                                                          ((Vint 1) :
                                                                            val.{g+1})⟩
                                                                      cStepsT
                                                                      iapply
                                                                        tac_wsim_yield_N_r.{g,
                                                                          g+2, g+2}
                                                                      · exact Iris.Std.lookup_empty
                                                                      · exact Iris.Std.lookup_empty
                                                                      · simp
                                                                          [CFilter.msk_filter_out,
                                                                            msk_real, msk_scp,
                                                                            msk_true, SchHdr.yield,
                                                                            fn_name, fnsig]
                                                                        rw [bool_decide_eq_true]
                                                                        exact
                                                                          StackIMCommon.sch_yield_not_mem_helping_exports
                                                                            mn
                                                                      · isplitl [IST]
                                                                        · iexact IST
                                                                        · iintro IST
                                                                          cStepsT
                                                                          sYieldS
                                                                          cStepsS
                                                                          iapply wsim_unfold
                                                                          iintro WINV
                                                                          cStep
                                                                          isplitl [WINV]
                                                                          · iapply own_bupd_intro
                                                                            iexact WINV
                                                                          · isimp only [emp_sep.to_eq]
                                                                            iunfold ist_with_eq
                                                                            isplitl []
                                                                            · ipure_intro
                                                                              rfl
                                                                            · iexact IST
                                                      · ieval
                                                          (simp [Hsucc])
                                                          in «H↦»
                                                        ihave HstackClose :
                                                            stack_inv (Γ := Γ)
                                                              («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (τ := τ) n N γs
                                                              stackb stackofs $$
                                                            [Hs «H↦» Hlist Hoffer]
                                                        · iunfold stack_inv
                                                          iexists stack_rep1
                                                          iexists offer_rep1
                                                          iexists l1
                                                          isplitl [Hs]
                                                          · iexact Hs
                                                          · isplitl [«H↦»]
                                                            · iexact «H↦»
                                                            · isplitl [Hlist]
                                                              · iexact Hlist
                                                              · iexact Hoffer
                                                        ihave Hstack :=
                                                          (sl_red (β := β)
                                                            (syn_stack_inv
                                                              (Γ := Γ)
                                                              («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (τ := τ) (n := n) N
                                                              γs stackb stackofs)
                                                            (stack_inv (Γ := Γ)
                                                              («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (τ := τ) n N γs
                                                              stackb stackofs)).mpr $$
                                                            HstackClose
                                                        ihave Hclose1 :=
                                                          BI.and_elim_l $$ Hclose
                                                        ihave HE :=
                                                          Hclose1 $$ Hstack HEdiff
                                                        iapply
                                                          (Iris.ProofMode.elim_modal (io := .out)
                                                            (self :=
                                                              elim_fupd_wsim_simple
                                                                (Γ := Γ) (α := α)
                                                                (β := β)
                                                                (fl_s :=
                                                                  sandbox_fnsemmap
                                                                    (Mod.fnsems
                                                                      (StackIM.StackMMod
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α)
                                                                        (β := β)
                                                                        (τ := τ) mn sp)))
                                                                (fl_t :=
                                                                  sandbox_fnsemmap
                                                                    (Mod.fnsems
                                                                      (StackIM.StackIMod
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α)
                                                                        (β := β)
                                                                        (τ := τ) mn sp)))
                                                                (Ist :=
                                                                  Ist (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (τ := τ) mn sp STATE)
                                                                (R_s :=
                                                                  Any.t.{g+1} ×
                                                                    StackUnitMeta.{g})
                                                                (R_t := Any.t.{g+1})
                                                                (g := g') (RR := _)
                                                                (ps := true) (pt := true)
                                                                (Ew := nclose N)
                                                                (Ew' := nclose N)
                                                                (E0 := (nclose N : CoPset) \
                                                                  (↑(stackN N) : CoPset))
                                                                (E1 := nclose N)
                                                                (n := n + 1)
                                                                (P := hinv_ownE
                                                                  (hhelp := inferInstance) ⊤)
                                                                (p := false)
                                                                (i_s := _) (i_t := _))
                                                            (by exact
                                                              Iris.Std.LawfulSet.subset_refl))
                                                        isplitl [HE]
                                                        · iexact HE
                                                        · iintro HE
                                                          iunfold
                                                            BI.intuitionisticallyIf in HE
                                                          ieval
                                                            (simp only
                                                              [Bool.false_eq_true,
                                                                ↓reduceIte]) in HE
                                                          ihave ISTnested :
                                                              IstHelp
                                                                (hhelp := inferInstance)
                                                                iprop(
                                                                  IstEq
                                                                    (StackHelpM
                                                                      (Γ := Γ)
                                                                      («Σ» := «Σ»)
                                                                      (α := α)
                                                                      (β := β)
                                                                      (τ := τ) mn)
                                                                    STATE ∗
                                                                  IstEq
                                                                    (StackIM.MemA
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α)
                                                                        (β := β)
                                                                        (τ := τ) mn sp ★
                                                                      StackIM.SchI
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α)
                                                                        (β := β)
                                                                        (τ := τ) mn)
                                                                    STATE)
                                                                ⊤ $$ [HE IST]
                                                          · iunfold IstHelp
                                                            isplitl [HE]
                                                            · iexact HE
                                                            · iexact IST
                                                          ihave IST :=
                                                            (IstHelp_nested_equiv
                                                              (IstEq
                                                                (StackHelpM
                                                                  (Γ := Γ)
                                                                  («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (τ := τ) mn)
                                                                STATE)
                                                              (IstEq
                                                                (StackIM.MemA
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (τ := τ) mn sp ★
                                                                  StackIM.SchI
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (τ := τ) mn)
                                                                STATE) ⊤).mpr $$
                                                              ISTnested
                                                          cStepsT
                                                          cHideT
                                                          iapply
                                                            tac_wsim_yield_N_r.{g,
                                                              g+2, g+2}
                                                          · exact Iris.Std.lookup_empty
                                                          · exact Iris.Std.lookup_empty
                                                          · simp
                                                              [CFilter.msk_filter_out,
                                                                msk_real, msk_scp,
                                                                msk_true, SchHdr.yield,
                                                                fn_name, fnsig]
                                                            rw [bool_decide_eq_true]
                                                            exact
                                                              StackIMCommon.sch_yield_not_mem_helping_exports
                                                                mn
                                                          · isplitl [IST]
                                                            · iexact IST
                                                            · iintro IST
                                                              ihave HEcmp :
                                                                  iprop(
                                                                    (∃ q : Qp,
                                                                      ∃ vv : val.{g+1},
                                                                        MemA.val_r («Σ» := «Σ»)
                                                                          stack_rep1 q vv) ∗
                                                                    (∃ q : Qp,
                                                                      ∃ vv : val.{g+1},
                                                                        MemA.val_r («Σ» := «Σ»)
                                                                          stack_rep q vv)) $$
                                                                  [Hval2 Hval]
                                                              · isplitl [Hval2]
                                                                · iexact Hval2
                                                                · iexact Hval
                                                              letI hCmpSpec : COptionNorm
                                                                  (PartialMap.get?
                                                                    (∅ : GMap fname
                                                                      (fspec_rel.{g+1} «Σ»))
                                                                    (fname.funid
                                                                      (fn_name
                                                                        MemHdr.cmp.{g+1})))
                                                                  none :=
                                                                ⟨Iris.Std.lookup_empty⟩
                                                              letI cMaskPassCmp : CMaskPass
                                                                  (CFilter.msk_filter_out
                                                                    (Helping.exports mn)
                                                                    (msk_real
                                                                      (msk_scp
                                                                        CRIS.StackI.scopes
                                                                        msk_true)))
                                                                  (subevent
                                                                    (E := callE.{g+1})
                                                                    (F := crisE.{g+1} «Σ»)
                                                                    Any.t.{g+1}
                                                                    (callE.Call
                                                                      (fn_name
                                                                        MemHdr.cmp.{g+1})
                                                                      ((([stack_rep1,
                                                                          stack_rep] :
                                                                        List val.{g+1})↑) :
                                                                        Any.t.{g+1}))) :=
                                                                { eq := by
                                                                    simp
                                                                      [CFilter.msk_filter_out,
                                                                        msk_real, msk_scp,
                                                                        msk_true, MemHdr.cmp,
                                                                        fn_name, fnsig]
                                                                    rw [bool_decide_eq_true]
                                                                    exact
                                                                      StackIMCommon.mem_cmp_not_mem_helping_exports
                                                                        mn }
                                                              cStepsT
                                                              replace_t
                                                              all_goals
                                                                try exact CProgNormT.eq
                                                              have hMemCmpCall
                                                                  (k : Any.t.{g+1} →
                                                                    itree (crisE.{g+1} «Σ»)
                                                                      Any.t.{g+1}) :
                                                                  msim_call_tgt
                                                                      (fn_name MemHdr.cmp.{g+1})
                                                                      ((([stack_rep1,
                                                                          stack_rep] :
                                                                        List val.{g+1})↑) :
                                                                        Any.t.{g+1}) k =
                                                                    (x <-
                                                                        MemTactics.mem_call
                                                                          («Σ» := «Σ»)
                                                                          MemHdr.cmp.{g+1}
                                                                          [stack_rep1,
                                                                            stack_rep] ;;
                                                                      k x) := by
                                                                rfl
                                                              rw [hMemCmpCall]
                                                              iapply
                                                                (MemTactics.wsim_mem_cmp
                                                                  (Γ := Γ) («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (τ := τ)
                                                                  (fl_s := sandbox_fnsemmap
                                                                    (Mod.fnsems
                                                                      (StackIM.StackMMod
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ) mn sp)))
                                                                  (fl_t := sandbox_fnsemmap
                                                                    (Mod.fnsems
                                                                      (StackIM.StackIMod
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ) mn sp)))
                                                                  (Ist := Ist (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (τ := τ) mn sp STATE)
                                                                  (RR := _) (ps := true)
                                                                  (pt := true) (sp := sp)
                                                                  (v1 := stack_rep1)
                                                                  (v2 := stack_rep)
                                                                  (succ := succ)
                                                                  (E := iprop(
                                                                    (∃ q : Qp,
                                                                      ∃ vv : val.{g+1},
                                                                        MemA.val_r («Σ» := «Σ»)
                                                                          stack_rep1 q vv) ∗
                                                                    (∃ q : Qp,
                                                                      ∃ vv : val.{g+1},
                                                                        MemA.val_r («Σ» := «Σ»)
                                                                          stack_rep q vv)))
                                                                  (k_s := _) (k_t := _)
                                                                  (E1 := nclose N)
                                                                  (E2 := nclose N)
                                                                  (grel := g')
                                                                  (msk := CRIS.MemA.mask
                                                                    («Σ» := «Σ»))
                                                                  (by
                                                                    simpa
                                                                      [StackIMCommon.stackMemA_cmp]
                                                                      using
                                                                        (StackIMCommon.stackI_fl_tgt_lookup_mem_cmp
                                                                          (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (τ := τ) mn sp))
                                                                  (StackIMCommon.stack_memA_mask_img
                                                                    («Σ» := «Σ»))
                                                                  Hcomp) $$ HEcmp
                                                              · iintro HcmpRes
                                                                iintro !>
                                                                icases HcmpRes with
                                                                  ⟨HvalCur, HvalOld⟩
                                                                icases HvalCur as (q0) HvalCur
                                                                icases HvalCur as (v0) HvalCur
                                                                icases HvalOld as (q1) HvalOld
                                                                icases HvalOld as (v1) HvalOld
                                                                iexists q0
                                                                iexists q1
                                                                iexists v0
                                                                iexists v1
                                                                isplitl [HvalCur]
                                                                · iexact HvalCur
                                                                · isplitl [HvalOld]
                                                                  · iexact HvalOld
                                                                  · iintro HcmpRes
                                                                    iintro !>
                                                                    icases HcmpRes with
                                                                      ⟨HvalCurBack,
                                                                        HvalOldBack⟩
                                                                    isplitl [HvalCurBack]
                                                                    · iexists q0
                                                                      iexists v0
                                                                      iexact HvalCurBack
                                                                    · iexists q1
                                                                      iexists v1
                                                                      iexact HvalOldBack
                                                              · iintro HEcmpBack
                                                                iclear HEcmpBack
                                                                letI hCmpDown : COptionNorm
                                                                    (Any.downcast
                                                                      (T := val.{g+1})
                                                                      ((((Vint succ) :
                                                                          val.{g+1})↑) :
                                                                        Any.t.{g+1}))
                                                                    (some ((Vint succ) :
                                                                      val.{g+1})) :=
                                                                  ⟨Any.upcast_downcast
                                                                    ((Vint succ) :
                                                                      val.{g+1})⟩
                                                                cStepsT
                                                                iapply
                                                                  tac_wsim_yield_N_r.{g,
                                                                    g+2, g+2}
                                                                · exact Iris.Std.lookup_empty
                                                                · exact Iris.Std.lookup_empty
                                                                · simp
                                                                    [CFilter.msk_filter_out,
                                                                      msk_real, msk_scp,
                                                                      msk_true, SchHdr.yield,
                                                                      fn_name, fnsig]
                                                                  rw [bool_decide_eq_true]
                                                                  exact
                                                                    StackIMCommon.sch_yield_not_mem_helping_exports
                                                                      mn
                                                                · isplitl [IST]
                                                                  · iexact IST
                                                                  · iintro IST
                                                                    have HsuccZero :
                                                                        succ = 0 := by
                                                                      have Hor :=
                                                                        StackIMCommon.compare_val_zero_or_one
                                                                          stack_rep1
                                                                          stack_rep succ
                                                                          Hcomp
                                                                      cases Hor with
                                                                      | inl h => exact h
                                                                      | inr h =>
                                                                        exact False.elim
                                                                          (Hsucc h)
                                                                    subst succ
                                                                    cStepsT
                                                                    cNormT
                                                                    iapply
                                                                      tac_wsim_yield_N_r.{g,
                                                                        g+2, g+2}
                                                                    · exact Iris.Std.lookup_empty
                                                                    · exact Iris.Std.lookup_empty
                                                                    · simp
                                                                        [CFilter.msk_filter_out,
                                                                          msk_real, msk_scp,
                                                                          msk_true, SchHdr.yield,
                                                                          fn_name, fnsig]
                                                                      rw [bool_decide_eq_true]
                                                                      exact
                                                                        StackIMCommon.sch_yield_not_mem_helping_exports
                                                                          mn
                                                                    · isplitl [IST]
                                                                      · iexact IST
                                                                      · iintro IST
                                                                        iclear «↦head»
                                                                        iclear «↦offer»
                                                                        cStepsT
                                                                        replace_t
                                                                        all_goals
                                                                          try exact CProgNormT.eq
                                                                        rw [hMemAllocCall]
                                                                        iapply
                                                                          (MemTactics.wsim_mem_alloc
                                                                            (Γ := Γ)
                                                                            («Σ» := «Σ»)
                                                                            (α := α)
                                                                            (β := β)
                                                                            (τ := τ)
                                                                            (sp := sp)
                                                                            (sz := 2)
                                                                            (msk :=
                                                                              CRIS.MemA.mask
                                                                                («Σ» := «Σ»)))
                                                                        · exact
                                                                            StackIMCommon.stackI_fl_tgt_lookup_mem_alloc
                                                                              (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (α := α)
                                                                              (β := β)
                                                                              (τ := τ) mn sp
                                                                        · exact
                                                                            StackIMCommon.stack_memA_mask_img
                                                                              («Σ» := «Σ»)
                                                                        · exact
                                                                            StackIMCommon.mem_alloc_two_size
                                                                        · iintro %offerb
                                                                          iintro Hpts
                                                                          ihave HofferCells :
                                                                              iprop(
                                                                                mem_points_to_singleton
                                                                                    («Σ» := «Σ»)
                                                                                    (offerb, 0)
                                                                                    (DFrac.own
                                                                                      (1 : Qp))
                                                                                    Vundef ∗
                                                                                  mem_points_to_singleton
                                                                                    («Σ» := «Σ»)
                                                                                    (offerb, 1)
                                                                                    (DFrac.own
                                                                                      (1 : Qp))
                                                                                    Vundef) $$
                                                                              [Hpts]
                                                                          · iapply
                                                                              (StackIMCommon.mem_points_to_two_of_list
                                                                                («Σ» := «Σ»)
                                                                                offerb)
                                                                            isimp only [show Int.toNat (2 : Int) = 2 by rfl,
                                                                              List.replicate_succ, List.replicate_zero] at Hpts
                                                                            iexact Hpts
                                                                          icases HofferCells with
                                                                            ⟨HofferData,
                                                                              HofferState⟩
                                                                          cStepsT
                                                                          cNormT
                                                                          iapply
                                                                            tac_wsim_yield_N_r.{g,
                                                                              g+2, g+2}
                                                                          · exact
                                                                              Iris.Std.lookup_empty
                                                                          · exact
                                                                              Iris.Std.lookup_empty
                                                                          · simp
                                                                              [CFilter.msk_filter_out,
                                                                                msk_real,
                                                                                msk_scp,
                                                                                msk_true,
                                                                                SchHdr.yield,
                                                                                fn_name, fnsig]
                                                                            rw [bool_decide_eq_true]
                                                                            exact
                                                                              StackIMCommon.sch_yield_not_mem_helping_exports
                                                                                mn
                                                                          · isplitl [IST]
                                                                            · iexact IST
                                                                            · iintro IST
                                                                              letI hOfferPtr :
                                                                                  COptionNorm
                                                                                    (pargs
                                                                                      [Tptr]
                                                                                      [Vptr
                                                                                        (offerb,
                                                                                          (0 : Int))])
                                                                                    (some
                                                                                      (ULift.up
                                                                                        (offerb,
                                                                                          (0 : Int)))) :=
                                                                                ⟨rfl⟩
                                                                              _atomicRewriteT
                                                                                (rw [hOfferPtr.eq])
                                                                              cStepsT
                                                                              cNormT
                                                                              iapply
                                                                                tac_wsim_yield_N_r.{g,
                                                                                  g+2, g+2}
                                                                              · exact
                                                                                  Iris.Std.lookup_empty
                                                                              · exact
                                                                                  Iris.Std.lookup_empty
                                                                              · simp
                                                                                  [CFilter.msk_filter_out,
                                                                                    msk_real,
                                                                                    msk_scp,
                                                                                    msk_true,
                                                                                    SchHdr.yield,
                                                                                    fn_name,
                                                                                    fnsig]
                                                                                rw [bool_decide_eq_true]
                                                                                exact
                                                                                  StackIMCommon.sch_yield_not_mem_helping_exports
                                                                                    mn
                                                                              · isplitl [IST]
                                                                                · iexact IST
                                                                                · iintro IST
                                                                                  cStepsT
                                                                                  letI cMaskPassStoreOfferData :
                                                                                      CMaskPass
                                                                                        (CFilter.msk_filter_out
                                                                                          (Helping.exports mn)
                                                                                          (msk_real
                                                                                            (msk_scp
                                                                                              CRIS.StackI.scopes
                                                                                              msk_true)))
                                                                                        (subevent
                                                                                          (E := callE.{g+1})
                                                                                          (F := crisE.{g+1}
                                                                                            «Σ»)
                                                                                          Any.t.{g+1}
                                                                                          (callE.Call
                                                                                            (fn_name
                                                                                              MemHdr.store.{g+1})
                                                                                            ((([Vptr
                                                                                                  (offerb,
                                                                                                    0),
                                                                                                v] :
                                                                                              List val.{g+1})↑) :
                                                                                              Any.t.{g+1}))) :=
                                                                                    { eq := by
                                                                                        simp
                                                                                          [CFilter.msk_filter_out,
                                                                                            msk_real,
                                                                                            msk_scp,
                                                                                            msk_true,
                                                                                            MemHdr.store,
                                                                                            fn_name,
                                                                                            fnsig]
                                                                                        rw [bool_decide_eq_true]
                                                                                        exact
                                                                                          StackIMCommon.mem_store_not_mem_helping_exports
                                                                                            mn }
                                                                                  replace_t
                                                                                  all_goals
                                                                                    try exact CProgNormT.eq
                                                                                  have hMemStoreOfferData
                                                                                      (k : Any.t.{g+1} →
                                                                                        itree
                                                                                          (crisE.{g+1}
                                                                                            «Σ»)
                                                                                          Any.t.{g+1}) :
                                                                                      msim_call_tgt
                                                                                          (fn_name
                                                                                            MemHdr.store.{g+1})
                                                                                          ((([Vptr
                                                                                                (offerb,
                                                                                                  0),
                                                                                              v] :
                                                                                            List val.{g+1})↑) :
                                                                                            Any.t.{g+1}) k =
                                                                                        (x <-
                                                                                            MemTactics.mem_call
                                                                                              («Σ» := «Σ»)
                                                                                              MemHdr.store.{g+1}
                                                                                              [Vptr
                                                                                                  (offerb,
                                                                                                    0),
                                                                                                v] ;;
                                                                                          k x) := by
                                                                                    rfl
                                                                                  rw [hMemStoreOfferData]
                                                                                  iapply
                                                                                    (MemTactics.wsim_mem_store
                                                                                      (Γ := Γ)
                                                                                      («Σ» := «Σ»)
                                                                                      (α := α)
                                                                                      (β := β)
                                                                                      (τ := τ)
                                                                                      (fl_s :=
                                                                                        sandbox_fnsemmap
                                                                                          (Mod.fnsems
                                                                                            (StackIM.StackMMod
                                                                                              (Γ := Γ)
                                                                                              («Σ» := «Σ»)
                                                                                              (α := α)
                                                                                              (β := β)
                                                                                              (τ := τ) mn
                                                                                              sp)))
                                                                                      (fl_t :=
                                                                                        sandbox_fnsemmap
                                                                                          (Mod.fnsems
                                                                                            (StackIM.StackIMod
                                                                                              (Γ := Γ)
                                                                                              («Σ» := «Σ»)
                                                                                              (α := α)
                                                                                              (β := β)
                                                                                              (τ := τ) mn
                                                                                              sp)))
                                                                                      (Ist :=
                                                                                        Ist (Γ := Γ)
                                                                                          («Σ» := «Σ»)
                                                                                          (α := α)
                                                                                          (β := β)
                                                                                          (τ := τ) mn
                                                                                          sp STATE)
                                                                                      (RR := _)
                                                                                      (ps := true)
                                                                                      (pt := true)
                                                                                      (sp := sp)
                                                                                      (k_s := _)
                                                                                      (k_t := _)
                                                                                      (b := offerb)
                                                                                      (ofs := 0)
                                                                                      (v := v)
                                                                                      (v' := Vundef)
                                                                                      (E1 := nclose N)
                                                                                      (E2 := nclose N)
                                                                                      (grel := g')
                                                                                      (msk :=
                                                                                        CRIS.MemA.mask
                                                                                          («Σ» := «Σ»))
                                                                                      (StackIMCommon.stackI_fl_tgt_lookup_mem_store
                                                                                        (Γ := Γ)
                                                                                        («Σ» := «Σ»)
                                                                                        (α := α)
                                                                                        (β := β)
                                                                                        (τ := τ) mn
                                                                                        sp)
                                                                                      (StackIMCommon.stack_memA_mask_img
                                                                                        («Σ» := «Σ»))) $$
                                                                                    HofferData [-]
                                                                                  iintro HofferData
                                                                                  cStepsT
                                                                                  cNormT
                                                                                  iapply
                                                                                    tac_wsim_yield_N_r.{g,
                                                                                      g+2, g+2}
                                                                                  · exact
                                                                                      Iris.Std.lookup_empty
                                                                                  · exact
                                                                                      Iris.Std.lookup_empty
                                                                                  · simp
                                                                                      [CFilter.msk_filter_out,
                                                                                        msk_real,
                                                                                        msk_scp,
                                                                                        msk_true,
                                                                                        SchHdr.yield,
                                                                                        fn_name,
                                                                                        fnsig]
                                                                                    rw [bool_decide_eq_true]
                                                                                    exact
                                                                                      StackIMCommon.sch_yield_not_mem_helping_exports
                                                                                        mn
                                                                                  · isplitl [IST]
                                                                                    · iexact IST
                                                                                    · iintro IST
                                                                                      cStepsT
                                                                                      letI cMaskPassStoreOfferState :
                                                                                          CMaskPass
                                                                                            (CFilter.msk_filter_out
                                                                                              (Helping.exports mn)
                                                                                              (msk_real
                                                                                                (msk_scp
                                                                                                  CRIS.StackI.scopes
                                                                                                  msk_true)))
                                                                                            (subevent
                                                                                              (E := callE.{g+1})
                                                                                              (F := crisE.{g+1}
                                                                                                «Σ»)
                                                                                              Any.t.{g+1}
                                                                                              (callE.Call
                                                                                                (fn_name
                                                                                                  MemHdr.store.{g+1})
                                                                                                ((([Vptr
                                                                                                      (offerb,
                                                                                                        1),
                                                                                                    Vint 0] :
                                                                                                  List val.{g+1})↑) :
                                                                                                  Any.t.{g+1}))) :=
                                                                                        { eq := by
                                                                                            simp
                                                                                              [CFilter.msk_filter_out,
                                                                                                msk_real,
                                                                                                msk_scp,
                                                                                                msk_true,
                                                                                                MemHdr.store,
                                                                                                fn_name,
                                                                                                fnsig]
                                                                                            rw [bool_decide_eq_true]
                                                                                            exact
                                                                                              StackIMCommon.mem_store_not_mem_helping_exports
                                                                                                mn }
                                                                                      replace_t
                                                                                      all_goals
                                                                                        try exact CProgNormT.eq
                                                                                      have hMemStoreOfferState
                                                                                          (k : Any.t.{g+1} →
                                                                                            itree
                                                                                              (crisE.{g+1}
                                                                                                «Σ»)
                                                                                              Any.t.{g+1}) :
                                                                                          msim_call_tgt
                                                                                              (fn_name
                                                                                                MemHdr.store.{g+1})
                                                                                              ((([Vptr
                                                                                                    (offerb,
                                                                                                      1),
                                                                                                  Vint 0] :
                                                                                                List val.{g+1})↑) :
                                                                                                Any.t.{g+1}) k =
                                                                                            (x <-
                                                                                                MemTactics.mem_call
                                                                                                  («Σ» := «Σ»)
                                                                                                  MemHdr.store.{g+1}
                                                                                                  [Vptr
                                                                                                      (offerb,
                                                                                                        1),
                                                                                                    Vint 0] ;;
                                                                                              k x) := by
                                                                                        rfl
                                                                                      rw [hMemStoreOfferState]
                                                                                      iapply
                                                                                        (MemTactics.wsim_mem_store
                                                                                          (Γ := Γ)
                                                                                          («Σ» := «Σ»)
                                                                                          (α := α)
                                                                                          (β := β)
                                                                                          (τ := τ)
                                                                                          (fl_s :=
                                                                                            sandbox_fnsemmap
                                                                                              (Mod.fnsems
                                                                                                (StackIM.StackMMod
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ) mn
                                                                                                  sp)))
                                                                                          (fl_t :=
                                                                                            sandbox_fnsemmap
                                                                                              (Mod.fnsems
                                                                                                (StackIM.StackIMod
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ) mn
                                                                                                  sp)))
                                                                                          (Ist :=
                                                                                            Ist (Γ := Γ)
                                                                                              («Σ» := «Σ»)
                                                                                              (α := α)
                                                                                              (β := β)
                                                                                              (τ := τ) mn
                                                                                              sp STATE)
                                                                                          (RR := _)
                                                                                          (ps := true)
                                                                                          (pt := true)
                                                                                          (sp := sp)
                                                                                          (k_s := _)
                                                                                          (k_t := _)
                                                                                          (b := offerb)
                                                                                          (ofs := 1)
                                                                                          (v := Vint 0)
                                                                                          (v' := Vundef)
                                                                                          (E1 := nclose N)
                                                                                          (E2 := nclose N)
                                                                                          (grel := g')
                                                                                          (msk :=
                                                                                            CRIS.MemA.mask
                                                                                              («Σ» := «Σ»))
                                                                                          (StackIMCommon.stackI_fl_tgt_lookup_mem_store
                                                                                            (Γ := Γ)
                                                                                            («Σ» := «Σ»)
                                                                                            (α := α)
                                                                                            (β := β)
                                                                                            (τ := τ) mn
                                                                                            sp)
                                                                                          (StackIMCommon.stack_memA_mask_img
                                                                                            («Σ» := «Σ»))) $$
                                                                                        HofferState [-]
                                                                                      iintro HofferState
                                                                                      cStepsT
                                                                                      cNormT
                                                                                      iapply
                                                                                        tac_wsim_yield_N_r.{g,
                                                                                          g+2, g+2}
                                                                                      · exact
                                                                                          Iris.Std.lookup_empty
                                                                                      · exact
                                                                                          Iris.Std.lookup_empty
                                                                                      · simp
                                                                                          [CFilter.msk_filter_out,
                                                                                            msk_real,
                                                                                            msk_scp,
                                                                                            msk_true,
                                                                                            SchHdr.yield,
                                                                                            fn_name,
                                                                                            fnsig]
                                                                                        rw [bool_decide_eq_true]
                                                                                        exact
                                                                                          StackIMCommon.sch_yield_not_mem_helping_exports
                                                                                            mn
                                                                                      · isplitl [IST]
                                                                                        · iexact IST
                                                                                        · iintro IST
                                                                                          ihave ISTnested :=
                                                                                            (IstHelp_nested_equiv
                                                                                              (IstEq
                                                                                                (StackHelpM
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ) mn)
                                                                                                STATE)
                                                                                              (IstEq
                                                                                                (StackIM.MemA
                                                                                                    (Γ := Γ)
                                                                                                    («Σ» := «Σ»)
                                                                                                    (α := α)
                                                                                                    (β := β)
                                                                                                    (τ := τ) mn
                                                                                                    sp ★
                                                                                                  StackIM.SchI
                                                                                                    (Γ := Γ)
                                                                                                    («Σ» := «Σ»)
                                                                                                    (α := α)
                                                                                                    (β := β)
                                                                                                    (τ := τ) mn)
                                                                                                STATE) ⊤).mp $$
                                                                                            IST
                                                                                          iunfold IstHelp in ISTnested
                                                                                          icases ISTnested with
                                                                                            ⟨HE, IST⟩
                                                                                          ihave Hacc :=
                                                                                            (hinv_acc
                                                                                              (Γ := Γ)
                                                                                              («Σ» := «Σ»)
                                                                                              (τ := τ)
                                                                                              (α := α)
                                                                                              (β := β)
                                                                                              (Ew := nclose N)
                                                                                              (E := nclose N)
                                                                                              (F := ⊤)
                                                                                              (N := stackN N)
                                                                                              (γ := γh)
                                                                                              (P :=
                                                                                                syn_stack_inv
                                                                                                  N γs
                                                                                                  stackb
                                                                                                  stackofs)
                                                                                              HstackN
                                                                                              HstackTop
                                                                                              (by exact
                                                                                                Iris.Std.LawfulSet.subset_refl)) $$
                                                                                            Hinv HE
                                                                                          iapply
                                                                                            (Iris.ProofMode.elim_modal (io := .out)
                                                                                              (self :=
                                                                                                elim_fupd_wsim_simple
                                                                                                  (Γ := Γ)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (fl_s :=
                                                                                                    sandbox_fnsemmap
                                                                                                      (Mod.fnsems
                                                                                                        (StackIM.StackMMod
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ) mn
                                                                                                          sp)))
                                                                                                  (fl_t :=
                                                                                                    sandbox_fnsemmap
                                                                                                      (Mod.fnsems
                                                                                                        (StackIM.StackIMod
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ) mn
                                                                                                          sp)))
                                                                                                  (Ist :=
                                                                                                    Ist (Γ := Γ)
                                                                                                      («Σ» := «Σ»)
                                                                                                      (α := α)
                                                                                                      (β := β)
                                                                                                      (τ := τ) mn
                                                                                                      sp STATE)
                                                                                                  (R_s :=
                                                                                                    Any.t.{g+1} ×
                                                                                                      StackUnitMeta.{g})
                                                                                                  (R_t :=
                                                                                                    Any.t.{g+1})
                                                                                                  (g := g')
                                                                                                  (RR := _)
                                                                                                  (ps := true)
                                                                                                  (pt := true)
                                                                                                  (Ew := nclose N)
                                                                                                  (Ew' := nclose N)
                                                                                                  (E0 := nclose N)
                                                                                                  (E1 :=
                                                                                                    (nclose N : CoPset) \
                                                                                                      (↑(stackN N) :
                                                                                                        CoPset))
                                                                                                  (n := n + 1)
                                                                                                  (P := _)
                                                                                                  (p := false)
                                                                                                  (i_s := _)
                                                                                                  (i_t := _))
                                                                                              (by exact
                                                                                                Iris.Std.LawfulSet.subset_refl))
                                                                                          isplitl [Hacc]
                                                                                          · iexact Hacc
                                                                                          · iintro Hopened
                                                                                            iunfold
                                                                                              BI.intuitionisticallyIf
                                                                                              in Hopened
                                                                                            ieval
                                                                                              (simp only
                                                                                                [Bool.false_eq_true,
                                                                                                  ↓reduceIte])
                                                                                              in Hopened
                                                                                            icases Hopened with
                                                                                              ⟨Hstack,
                                                                                                HEdiff,
                                                                                                Hclose⟩
                                                                                            ihave HstackInv :=
                                                                                              (sl_red
                                                                                                (β := β)
                                                                                                (syn_stack_inv
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ)
                                                                                                  (n := n) N
                                                                                                  γs stackb
                                                                                                  stackofs)
                                                                                                (stack_inv
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ) n N
                                                                                                  γs stackb
                                                                                                  stackofs)).mp $$
                                                                                              Hstack
                                                                                            iunfold stack_inv
                                                                                              in HstackInv
                                                                                            icases HstackInv as
                                                                                              (stack_rep2)
                                                                                                HstackInv
                                                                                            icases HstackInv as
                                                                                              (offer_rep2)
                                                                                                HstackInv
                                                                                            icases HstackInv as
                                                                                              (l2) HstackInv
                                                                                            icases HstackInv with
                                                                                              ⟨Hs2, «H↦2»,
                                                                                                Hlist2,
                                                                                                Hoffer2⟩
                                                                                            icases Hoffer2 with
                                                                                              ⟨HofferSlot2,
                                                                                                HofferProp2⟩
                                                                                            cStepsT
                                                                                            letI cMaskPassPublishOffer :
                                                                                                CMaskPass
                                                                                                  (CFilter.msk_filter_out
                                                                                                    (Helping.exports mn)
                                                                                                    (msk_real
                                                                                                      (msk_scp
                                                                                                        CRIS.StackI.scopes
                                                                                                        msk_true)))
                                                                                                  (subevent
                                                                                                    (E := callE.{g+1})
                                                                                                    (F := crisE.{g+1}
                                                                                                      «Σ»)
                                                                                                    Any.t.{g+1}
                                                                                                    (callE.Call
                                                                                                      (fn_name
                                                                                                        MemHdr.store.{g+1})
                                                                                                      ((([Vptr
                                                                                                            (stackb,
                                                                                                              stackofs + 1),
                                                                                                          Vptr
                                                                                                            (offerb,
                                                                                                              0)] :
                                                                                                        List val.{g+1})↑) :
                                                                                                        Any.t.{g+1}))) :=
                                                                                              { eq := by
                                                                                                  simp
                                                                                                    [CFilter.msk_filter_out,
                                                                                                      msk_real,
                                                                                                      msk_scp,
                                                                                                      msk_true,
                                                                                                      MemHdr.store,
                                                                                                      fn_name,
                                                                                                      fnsig]
                                                                                                  rw [bool_decide_eq_true]
                                                                                                  exact
                                                                                                    StackIMCommon.mem_store_not_mem_helping_exports
                                                                                                      mn }
                                                                                            replace_t
                                                                                            all_goals
                                                                                              try exact CProgNormT.eq
                                                                                            have hMemPublishOffer
                                                                                                (k : Any.t.{g+1} →
                                                                                                  itree
                                                                                                    (crisE.{g+1}
                                                                                                      «Σ»)
                                                                                                    Any.t.{g+1}) :
                                                                                                msim_call_tgt
                                                                                                    (fn_name
                                                                                                      MemHdr.store.{g+1})
                                                                                                    ((([Vptr
                                                                                                          (stackb,
                                                                                                            stackofs + 1),
                                                                                                        Vptr
                                                                                                          (offerb,
                                                                                                            0)] :
                                                                                                      List val.{g+1})↑) :
                                                                                                      Any.t.{g+1}) k =
                                                                                                  (x <-
                                                                                                      MemTactics.mem_call
                                                                                                        («Σ» := «Σ»)
                                                                                                        MemHdr.store.{g+1}
                                                                                                        [Vptr
                                                                                                            (stackb,
                                                                                                              stackofs + 1),
                                                                                                          Vptr
                                                                                                            (offerb,
                                                                                                              0)] ;;
                                                                                                    k x) := by
                                                                                              rfl
                                                                                            rw [hMemPublishOffer]
                                                                                            iapply
                                                                                              (MemTactics.wsim_mem_store
                                                                                                (Γ := Γ)
                                                                                                («Σ» := «Σ»)
                                                                                                (α := α)
                                                                                                (β := β)
                                                                                                (τ := τ)
                                                                                                (fl_s :=
                                                                                                  sandbox_fnsemmap
                                                                                                    (Mod.fnsems
                                                                                                      (StackIM.StackMMod
                                                                                                        (Γ := Γ)
                                                                                                        («Σ» := «Σ»)
                                                                                                        (α := α)
                                                                                                        (β := β)
                                                                                                        (τ := τ) mn
                                                                                                        sp)))
                                                                                                (fl_t :=
                                                                                                  sandbox_fnsemmap
                                                                                                    (Mod.fnsems
                                                                                                      (StackIM.StackIMod
                                                                                                        (Γ := Γ)
                                                                                                        («Σ» := «Σ»)
                                                                                                        (α := α)
                                                                                                        (β := β)
                                                                                                        (τ := τ) mn
                                                                                                        sp)))
                                                                                                (Ist :=
                                                                                                  Ist (Γ := Γ)
                                                                                                    («Σ» := «Σ»)
                                                                                                    (α := α)
                                                                                                    (β := β)
                                                                                                    (τ := τ) mn
                                                                                                    sp STATE)
                                                                                                (RR := _)
                                                                                                (ps := true)
                                                                                                (pt := true)
                                                                                                (sp := sp)
                                                                                                (b := stackb)
                                                                                                (ofs := stackofs + 1)
                                                                                                (v := Vptr
                                                                                                  (offerb, 0))
                                                                                                (v' := offer_rep2)
                                                                                                (k_s := _)
                                                                                                (k_t := _)
                                                                                                (E1 := nclose N)
                                                                                                (E2 :=
                                                                                                  (nclose N : CoPset) \
                                                                                                    (↑(stackN N) :
                                                                                                      CoPset))
                                                                                                (grel := g')
                                                                                                (msk :=
                                                                                                  CRIS.MemA.mask
                                                                                                    («Σ» := «Σ»))
                                                                                                (StackIMCommon.stackI_fl_tgt_lookup_mem_store
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ) mn
                                                                                                  sp)
                                                                                                (StackIMCommon.stack_memA_mask_img
                                                                                                  («Σ» := «Σ»))) $$
                                                                                              HofferSlot2 [-]
                                                                                            iintro HofferSlot2
                                                                                            cStepsT
                                                                                            letI : stackG.{g} «Σ» :=
                                                                                              subHG_stackG
                                                                                                (Γ := Γ)
                                                                                                («Σ» := «Σ»)
                                                                                                (inferInstance :
                                                                                                  stackG.{g}
                                                                                                    Γ.toGRA)
                                                                                            imod
                                                                                              (own_alloc
                                                                                                («Σ» := «Σ»)
                                                                                                (A :=
                                                                                                  stackTokRA.{g})
                                                                                                (a := stackToken)
                                                                                                (by trivial))
                                                                                              as (γo) OfferTkn
                                                                                            ihave HofferInvBody :
                                                                                                GTermSem.t
                                                                                                  (β := β) n
                                                                                                  (syn_offer_inv
                                                                                                    (Γ := Γ)
                                                                                                    («Σ» := «Σ»)
                                                                                                    (α := α)
                                                                                                    (β := β)
                                                                                                    (τ := τ)
                                                                                                    (n := n) N
                                                                                                    γo
                                                                                                    (offerb, 0)
                                                                                                    req_id v γs) $$
                                                                                                [HofferState
                                                                                                  HofferData Help]
                                                                                            · iapply
                                                                                                (sl_red
                                                                                                  (β := β)
                                                                                                  (syn_offer_inv
                                                                                                    (Γ := Γ)
                                                                                                    («Σ» := «Σ»)
                                                                                                    (α := α)
                                                                                                    (β := β)
                                                                                                    (τ := τ)
                                                                                                    (n := n) N
                                                                                                    γo
                                                                                                    (offerb, 0)
                                                                                                    req_id v γs)
                                                                                                  (offer_inv
                                                                                                    (Γ := Γ)
                                                                                                    («Σ» := «Σ»)
                                                                                                    N γo
                                                                                                    (offerb, 0)
                                                                                                    req_id v
                                                                                                    γs)).mpr
                                                                                              iunfold offer_inv
                                                                                              iexists (0 : Int)
                                                                                              isplitl [HofferState]
                                                                                              · ieval (simp)
                                                                                                iexact HofferState
                                                                                              · ieval (simp)
                                                                                                isplitl [HofferData]
                                                                                                · iexact HofferData
                                                                                                · iexact Help
                                                                                            ihave HofferAlloc :=
                                                                                              (StackIMCommon.offer_hinv_alloc
                                                                                                (Γ := Γ)
                                                                                                («Σ» := «Σ»)
                                                                                                (α := α)
                                                                                                (β := β)
                                                                                                (τ := τ)
                                                                                                (n := n) N
                                                                                                γo (offerb, 0)
                                                                                                req_id v γs
                                                                                                (Ew :=
                                                                                                  nclose N)
                                                                                                (E :=
                                                                                                  (nclose N : CoPset) \
                                                                                                    (↑(stackN N) :
                                                                                                      CoPset))
                                                                                                (by
                                                                                                  exact
                                                                                                    nclose_subseteq
                                                                                                      N "offer")) $$
                                                                                              HofferInvBody
                                                                                            iapply
                                                                                              (Iris.ProofMode.elim_modal (io := .out)
                                                                                                (self :=
                                                                                                  elim_fupd_wsim_simple
                                                                                                    (Γ := Γ)
                                                                                                    (α := α)
                                                                                                    (β := β)
                                                                                                    (fl_s :=
                                                                                                      sandbox_fnsemmap
                                                                                                        (Mod.fnsems
                                                                                                          (StackIM.StackMMod
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ) mn
                                                                                                            sp)))
                                                                                                    (fl_t :=
                                                                                                      sandbox_fnsemmap
                                                                                                        (Mod.fnsems
                                                                                                          (StackIM.StackIMod
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ) mn
                                                                                                            sp)))
                                                                                                    (Ist :=
                                                                                                      Ist (Γ := Γ)
                                                                                                        («Σ» := «Σ»)
                                                                                                        (α := α)
                                                                                                        (β := β)
                                                                                                        (τ := τ) mn
                                                                                                        sp STATE)
                                                                                                    (R_s :=
                                                                                                      Any.t.{g+1} ×
                                                                                                        StackUnitMeta.{g})
                                                                                                    (R_t :=
                                                                                                      Any.t.{g+1})
                                                                                                    (g := g')
                                                                                                    (RR := _)
                                                                                                    (ps := true)
                                                                                                    (pt := true)
                                                                                                    (Ew :=
                                                                                                      nclose N)
                                                                                                    (Ew' :=
                                                                                                      nclose N)
                                                                                                    (E0 :=
                                                                                                      (nclose N : CoPset) \
                                                                                                        (↑(stackN N) :
                                                                                                          CoPset))
                                                                                                    (E1 :=
                                                                                                      (nclose N : CoPset) \
                                                                                                        (↑(stackN N) :
                                                                                                          CoPset))
                                                                                                    (n := n + 1)
                                                                                                    (P := iprop(
                                                                                                      ∃ γi : GName,
                                                                                                        hinv
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (τ := τ)
                                                                                                          (α := α)
                                                                                                          (offerN N)
                                                                                                          γi
                                                                                                          (syn_offer_inv
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ)
                                                                                                            (n := n) N
                                                                                                            γo
                                                                                                            (offerb, 0)
                                                                                                            req_id v
                                                                                                            γs)))
                                                                                                    (p := false)
                                                                                                    (i_s := _)
                                                                                                    (i_t := _))
                                                                                                (by exact
                                                                                                  Iris.Std.LawfulSet.subset_refl))
                                                                                            isplitl [HofferAlloc]
                                                                                            all_goals
                                                                                              try iexact HofferAlloc
                                                                                            iintro HofferOpened
                                                                                            iunfold
                                                                                              BI.intuitionisticallyIf
                                                                                              in HofferOpened
                                                                                            ieval
                                                                                              (simp only
                                                                                                [Bool.false_eq_true,
                                                                                                  ↓reduceIte])
                                                                                              in HofferOpened
                                                                                            icases HofferOpened as
                                                                                              (γi) #Hoinv
                                                                                            ihave HnewOffer :
                                                                                                is_offer
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ) n N
                                                                                                  γs
                                                                                                  (Vptr
                                                                                                    (offerb,
                                                                                                      0)) $$
                                                                                                [Hoinv]
                                                                                            · iunfold is_offer
                                                                                              iexists γi
                                                                                              iexists γo
                                                                                              iexists v
                                                                                              iexists req_id
                                                                                              iexact Hoinv
                                                                                            ihave HstackClose3 :
                                                                                                stack_inv (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α) (β := β)
                                                                                                  (τ := τ) n N γs
                                                                                                  stackb stackofs $$
                                                                                                [Hs2 «H↦2» Hlist2
                                                                                                  HofferSlot2
                                                                                                  HnewOffer]
                                                                                            · iunfold stack_inv
                                                                                              iexists stack_rep2
                                                                                              iexists (Vptr
                                                                                                (offerb, 0) :
                                                                                                val.{g+1})
                                                                                              iexists l2
                                                                                              isplitl [Hs2]
                                                                                              · iexact Hs2
                                                                                              · isplitl [«H↦2»]
                                                                                                · iexact «H↦2»
                                                                                                · isplitl [Hlist2]
                                                                                                  · iexact Hlist2
                                                                                                  · isplitl
                                                                                                      [HofferSlot2]
                                                                                                    · iexact
                                                                                                        HofferSlot2
                                                                                                    · iexact
                                                                                                        HnewOffer
                                                                                            ihave HstackBody3 :=
                                                                                              (sl_red (β := β)
                                                                                                (syn_stack_inv
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ)
                                                                                                  (n := n) N γs
                                                                                                  stackb stackofs)
                                                                                                (stack_inv
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ) n N γs
                                                                                                  stackb
                                                                                                  stackofs)).mpr $$
                                                                                                HstackClose3
                                                                                            ihave Hclose3 :=
                                                                                              BI.and_elim_l $$ Hclose
                                                                                            ihave HEclose3 :=
                                                                                              Hclose3 $$ HstackBody3
                                                                                                HEdiff
                                                                                            iapply
                                                                                              (Iris.ProofMode.elim_modal (io := .out)
                                                                                                (self :=
                                                                                                  elim_fupd_wsim_simple
                                                                                                    (Γ := Γ)
                                                                                                    (α := α)
                                                                                                    (β := β)
                                                                                                    (fl_s :=
                                                                                                      sandbox_fnsemmap
                                                                                                        (Mod.fnsems
                                                                                                          (StackIM.StackMMod
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ) mn
                                                                                                            sp)))
                                                                                                    (fl_t :=
                                                                                                      sandbox_fnsemmap
                                                                                                        (Mod.fnsems
                                                                                                          (StackIM.StackIMod
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ) mn
                                                                                                            sp)))
                                                                                                    (Ist :=
                                                                                                      Ist (Γ := Γ)
                                                                                                        («Σ» := «Σ»)
                                                                                                        (α := α)
                                                                                                        (β := β)
                                                                                                        (τ := τ) mn
                                                                                                        sp STATE)
                                                                                                    (R_s :=
                                                                                                      Any.t.{g+1} ×
                                                                                                        StackUnitMeta.{g})
                                                                                                    (R_t :=
                                                                                                      Any.t.{g+1})
                                                                                                    (g := g')
                                                                                                    (RR := _)
                                                                                                    (ps := true)
                                                                                                    (pt := true)
                                                                                                    (Ew := nclose N)
                                                                                                    (Ew' := nclose N)
                                                                                                    (E0 :=
                                                                                                      (nclose N : CoPset) \
                                                                                                        (↑(stackN N) :
                                                                                                          CoPset))
                                                                                                    (E1 := nclose N)
                                                                                                    (n := n + 1)
                                                                                                    (P :=
                                                                                                      hinv_ownE
                                                                                                        (hhelp :=
                                                                                                          inferInstance)
                                                                                                        ⊤)
                                                                                                    (p := false)
                                                                                                    (i_s := _)
                                                                                                    (i_t := _))
                                                                                                (by exact
                                                                                                  Iris.Std.LawfulSet.subset_refl))
                                                                                            isplitl [HEclose3]
                                                                                            · iexact HEclose3
                                                                                            · iintro HE
                                                                                              iunfold
                                                                                                BI.intuitionisticallyIf
                                                                                                in HE
                                                                                              ieval
                                                                                                (simp only
                                                                                                  [Bool.false_eq_true,
                                                                                                    ↓reduceIte])
                                                                                                in HE
                                                                                              ihave ISTnested :
                                                                                                  IstHelp
                                                                                                    (hhelp :=
                                                                                                      inferInstance)
                                                                                                    iprop(
                                                                                                      IstEq
                                                                                                        (StackHelpM
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ) mn)
                                                                                                        STATE ∗
                                                                                                      IstEq
                                                                                                        (StackIM.MemA
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ) mn
                                                                                                            sp ★
                                                                                                          StackIM.SchI
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ) mn)
                                                                                                        STATE) ⊤ $$
                                                                                                  [HE IST]
                                                                                              · iunfold IstHelp
                                                                                                isplitl [HE]
                                                                                                · iexact HE
                                                                                                · iexact IST
                                                                                              ihave IST :=
                                                                                                (IstHelp_nested_equiv
                                                                                                  (IstEq
                                                                                                    (StackHelpM
                                                                                                      (Γ := Γ)
                                                                                                      («Σ» := «Σ»)
                                                                                                      (α := α)
                                                                                                      (β := β)
                                                                                                      (τ := τ) mn)
                                                                                                    STATE)
                                                                                                  (IstEq
                                                                                                    (StackIM.MemA
                                                                                                        (Γ := Γ)
                                                                                                        («Σ» := «Σ»)
                                                                                                        (α := α)
                                                                                                        (β := β)
                                                                                                        (τ := τ) mn
                                                                                                        sp ★
                                                                                                      StackIM.SchI
                                                                                                        (Γ := Γ)
                                                                                                        («Σ» := «Σ»)
                                                                                                        (α := α)
                                                                                                        (β := β)
                                                                                                        (τ := τ) mn)
                                                                                                    STATE) ⊤).mpr $$
                                                                                                  ISTnested
                                                                                              cNormT
                                                                                              iapply
                                                                                                (wsim_yield_namespace_ir
                                                                                                  (Γ := Γ)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ) N
                                                                                                  (g := g')
                                                                                                  (msk_s :=
                                                                                                    msk_scp
                                                                                                      (CRIS.HelpingOn.scopes
                                                                                                        mn)
                                                                                                      msk_true)
                                                                                                  (msk_t :=
                                                                                                    CFilter.msk_filter_out
                                                                                                      (Helping.exports
                                                                                                        mn)
                                                                                                      (msk_real
                                                                                                        (msk_scp
                                                                                                          CRIS.StackI.scopes
                                                                                                          msk_true)))
                                                                                                  (sp_s :=
                                                                                                    (∅ :
                                                                                                      specmap.{g+1}
                                                                                                        «Σ»))
                                                                                                  (sp_t :=
                                                                                                    (∅ :
                                                                                                      specmap.{g+1}
                                                                                                        «Σ»)))
                                                                                              · exact
                                                                                                  Iris.Std.lookup_empty
                                                                                              · exact
                                                                                                  Iris.Std.lookup_empty
                                                                                              · simp
                                                                                                  [CFilter.msk_filter_out,
                                                                                                    msk_real,
                                                                                                    msk_scp,
                                                                                                    msk_true,
                                                                                                    SchHdr.yield,
                                                                                                    fn_name,
                                                                                                    fnsig]
                                                                                                rw
                                                                                                  [bool_decide_eq_true]
                                                                                                exact
                                                                                                  StackIMCommon.sch_yield_not_mem_helping_exports
                                                                                                    mn
                                                                                              · isplitl [IST]
                                                                                                · iexact IST
                                                                                                · iintro IST
                                                                                                  ihave ISTnested :=
                                                                                                    (IstHelp_nested_equiv
                                                                                                      (IstEq
                                                                                                        (StackHelpM
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ) mn)
                                                                                                        STATE)
                                                                                                      (IstEq
                                                                                                        (StackIM.MemA
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ) mn
                                                                                                            sp ★
                                                                                                          StackIM.SchI
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ) mn)
                                                                                                        STATE) ⊤).mp $$
                                                                                                      IST
                                                                                                  iunfold IstHelp in ISTnested
                                                                                                  icases ISTnested with
                                                                                                    ⟨HE4, IST4⟩
                                                                                                  ihave Hacc4 :=
                                                                                                    (hinv_acc
                                                                                                      (Γ := Γ)
                                                                                                      («Σ» := «Σ»)
                                                                                                      (τ := τ)
                                                                                                      (α := α)
                                                                                                      (β := β)
                                                                                                      (Ew := nclose N)
                                                                                                      (E := nclose N)
                                                                                                      (F := ⊤)
                                                                                                      (N := stackN N)
                                                                                                      (γ := γh)
                                                                                                      (P :=
                                                                                                        syn_stack_inv
                                                                                                          N γs
                                                                                                          stackb
                                                                                                          stackofs)
                                                                                                      HstackN
                                                                                                      HstackTop
                                                                                                      (by exact
                                                                                                        Iris.Std.LawfulSet.subset_refl)) $$
                                                                                                      Hinv HE4
                                                                                                  iapply
                                                                                                    (Iris.ProofMode.elim_modal (io := .out)
                                                                                                      (self :=
                                                                                                        elim_fupd_wsim_simple
                                                                                                          (Γ := Γ)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (fl_s :=
                                                                                                            sandbox_fnsemmap
                                                                                                              (Mod.fnsems
                                                                                                                (StackIM.StackMMod
                                                                                                                  (Γ := Γ)
                                                                                                                  («Σ» := «Σ»)
                                                                                                                  (α := α)
                                                                                                                  (β := β)
                                                                                                                  (τ := τ) mn
                                                                                                                  sp)))
                                                                                                          (fl_t :=
                                                                                                            sandbox_fnsemmap
                                                                                                              (Mod.fnsems
                                                                                                                (StackIM.StackIMod
                                                                                                                  (Γ := Γ)
                                                                                                                  («Σ» := «Σ»)
                                                                                                                  (α := α)
                                                                                                                  (β := β)
                                                                                                                  (τ := τ) mn
                                                                                                                  sp)))
                                                                                                          (Ist :=
                                                                                                            Ist (Γ := Γ)
                                                                                                              («Σ» := «Σ»)
                                                                                                              (α := α)
                                                                                                              (β := β)
                                                                                                              (τ := τ) mn
                                                                                                              sp STATE)
                                                                                                          (R_s :=
                                                                                                            Any.t.{g+1} ×
                                                                                                              StackUnitMeta.{g})
                                                                                                          (R_t :=
                                                                                                            Any.t.{g+1})
                                                                                                          (g := g')
                                                                                                          (RR := _)
                                                                                                          (ps := true)
                                                                                                          (pt := true)
                                                                                                          (Ew := nclose N)
                                                                                                          (Ew' := nclose N)
                                                                                                          (E0 := nclose N)
                                                                                                          (E1 :=
                                                                                                            (nclose N : CoPset) \
                                                                                                              (↑(stackN N) :
                                                                                                                CoPset))
                                                                                                          (n := n + 1)
                                                                                                          (P := _)
                                                                                                          (p := false)
                                                                                                          (i_s := _)
                                                                                                          (i_t := _))
                                                                                                      (by exact
                                                                                                        Iris.Std.LawfulSet.subset_refl))
                                                                                                  isplitl [Hacc4]
                                                                                                  · iexact Hacc4
                                                                                                  · iintro Hopened4
                                                                                                    iunfold
                                                                                                      BI.intuitionisticallyIf
                                                                                                      in Hopened4
                                                                                                    ieval
                                                                                                      (simp only
                                                                                                        [Bool.false_eq_true,
                                                                                                          ↓reduceIte])
                                                                                                      in Hopened4
                                                                                                    icases Hopened4 with
                                                                                                      ⟨Hstack4,
                                                                                                        HEdiff4,
                                                                                                        Hclose4⟩
                                                                                                    ihave HstackInv4 :=
                                                                                                      (sl_red (β := β)
                                                                                                        (syn_stack_inv
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ)
                                                                                                          (n := n) N
                                                                                                          γs stackb
                                                                                                          stackofs)
                                                                                                        (stack_inv
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ) n N
                                                                                                          γs stackb
                                                                                                          stackofs)).mp $$
                                                                                                        Hstack4
                                                                                                    iunfold stack_inv in HstackInv4
                                                                                                    icases HstackInv4 as
                                                                                                      (stack_rep3)
                                                                                                      HstackInv4
                                                                                                    icases HstackInv4 as
                                                                                                      (offer_rep3)
                                                                                                      HstackInv4
                                                                                                    icases HstackInv4 as
                                                                                                      (l3) HstackInv4
                                                                                                    icases HstackInv4 with
                                                                                                      ⟨Hs3, «H↦3»,
                                                                                                        Hlist3,
                                                                                                        Hoffer3⟩
                                                                                                    icases Hoffer3 with
                                                                                                      ⟨HofferSlot3,
                                                                                                        HofferProp3⟩
                                                                                                    cStepsT
                                                                                                    letI cMaskPassClearOffer :
                                                                                                        CMaskPass
                                                                                                          (CFilter.msk_filter_out
                                                                                                            (Helping.exports mn)
                                                                                                            (msk_real
                                                                                                              (msk_scp
                                                                                                                CRIS.StackI.scopes
                                                                                                                msk_true)))
                                                                                                          (subevent
                                                                                                            (E := callE.{g+1})
                                                                                                            (F := crisE.{g+1}
                                                                                                              «Σ»)
                                                                                                            Any.t.{g+1}
                                                                                                            (callE.Call
                                                                                                              (fn_name
                                                                                                                MemHdr.store.{g+1})
                                                                                                              ((([Vptr
                                                                                                                    (stackb,
                                                                                                                      stackofs + 1),
                                                                                                                  Vint 0] :
                                                                                                                List val.{g+1})↑) :
                                                                                                                Any.t.{g+1}))) :=
                                                                                                      { eq := by
                                                                                                          simp
                                                                                                            [CFilter.msk_filter_out,
                                                                                                              msk_real,
                                                                                                              msk_scp,
                                                                                                              msk_true,
                                                                                                              MemHdr.store,
                                                                                                              fn_name,
                                                                                                              fnsig]
                                                                                                          rw [bool_decide_eq_true]
                                                                                                          exact
                                                                                                            StackIMCommon.mem_store_not_mem_helping_exports
                                                                                                              mn }
                                                                                                    replace_t
                                                                                                    all_goals
                                                                                                      try exact CProgNormT.eq
                                                                                                    have hMemClearOffer
                                                                                                        (k : Any.t.{g+1} →
                                                                                                          itree
                                                                                                            (crisE.{g+1}
                                                                                                              «Σ»)
                                                                                                            Any.t.{g+1}) :
                                                                                                        msim_call_tgt
                                                                                                            (fn_name
                                                                                                              MemHdr.store.{g+1})
                                                                                                            ((([Vptr
                                                                                                                  (stackb,
                                                                                                                    stackofs + 1),
                                                                                                                Vint 0] :
                                                                                                              List val.{g+1})↑) :
                                                                                                              Any.t.{g+1}) k =
                                                                                                          (x <-
                                                                                                              MemTactics.mem_call
                                                                                                                («Σ» := «Σ»)
                                                                                                                MemHdr.store.{g+1}
                                                                                                                [Vptr
                                                                                                                    (stackb,
                                                                                                                      stackofs + 1),
                                                                                                                  Vint 0] ;;
                                                                                                            k x) := by
                                                                                                      rfl
                                                                                                    rw [hMemClearOffer]
                                                                                                    iapply
                                                                                                      (MemTactics.wsim_mem_store
                                                                                                        (Γ := Γ)
                                                                                                        («Σ» := «Σ»)
                                                                                                        (α := α)
                                                                                                        (β := β)
                                                                                                        (τ := τ)
                                                                                                        (fl_s :=
                                                                                                          sandbox_fnsemmap
                                                                                                            (Mod.fnsems
                                                                                                              (StackIM.StackMMod
                                                                                                                (Γ := Γ)
                                                                                                                («Σ» := «Σ»)
                                                                                                                (α := α)
                                                                                                                (β := β)
                                                                                                                (τ := τ) mn
                                                                                                                sp)))
                                                                                                        (fl_t :=
                                                                                                          sandbox_fnsemmap
                                                                                                            (Mod.fnsems
                                                                                                              (StackIM.StackIMod
                                                                                                                (Γ := Γ)
                                                                                                                («Σ» := «Σ»)
                                                                                                                (α := α)
                                                                                                                (β := β)
                                                                                                                (τ := τ) mn
                                                                                                                sp)))
                                                                                                        (Ist :=
                                                                                                          Ist (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ) mn
                                                                                                            sp STATE)
                                                                                                        (RR := _)
                                                                                                        (ps := true)
                                                                                                        (pt := true)
                                                                                                        (sp := sp)
                                                                                                        (b := stackb)
                                                                                                        (ofs := stackofs + 1)
                                                                                                        (v := Vint 0)
                                                                                                        (v' := offer_rep3)
                                                                                                        (k_s := _)
                                                                                                        (k_t := _)
                                                                                                        (E1 := nclose N)
                                                                                                        (E2 :=
                                                                                                          (nclose N : CoPset) \
                                                                                                            (↑(stackN N) :
                                                                                                              CoPset))
                                                                                                        (grel := g')
                                                                                                        (msk :=
                                                                                                          CRIS.MemA.mask
                                                                                                            («Σ» := «Σ»))
                                                                                                        (StackIMCommon.stackI_fl_tgt_lookup_mem_store
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ) mn
                                                                                                          sp)
                                                                                                        (StackIMCommon.stack_memA_mask_img
                                                                                                          («Σ» := «Σ»))) $$
                                                                                                      HofferSlot3 [-]
                                                                                                    iintro HofferSlot3
                                                                                                    cStepsT
                                                                                                    ihave HstackClose4 :
                                                                                                        stack_inv
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ) n N
                                                                                                          γs stackb
                                                                                                          stackofs $$
                                                                                                        [Hs3 «H↦3»
                                                                                                          Hlist3
                                                                                                          HofferSlot3]
                                                                                                    · iunfold stack_inv
                                                                                                      iexists stack_rep3
                                                                                                      iexists
                                                                                                        (Vint 0 :
                                                                                                          val.{g+1})
                                                                                                      iexists l3
                                                                                                      isplitl [Hs3]
                                                                                                      · iexact Hs3
                                                                                                      · isplitl [«H↦3»]
                                                                                                        · iexact «H↦3»
                                                                                                        · isplitl [Hlist3]
                                                                                                          · iexact Hlist3
                                                                                                          · isplitl
                                                                                                              [HofferSlot3]
                                                                                                            · iexact
                                                                                                                HofferSlot3
                                                                                                            · ieval
                                                                                                                (simp
                                                                                                                  [is_offer])
                                                                                                              ipure_intro
                                                                                                              trivial
                                                                                                    ihave HstackBody4 :=
                                                                                                      (sl_red (β := β)
                                                                                                        (syn_stack_inv
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ)
                                                                                                          (n := n) N
                                                                                                          γs stackb
                                                                                                          stackofs)
                                                                                                        (stack_inv
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ) n N
                                                                                                          γs stackb
                                                                                                          stackofs)).mpr $$
                                                                                                        HstackClose4
                                                                                                    ihave HcloseStack4 :=
                                                                                                      BI.and_elim_l $$
                                                                                                        Hclose4
                                                                                                    ihave HEclose4 :=
                                                                                                      HcloseStack4 $$
                                                                                                        HstackBody4
                                                                                                        HEdiff4
                                                                                                    iapply
                                                                                                      (Iris.ProofMode.elim_modal (io := .out)
                                                                                                        (self :=
                                                                                                          elim_fupd_wsim_simple
                                                                                                            (Γ := Γ)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (fl_s :=
                                                                                                              sandbox_fnsemmap
                                                                                                                (Mod.fnsems
                                                                                                                  (StackIM.StackMMod
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ) mn
                                                                                                                    sp)))
                                                                                                            (fl_t :=
                                                                                                              sandbox_fnsemmap
                                                                                                                (Mod.fnsems
                                                                                                                  (StackIM.StackIMod
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ) mn
                                                                                                                    sp)))
                                                                                                            (Ist :=
                                                                                                              Ist (Γ := Γ)
                                                                                                                («Σ» := «Σ»)
                                                                                                                (α := α)
                                                                                                                (β := β)
                                                                                                                (τ := τ) mn
                                                                                                                sp STATE)
                                                                                                            (R_s :=
                                                                                                              Any.t.{g+1} ×
                                                                                                                StackUnitMeta.{g})
                                                                                                            (R_t :=
                                                                                                              Any.t.{g+1})
                                                                                                            (g := g')
                                                                                                            (RR := _)
                                                                                                            (ps := true)
                                                                                                            (pt := true)
                                                                                                            (Ew := nclose N)
                                                                                                            (Ew' := nclose N)
                                                                                                            (E0 :=
                                                                                                              (nclose N : CoPset) \
                                                                                                                (↑(stackN N) :
                                                                                                                  CoPset))
                                                                                                            (E1 := nclose N)
                                                                                                            (n := n + 1)
                                                                                                            (P :=
                                                                                                              hinv_ownE
                                                                                                                (hhelp :=
                                                                                                                  inferInstance)
                                                                                                                ⊤)
                                                                                                            (p := false)
                                                                                                            (i_s := _)
                                                                                                            (i_t := _))
                                                                                                        (by exact
                                                                                                          Iris.Std.LawfulSet.subset_refl))
                                                                                                    isplitl [HEclose4]
                                                                                                    · iexact HEclose4
                                                                                                    · iintro HE
                                                                                                      iunfold
                                                                                                        BI.intuitionisticallyIf
                                                                                                        in HE
                                                                                                      ieval
                                                                                                        (simp only
                                                                                                          [Bool.false_eq_true,
                                                                                                            ↓reduceIte])
                                                                                                        in HE
                                                                                                      ihave ISTnested :
                                                                                                          IstHelp
                                                                                                            (hhelp :=
                                                                                                              inferInstance)
                                                                                                            iprop(
                                                                                                              IstEq
                                                                                                                (StackHelpM
                                                                                                                  (Γ := Γ)
                                                                                                                  («Σ» := «Σ»)
                                                                                                                  (α := α)
                                                                                                                  (β := β)
                                                                                                                  (τ := τ) mn)
                                                                                                                STATE ∗
                                                                                                              IstEq
                                                                                                                (StackIM.MemA
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ) mn
                                                                                                                    sp ★
                                                                                                                  StackIM.SchI
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ) mn)
                                                                                                                STATE) ⊤ $$
                                                                                                          [HE IST4]
                                                                                                      · iunfold IstHelp
                                                                                                        isplitl [HE]
                                                                                                        · iexact HE
                                                                                                        · iexact IST4
                                                                                                      ihave IST :=
                                                                                                        (IstHelp_nested_equiv
                                                                                                          (IstEq
                                                                                                            (StackHelpM
                                                                                                              (Γ := Γ)
                                                                                                              («Σ» := «Σ»)
                                                                                                              (α := α)
                                                                                                              (β := β)
                                                                                                              (τ := τ) mn)
                                                                                                            STATE)
                                                                                                          (IstEq
                                                                                                            (StackIM.MemA
                                                                                                                (Γ := Γ)
                                                                                                                («Σ» := «Σ»)
                                                                                                                (α := α)
                                                                                                                (β := β)
                                                                                                                (τ := τ) mn
                                                                                                                sp ★
                                                                                                              StackIM.SchI
                                                                                                                (Γ := Γ)
                                                                                                                («Σ» := «Σ»)
                                                                                                                (α := α)
                                                                                                                (β := β)
                                                                                                                (τ := τ) mn)
                                                                                                            STATE) ⊤).mpr $$
                                                                                                          ISTnested
                                                                                                      cNormT
                                                                                                      iapply
                                                                                                        tac_wsim_yield_N_r.{g,
                                                                                                          g+2, g+2}
                                                                                                      · exact
                                                                                                          Iris.Std.lookup_empty
                                                                                                      · exact
                                                                                                          Iris.Std.lookup_empty
                                                                                                      · simp
                                                                                                          [CFilter.msk_filter_out,
                                                                                                            msk_real,
                                                                                                            msk_scp,
                                                                                                            msk_true,
                                                                                                            SchHdr.yield,
                                                                                                            fn_name,
                                                                                                            fnsig]
                                                                                                        rw
                                                                                                          [bool_decide_eq_true]
                                                                                                        exact
                                                                                                          StackIMCommon.sch_yield_not_mem_helping_exports
                                                                                                            mn
                                                                                                      · isplitl [IST]
                                                                                                        · iexact IST
                                                                                                        · iintro IST
                                                                                                          ihave ISTnested :=
                                                                                                            (IstHelp_nested_equiv
                                                                                                              (IstEq
                                                                                                                (StackHelpM
                                                                                                                  (Γ := Γ)
                                                                                                                  («Σ» := «Σ»)
                                                                                                                  (α := α)
                                                                                                                  (β := β)
                                                                                                                  (τ := τ) mn)
                                                                                                                STATE)
                                                                                                              (IstEq
                                                                                                                (StackIM.MemA
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ) mn
                                                                                                                    sp ★
                                                                                                                  StackIM.SchI
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ) mn)
                                                                                                                STATE) ⊤).mp $$
                                                                                                              IST
                                                                                                          iunfold IstHelp in ISTnested
                                                                                                          icases ISTnested with
                                                                                                            ⟨HE5, IST5⟩
                                                                                                          have HofferN :
                                                                                                              (↑(offerN N) :
                                                                                                                CoPset) ⊆
                                                                                                                (nclose N :
                                                                                                                  CoPset) := by
                                                                                                            exact
                                                                                                              nclose_subseteq
                                                                                                                N "offer"
                                                                                                          have HofferTop :
                                                                                                              (↑(offerN N) :
                                                                                                                CoPset) ⊆
                                                                                                                (⊤ : CoPset) := by
                                                                                                            intro i _
                                                                                                            exact CoPset.mem_full
                                                                                                          ihave Hacc5 :=
                                                                                                            (hinv_acc
                                                                                                              (Γ := Γ)
                                                                                                              («Σ» := «Σ»)
                                                                                                              (τ := τ)
                                                                                                              (α := α)
                                                                                                              (β := β)
                                                                                                              (Ew := nclose N)
                                                                                                              (E := nclose N)
                                                                                                              (F := ⊤)
                                                                                                              (N := offerN N)
                                                                                                              (γ := γi)
                                                                                                              (P :=
                                                                                                                syn_offer_inv
                                                                                                                  N γo
                                                                                                                  (offerb,
                                                                                                                    0)
                                                                                                                  req_id v
                                                                                                                  γs)
                                                                                                              HofferN
                                                                                                              HofferTop
                                                                                                              (by exact
                                                                                                                Iris.Std.LawfulSet.subset_refl)) $$
                                                                                                              Hoinv HE5
                                                                                                          iapply
                                                                                                            (Iris.ProofMode.elim_modal (io := .out)
                                                                                                              (self :=
                                                                                                                elim_fupd_wsim_simple
                                                                                                                  (Γ := Γ)
                                                                                                                  (α := α)
                                                                                                                  (β := β)
                                                                                                                  (fl_s :=
                                                                                                                    sandbox_fnsemmap
                                                                                                                      (Mod.fnsems
                                                                                                                        (StackIM.StackMMod
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ) mn
                                                                                                                          sp)))
                                                                                                                  (fl_t :=
                                                                                                                    sandbox_fnsemmap
                                                                                                                      (Mod.fnsems
                                                                                                                        (StackIM.StackIMod
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ) mn
                                                                                                                          sp)))
                                                                                                                  (Ist :=
                                                                                                                    Ist (Γ := Γ)
                                                                                                                      («Σ» := «Σ»)
                                                                                                                      (α := α)
                                                                                                                      (β := β)
                                                                                                                      (τ := τ) mn
                                                                                                                      sp STATE)
                                                                                                                  (R_s :=
                                                                                                                    Any.t.{g+1} ×
                                                                                                                      StackUnitMeta.{g})
                                                                                                                  (R_t :=
                                                                                                                    Any.t.{g+1})
                                                                                                                  (g := g')
                                                                                                                  (RR := _)
                                                                                                                  (ps := true)
                                                                                                                  (pt := true)
                                                                                                                  (Ew := nclose N)
                                                                                                                  (Ew' := nclose N)
                                                                                                                  (E0 := nclose N)
                                                                                                                  (E1 :=
                                                                                                                    (nclose N : CoPset) \
                                                                                                                      (↑(offerN N) :
                                                                                                                        CoPset))
                                                                                                                  (n := n + 1)
                                                                                                                  (P := _)
                                                                                                                  (p := false)
                                                                                                                  (i_s := _)
                                                                                                                  (i_t := _))
                                                                                                              (by exact
                                                                                                                Iris.Std.LawfulSet.subset_refl))
                                                                                                          isplitl [Hacc5]
                                                                                                          · iexact Hacc5
                                                                                                          · iintro Hopened5
                                                                                                            iunfold
                                                                                                              BI.intuitionisticallyIf
                                                                                                              in Hopened5
                                                                                                            ieval
                                                                                                              (simp only
                                                                                                                [Bool.false_eq_true,
                                                                                                                  ↓reduceIte])
                                                                                                              in Hopened5
                                                                                                            icases Hopened5 with
                                                                                                              ⟨HofferBody,
                                                                                                                HofferDiff,
                                                                                                                Hclose5⟩
                                                                                                            let CloseOffer : iProp «Σ» :=
                                                                                                              iprop(GTermSem.t
                                                                                                                  (β := β) n
                                                                                                                  (syn_offer_inv
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ)
                                                                                                                    (n := n) N
                                                                                                                    γo
                                                                                                                    (offerb, 0)
                                                                                                                    req_id v γs) -∗
                                                                                                                hinv_ownE
                                                                                                                    (hhelp := inferInstance)
                                                                                                                    ((⊤ : CoPset) \
                                                                                                                      nclose (offerN N)) -∗
                                                                                                                  uPred_fupd
                                                                                                                    (n + 1)
                                                                                                                    (nclose N)
                                                                                                                    ((nclose N : CoPset) \
                                                                                                                      nclose (offerN N))
                                                                                                                    (nclose N)
                                                                                                                    (hinv_ownE
                                                                                                                      (hhelp := inferInstance)
                                                                                                                      ⊤))
                                                                                                            ihave HcloseOffer :=
                                                                                                              BI.and_elim_l $$ Hclose5
                                                                                                            ihave HofferInv :=
                                                                                                              (sl_red (β := β)
                                                                                                                (syn_offer_inv
                                                                                                                  (Γ := Γ)
                                                                                                                  («Σ» := «Σ»)
                                                                                                                  (α := α)
                                                                                                                  (β := β)
                                                                                                                  (τ := τ)
                                                                                                                  (n := n) N
                                                                                                                  γo
                                                                                                                  (offerb, 0)
                                                                                                                  req_id v γs)
                                                                                                                (offer_inv
                                                                                                                  (Γ := Γ)
                                                                                                                  («Σ» := «Σ»)
                                                                                                                  N γo
                                                                                                                  (offerb, 0)
                                                                                                                  req_id v
                                                                                                                  γs)).mp $$
                                                                                                                HofferBody
                                                                                                            iunfold offer_inv in HofferInv
                                                                                                            icases HofferInv as
                                                                                                              (offerst) HofferInv
                                                                                                            icases HofferInv with
                                                                                                              ⟨Hofferst,
                                                                                                                HofferCase⟩
                                                                                                            ieval (simp) in Hofferst
                                                                                                            cStepsT
                                                                                                            letI cMaskPassOfferCas :
                                                                                                                CMaskPass
                                                                                                                  (CFilter.msk_filter_out
                                                                                                                    (Helping.exports mn)
                                                                                                                    (msk_real
                                                                                                                      (msk_scp
                                                                                                                        CRIS.StackI.scopes
                                                                                                                        msk_true)))
                                                                                                                  (subevent
                                                                                                                    (E := callE.{g+1})
                                                                                                                    (F := crisE.{g+1}
                                                                                                                      «Σ»)
                                                                                                                    Any.t.{g+1}
                                                                                                                    (callE.Call
                                                                                                                      (fn_name
                                                                                                                        MemHdr.cas.{g+1})
                                                                                                                      ((([Vptr
                                                                                                                            (offerb, 1),
                                                                                                                          Vint 0,
                                                                                                                          Vint 2] :
                                                                                                                        List val.{g+1})↑) :
                                                                                                                        Any.t.{g+1}))) :=
                                                                                                              { eq := by
                                                                                                                  simp
                                                                                                                    [CFilter.msk_filter_out,
                                                                                                                      msk_real,
                                                                                                                      msk_scp,
                                                                                                                      msk_true,
                                                                                                                      MemHdr.cas,
                                                                                                                      fn_name,
                                                                                                                      fnsig]
                                                                                                                  rw [bool_decide_eq_true]
                                                                                                                  exact
                                                                                                                    StackIMCommon.mem_cas_not_mem_helping_exports
                                                                                                                      mn }
                                                                                                            replace_t
                                                                                                            all_goals
                                                                                                              try exact CProgNormT.eq
                                                                                                            have hMemOfferCas
                                                                                                                (k : Any.t.{g+1} →
                                                                                                                  itree
                                                                                                                    (crisE.{g+1}
                                                                                                                      «Σ»)
                                                                                                                    Any.t.{g+1}) :
                                                                                                                msim_call_tgt
                                                                                                                    (fn_name
                                                                                                                      MemHdr.cas.{g+1})
                                                                                                                    ((([Vptr
                                                                                                                          (offerb, 1),
                                                                                                                        Vint 0,
                                                                                                                        Vint 2] :
                                                                                                                      List val.{g+1})↑) :
                                                                                                                      Any.t.{g+1}) k =
                                                                                                                  (x <-
                                                                                                                      MemTactics.mem_call
                                                                                                                        («Σ» := «Σ»)
                                                                                                                        MemHdr.cas.{g+1}
                                                                                                                        [Vptr
                                                                                                                            (offerb, 1),
                                                                                                                          Vint 0,
                                                                                                                          Vint 2] ;;
                                                                                                                    k x) := by
                                                                                                              rfl
                                                                                                            rw [hMemOfferCas]
                                                                                                            ihave Hstate0Dec :
                                                                                                                iprop(⌜offerst = 0⌝ ∨
                                                                                                                  ⌜offerst ≠ 0⌝)
                                                                                                            ·
                                                                                                              by_cases h : offerst = 0
                                                                                                              · ileft
                                                                                                                ipure_intro
                                                                                                                exact h
                                                                                                              · iright
                                                                                                                ipure_intro
                                                                                                                exact h
                                                                                                            ihave Hstate0Close :
                                                                                                                iprop((⌜offerst = 0⌝ ∗
                                                                                                                    CloseOffer) ∨
                                                                                                                  (⌜offerst ≠ 0⌝ ∗
                                                                                                                    CloseOffer)) $$
                                                                                                                [Hstate0Dec
                                                                                                                  HcloseOffer]
                                                                                                            · icases Hstate0Dec with
                                                                                                                (Hstate0 | Hstate0)
                                                                                                              · ileft
                                                                                                                isplitl [Hstate0]
                                                                                                                · iexact Hstate0
                                                                                                                · iexact HcloseOffer
                                                                                                              · iright
                                                                                                                isplitl [Hstate0]
                                                                                                                · iexact Hstate0
                                                                                                                · iexact HcloseOffer
                                                                                                            icases Hstate0Close with
                                                                                                              (⟨%Hstate0,
                                                                                                                  HcloseOffer0⟩ |
                                                                                                                ⟨%HstateNot0,
                                                                                                                  HcloseOfferN⟩)
                                                                                                            ·
                                                                                                              ieval
                                                                                                                (simp [Hstate0])
                                                                                                                in HofferCase Hofferst
                                                                                                              ihave HcasCtx :
                                                                                                                  iprop((GTermSem.t
                                                                                                                        (β := β) n
                                                                                                                        (syn_offer_inv
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ)
                                                                                                                          (n := n) N
                                                                                                                          γo
                                                                                                                          (offerb, 0)
                                                                                                                          req_id v γs) -∗
                                                                                                                      hinv_ownE
                                                                                                                          (hhelp := inferInstance)
                                                                                                                          ((⊤ : CoPset) \
                                                                                                                            nclose (offerN N)) -∗
                                                                                                                        uPred_fupd
                                                                                                                          (n + 1)
                                                                                                                          (nclose N)
                                                                                                                          ((nclose N : CoPset) \
                                                                                                                            nclose (offerN N))
                                                                                                                          (nclose N)
                                                                                                                          (hinv_ownE
                                                                                                                            (hhelp := inferInstance)
                                                                                                                            ⊤)) ∗
                                                                                                                    hinv_ownE
                                                                                                                        (hhelp := inferInstance)
                                                                                                                        ((⊤ : CoPset) \
                                                                                                                          nclose (offerN N)) ∗
                                                                                                                      (IstEq
                                                                                                                          (StackHelpM
                                                                                                                            (Γ := Γ)
                                                                                                                            («Σ» := «Σ»)
                                                                                                                            (α := α)
                                                                                                                            (β := β)
                                                                                                                            (τ := τ) mn)
                                                                                                                          STATE ∗
                                                                                                                        IstEq
                                                                                                                          (StackIM.MemA
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn
                                                                                                                              sp ★
                                                                                                                            StackIM.SchI
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn)
                                                                                                                          STATE)) $$
                                                                                                                  [HcloseOffer0
                                                                                                                    HofferDiff
                                                                                                                    IST5]
                                                                                                              · isplitl [HcloseOffer0]
                                                                                                                · iexact HcloseOffer0
                                                                                                                · isplitl [HofferDiff]
                                                                                                                  · iexact HofferDiff
                                                                                                                  · iexact IST5
                                                                                                              iapply
                                                                                                                (MemTactics.wsim_mem_cas
                                                                                                                  (Γ := Γ)
                                                                                                                  («Σ» := «Σ»)
                                                                                                                  (α := α)
                                                                                                                  (β := β)
                                                                                                                  (τ := τ)
                                                                                                                  (fl_s :=
                                                                                                                    sandbox_fnsemmap
                                                                                                                      (Mod.fnsems
                                                                                                                        (StackIM.StackMMod
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ) mn
                                                                                                                          sp)))
                                                                                                                  (fl_t :=
                                                                                                                    sandbox_fnsemmap
                                                                                                                      (Mod.fnsems
                                                                                                                        (StackIM.StackIMod
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ) mn
                                                                                                                          sp)))
                                                                                                                  (Ist :=
                                                                                                                    Ist (Γ := Γ)
                                                                                                                      («Σ» := «Σ»)
                                                                                                                      (α := α)
                                                                                                                      (β := β)
                                                                                                                      (τ := τ) mn
                                                                                                                      sp STATE)
                                                                                                                  (RR := _)
                                                                                                                  (ps := true)
                                                                                                                  (pt := true)
                                                                                                                  (sp := sp)
                                                                                                                  (b := offerb)
                                                                                                                  (ofs := 1)
                                                                                                                  (v :=
                                                                                                                    (Vint 0 :
                                                                                                                      val.{g+1}))
                                                                                                                  (v_old :=
                                                                                                                    (Vint 0 :
                                                                                                                      val.{g+1}))
                                                                                                                  (v_new :=
                                                                                                                    (Vint 2 :
                                                                                                                      val.{g+1}))
                                                                                                                  (succ := 1)
                                                                                                                  (E :=
                                                                                                                    iprop((GTermSem.t
                                                                                                                          (β := β) n
                                                                                                                          (syn_offer_inv
                                                                                                                            (Γ := Γ)
                                                                                                                            («Σ» := «Σ»)
                                                                                                                            (α := α)
                                                                                                                            (β := β)
                                                                                                                            (τ := τ)
                                                                                                                            (n := n) N
                                                                                                                            γo
                                                                                                                            (offerb, 0)
                                                                                                                            req_id v γs) -∗
                                                                                                                        hinv_ownE
                                                                                                                            (hhelp := inferInstance)
                                                                                                                            ((⊤ : CoPset) \
                                                                                                                              nclose (offerN N)) -∗
                                                                                                                          uPred_fupd
                                                                                                                            (n + 1)
                                                                                                                            (nclose N)
                                                                                                                            ((nclose N : CoPset) \
                                                                                                                              nclose (offerN N))
                                                                                                                            (nclose N)
                                                                                                                            (hinv_ownE
                                                                                                                              (hhelp := inferInstance)
                                                                                                                              ⊤)) ∗
                                                                                                                      hinv_ownE
                                                                                                                          (hhelp := inferInstance)
                                                                                                                          ((⊤ : CoPset) \
                                                                                                                            nclose (offerN N)) ∗
                                                                                                                        (IstEq
                                                                                                                            (StackHelpM
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn)
                                                                                                                            STATE ∗
                                                                                                                          IstEq
                                                                                                                            (StackIM.MemA
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn
                                                                                                                                sp ★
                                                                                                                              StackIM.SchI
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn)
                                                                                                                            STATE)))
                                                                                                                  (msk :=
                                                                                                                    CRIS.MemA.mask
                                                                                                                      («Σ» := «Σ»))
                                                                                                                  (k_s := _)
                                                                                                                  (k_t := _)
                                                                                                                  (E1 := nclose N)
                                                                                                                  (E2 :=
                                                                                                                    (nclose N : CoPset) \
                                                                                                                      (↑(offerN N) :
                                                                                                                        CoPset))
                                                                                                                  (grel := g')
                                                                                                                  (StackIMCommon.stackI_fl_tgt_lookup_mem_cas
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ) mn
                                                                                                                    sp)
                                                                                                                  (StackIMCommon.stack_memA_mask_img
                                                                                                                    («Σ» := «Σ»))
                                                                                                                  (by
                                                                                                                    simp
                                                                                                                      [MemA.compare_val])) $$
                                                                                                                Hofferst HcasCtx
                                                                                                              · iintro HcasCtx
                                                                                                                iintro !>
                                                                                                                iexists (1 : Qp)
                                                                                                                iexists (1 : Qp)
                                                                                                                iexists
                                                                                                                  (Vundef :
                                                                                                                    val.{g+1})
                                                                                                                iexists
                                                                                                                  (Vundef :
                                                                                                                    val.{g+1})
                                                                                                                unfold MemA.val_r
                                                                                                                dsimp
                                                                                                                isplit
                                                                                                                · ipure_intro
                                                                                                                  trivial
                                                                                                                · isplit
                                                                                                                  · ipure_intro
                                                                                                                    trivial
                                                                                                                  · iintro _
                                                                                                                    iintro !>
                                                                                                                    iexact HcasCtx
                                                                                                              iintro Hofferst
                                                                                                              iintro HcasCtx
                                                                                                              icases HcasCtx with
                                                                                                                ⟨HcloseOffer0,
                                                                                                                  HrestCtx⟩
                                                                                                              icases HrestCtx with
                                                                                                                ⟨HofferDiff,
                                                                                                                  IST5⟩
                                                                                                              ihave HafterCas :
                                                                                                                  iprop(((((CloseOffer ∗
                                                                                                                            GTermSem.t
                                                                                                                              (β := β) n
                                                                                                                              (syn_offer_inv
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ)
                                                                                                                                (n := n) N
                                                                                                                                γo
                                                                                                                                (offerb, 0)
                                                                                                                                req_id v γs)) ∗
                                                                                                                          hinv_ownE
                                                                                                                            (hhelp := inferInstance)
                                                                                                                            ((⊤ : CoPset) \
                                                                                                                              nclose (offerN N))) ∗
                                                                                                                        (mem_points_to_singleton
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (offerb, 0)
                                                                                                                              (DFrac.own (1 : Qp)) v ∗
                                                                                                                          HelpPend
                                                                                                                            (hhelp := inferInstance)
                                                                                                                            req_id (some N)
                                                                                                                            (stack_help_arg_sany
                                                                                                                              v γs))) ∗
                                                                                                                      (IstEq
                                                                                                                          (StackHelpM
                                                                                                                            (Γ := Γ)
                                                                                                                            («Σ» := «Σ»)
                                                                                                                            (α := α)
                                                                                                                            (β := β)
                                                                                                                            (τ := τ) mn)
                                                                                                                          STATE ∗
                                                                                                                        IstEq
                                                                                                                          (StackIM.MemA
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn
                                                                                                                              sp ★
                                                                                                                            StackIM.SchI
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn)
                                                                                                                          STATE))) $$ [-]
                                                                                                              · iframe
                                                                                                                iapply
                                                                                                                  (StackIMCommon.offer_inv_state_two
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ)
                                                                                                                    (n := n) N
                                                                                                                    γo
                                                                                                                    (offerb, 0)
                                                                                                                    req_id v γs)
                                                                                                                ieval (simp) in Hofferst
                                                                                                                ieval (simp)
                                                                                                                iframe
                                                                                                              have HcloseLaw :
                                                                                                                  iprop((CloseOffer ∗
                                                                                                                      GTermSem.t
                                                                                                                        (β := β) n
                                                                                                                        (syn_offer_inv
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ)
                                                                                                                          (n := n) N
                                                                                                                          γo
                                                                                                                          (offerb, 0)
                                                                                                                          req_id v γs)) ∗
                                                                                                                    hinv_ownE
                                                                                                                      (hhelp := inferInstance)
                                                                                                                      ((⊤ : CoPset) \
                                                                                                                        nclose (offerN N))) ⊢
                                                                                                                  uPred_fupd
                                                                                                                    (n + 1)
                                                                                                                    (nclose N)
                                                                                                                    ((nclose N : CoPset) \
                                                                                                                      nclose (offerN N))
                                                                                                                    (nclose N)
                                                                                                                    (hinv_ownE
                                                                                                                      (hhelp := inferInstance)
                                                                                                                      ⊤) := by
                                                                                                                dsimp [CloseOffer]
                                                                                                                exact
                                                                                                                  (sep_mono_left
                                                                                                                    wand_elim_left).trans
                                                                                                                    wand_elim_left
                                                                                                              icases HafterCas with
                                                                                                                ⟨⟨HcloseTrio,
                                                                                                                    HofferCase⟩,
                                                                                                                  IST5⟩
                                                                                                              ihave HEcloseOffer2 :=
                                                                                                                HcloseLaw $$ HcloseTrio
                                                                                                              icases HofferCase with
                                                                                                                ⟨HofferData,
                                                                                                                  Hpend⟩
                                                                                                              iapply
                                                                                                                (Iris.ProofMode.elim_modal (io := .out)
                                                                                                                  (self :=
                                                                                                                    elim_fupd_wsim_simple
                                                                                                                      (Γ := Γ)
                                                                                                                      (α := α)
                                                                                                                      (β := β)
                                                                                                                      (fl_s :=
                                                                                                                        sandbox_fnsemmap
                                                                                                                          (Mod.fnsems
                                                                                                                            (StackIM.StackMMod
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn
                                                                                                                              sp)))
                                                                                                                      (fl_t :=
                                                                                                                        sandbox_fnsemmap
                                                                                                                          (Mod.fnsems
                                                                                                                            (StackIM.StackIMod
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn
                                                                                                                              sp)))
                                                                                                                      (Ist :=
                                                                                                                        Ist (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ) mn
                                                                                                                          sp STATE)
                                                                                                                      (R_s :=
                                                                                                                        Any.t.{g+1} ×
                                                                                                                          StackUnitMeta.{g})
                                                                                                                      (R_t :=
                                                                                                                        Any.t.{g+1})
                                                                                                                      (g := g')
                                                                                                                      (RR := _)
                                                                                                                      (ps := true)
                                                                                                                      (pt := true)
                                                                                                                      (Ew := nclose N)
                                                                                                                      (Ew' := nclose N)
                                                                                                                      (E0 :=
                                                                                                                        (nclose N : CoPset) \
                                                                                                                          (↑(offerN N) :
                                                                                                                            CoPset))
                                                                                                                      (E1 := nclose N)
                                                                                                                      (n := n + 1)
                                                                                                                      (P :=
                                                                                                                        hinv_ownE
                                                                                                                          (hhelp :=
                                                                                                                            inferInstance)
                                                                                                                          ⊤)
                                                                                                                      (p := false)
                                                                                                                      (i_s := _)
                                                                                                                      (i_t := _))
                                                                                                                  (by exact
                                                                                                                    Iris.Std.LawfulSet.subset_refl))
                                                                                                              isplitl [HEcloseOffer2]
                                                                                                              · iexact HEcloseOffer2
                                                                                                              · iintro HE
                                                                                                                iunfold
                                                                                                                  BI.intuitionisticallyIf
                                                                                                                  in HE
                                                                                                                ieval
                                                                                                                  (simp only
                                                                                                                    [Bool.false_eq_true,
                                                                                                                      ↓reduceIte])
                                                                                                                  in HE
                                                                                                                ihave ISTnested :
                                                                                                                    IstHelp
                                                                                                                      (hhelp :=
                                                                                                                        inferInstance)
                                                                                                                      iprop(
                                                                                                                        IstEq
                                                                                                                          (StackHelpM
                                                                                                                            (Γ := Γ)
                                                                                                                            («Σ» := «Σ»)
                                                                                                                            (α := α)
                                                                                                                            (β := β)
                                                                                                                            (τ := τ) mn)
                                                                                                                          STATE ∗
                                                                                                                        IstEq
                                                                                                                          (StackIM.MemA
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn
                                                                                                                              sp ★
                                                                                                                            StackIM.SchI
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn)
                                                                                                                          STATE) ⊤ $$
                                                                                                                    [HE IST5]
                                                                                                                · iunfold IstHelp
                                                                                                                  isplitl [HE]
                                                                                                                  · iexact HE
                                                                                                                  · iexact IST5
                                                                                                                ihave IST :=
                                                                                                                  (IstHelp_nested_equiv
                                                                                                                    (IstEq
                                                                                                                      (StackHelpM
                                                                                                                        (Γ := Γ)
                                                                                                                        («Σ» := «Σ»)
                                                                                                                        (α := α)
                                                                                                                        (β := β)
                                                                                                                        (τ := τ) mn)
                                                                                                                      STATE)
                                                                                                                    (IstEq
                                                                                                                      (StackIM.MemA
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ) mn
                                                                                                                          sp ★
                                                                                                                        StackIM.SchI
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ) mn)
                                                                                                                      STATE) ⊤).mpr $$
                                                                                                                    ISTnested
                                                                                                                cNormT
                                                                                                                iapply
                                                                                                                  tac_wsim_yield_N_r.{g,
                                                                                                                    g+2, g+2}
                                                                                                                · exact
                                                                                                                    Iris.Std.lookup_empty
                                                                                                                · exact
                                                                                                                    Iris.Std.lookup_empty
                                                                                                                · simp
                                                                                                                    [CFilter.msk_filter_out,
                                                                                                                      msk_real,
                                                                                                                      msk_scp,
                                                                                                                      msk_true,
                                                                                                                      SchHdr.yield,
                                                                                                                      fn_name,
                                                                                                                      fnsig]
                                                                                                                  rw
                                                                                                                    [bool_decide_eq_true]
                                                                                                                  exact
                                                                                                                    StackIMCommon.sch_yield_not_mem_helping_exports
                                                                                                                      mn
                                                                                                                · isplitl [IST]
                                                                                                                  · iexact IST
                                                                                                                  · iintro IST
                                                                                                                    cStepsT
                                                                                                                    letI cMaskPassOfferCmp0 :
                                                                                                                        CMaskPass
                                                                                                                          (CFilter.msk_filter_out
                                                                                                                            (Helping.exports mn)
                                                                                                                            (msk_real
                                                                                                                              (msk_scp
                                                                                                                                CRIS.StackI.scopes
                                                                                                                                msk_true)))
                                                                                                                          (subevent
                                                                                                                            (E := callE.{g+1})
                                                                                                                            (F := crisE.{g+1}
                                                                                                                              «Σ»)
                                                                                                                            Any.t.{g+1}
                                                                                                                            (callE.Call
                                                                                                                              (fn_name
                                                                                                                                MemHdr.cmp.{g+1})
                                                                                                                              ((([Vint 0,
                                                                                                                                    Vint 0] :
                                                                                                                                List val.{g+1})↑) :
                                                                                                                                Any.t.{g+1}))) :=
                                                                                                                      { eq := by
                                                                                                                          simp
                                                                                                                            [CFilter.msk_filter_out,
                                                                                                                              msk_real,
                                                                                                                              msk_scp,
                                                                                                                              msk_true,
                                                                                                                              MemHdr.cmp,
                                                                                                                              fn_name,
                                                                                                                              fnsig]
                                                                                                                          rw
                                                                                                                            [bool_decide_eq_true]
                                                                                                                          exact
                                                                                                                            StackIMCommon.mem_cmp_not_mem_helping_exports
                                                                                                                              mn }
                                                                                                                    replace_t
                                                                                                                    all_goals
                                                                                                                      try exact CProgNormT.eq
                                                                                                                    have hMemOfferCmp0
                                                                                                                        (k : Any.t.{g+1} →
                                                                                                                          itree
                                                                                                                            (crisE.{g+1}
                                                                                                                              «Σ»)
                                                                                                                            Any.t.{g+1}) :
                                                                                                                        msim_call_tgt
                                                                                                                            (fn_name
                                                                                                                              MemHdr.cmp.{g+1})
                                                                                                                            ((([Vint 0,
                                                                                                                                  Vint 0] :
                                                                                                                              List val.{g+1})↑) :
                                                                                                                              Any.t.{g+1}) k =
                                                                                                                          (x <-
                                                                                                                              MemTactics.mem_call
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                MemHdr.cmp.{g+1}
                                                                                                                                [Vint 0,
                                                                                                                                  Vint 0] ;;
                                                                                                                            k x) := by
                                                                                                                      rfl
                                                                                                                    rw [hMemOfferCmp0]
                                                                                                                    iapply
                                                                                                                      (MemTactics.wsim_mem_cmp_int
                                                                                                                        (Γ := Γ)
                                                                                                                        («Σ» := «Σ»)
                                                                                                                        (α := α)
                                                                                                                        (β := β)
                                                                                                                        (τ := τ)
                                                                                                                        (fl_s :=
                                                                                                                          sandbox_fnsemmap
                                                                                                                            (Mod.fnsems
                                                                                                                              (StackIM.StackMMod
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn
                                                                                                                                sp)))
                                                                                                                        (fl_t :=
                                                                                                                          sandbox_fnsemmap
                                                                                                                            (Mod.fnsems
                                                                                                                              (StackIM.StackIMod
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn
                                                                                                                                sp)))
                                                                                                                        (Ist :=
                                                                                                                          Ist (Γ := Γ)
                                                                                                                            («Σ» := «Σ»)
                                                                                                                            (α := α)
                                                                                                                            (β := β)
                                                                                                                            (τ := τ) mn
                                                                                                                            sp STATE)
                                                                                                                        (RR := _)
                                                                                                                        (ps := true)
                                                                                                                        (pt := true)
                                                                                                                        (sp := sp)
                                                                                                                        (n1 := 0)
                                                                                                                        (n2 := 0)
                                                                                                                        (msk :=
                                                                                                                          CRIS.MemA.mask
                                                                                                                            («Σ» := «Σ»))
                                                                                                                        (k_s := _)
                                                                                                                        (k_t := _)
                                                                                                                        (E1 := nclose N)
                                                                                                                        (E2 := nclose N)
                                                                                                                        (grel := g')
                                                                                                                        (StackIMCommon.stackI_fl_tgt_lookup_mem_cmp
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ) mn
                                                                                                                          sp)
                                                                                                                        (StackIMCommon.stack_memA_mask_img
                                                                                                                          («Σ» := «Σ»)))
                                                                                                                    letI hOfferCmpRet1 :
                                                                                                                        COptionNorm
                                                                                                                          (Any.downcast
                                                                                                                            (T :=
                                                                                                                              val.{g+1})
                                                                                                                            ((((Vint 1 :
                                                                                                                                val.{g+1})↑) :
                                                                                                                              Any.t.{g+1})))
                                                                                                                          (some
                                                                                                                            (Vint 1 :
                                                                                                                              val.{g+1})) :=
                                                                                                                      ⟨Any.upcast_downcast
                                                                                                                        (Vint 1 :
                                                                                                                          val.{g+1})⟩
                                                                                                                    cStepsT
                                                                                                                    _atomicRewriteT (simp)
                                                                                                                    cStepsT
                                                                                                                    simp [ITree.on_left]
                                                                                                                    have CIHloop := CIH req_id
                                                                                                                    simp [StackI.push,
                                                                                                                      StackI._push,
                                                                                                                      ITree.on_left]
                                                                                                                      at CIHloop
                                                                                                                    simp only [SRed.ret, SBRed.ret, hArgs.eq] at CIHloop
                                                                                                                    cByCoind CIHloop
                                                                                                                    iassumption
                                                                                                            ·
                                                                                                              ihave Hstate1Dec :
                                                                                                                  iprop(⌜offerst = 1⌝ ∨
                                                                                                                    ⌜offerst ≠ 1⌝)
                                                                                                              · by_cases h : offerst = 1
                                                                                                                · ileft
                                                                                                                  ipure_intro
                                                                                                                  exact h
                                                                                                                · iright
                                                                                                                  ipure_intro
                                                                                                                  exact h
                                                                                                              ihave Hstate1Close :
                                                                                                                  iprop((⌜offerst = 1⌝ ∗
                                                                                                                      CloseOffer) ∨
                                                                                                                    (⌜offerst ≠ 1⌝ ∗
                                                                                                                      CloseOffer)) $$
                                                                                                                  [Hstate1Dec
                                                                                                                    HcloseOfferN]
                                                                                                              · icases Hstate1Dec with
                                                                                                                  (Hstate1 | Hstate1)
                                                                                                                · ileft
                                                                                                                  isplitl [Hstate1]
                                                                                                                  · iexact Hstate1
                                                                                                                  · iexact HcloseOfferN
                                                                                                                · iright
                                                                                                                  isplitl [Hstate1]
                                                                                                                  · iexact Hstate1
                                                                                                                  · iexact HcloseOfferN
                                                                                                              icases Hstate1Close with
                                                                                                                (⟨%Hstate1,
                                                                                                                    HcloseOffer1⟩ |
                                                                                                                  ⟨%HstateNot1,
                                                                                                                    HcloseOfferNot1⟩)
                                                                                                              · ieval
                                                                                                                  (simp [HstateNot0,
                                                                                                                    Hstate1])
                                                                                                                  in HofferCase Hofferst
                                                                                                                ihave #Hdone := HofferCase
                                                                                                                ihave HcasCtx1 :
                                                                                                                    iprop(CloseOffer ∗
                                                                                                                      hinv_ownE
                                                                                                                          (hhelp := inferInstance)
                                                                                                                          ((⊤ : CoPset) \
                                                                                                                            nclose (offerN N)) ∗
                                                                                                                        (IstEq
                                                                                                                            (StackHelpM
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn)
                                                                                                                            STATE ∗
                                                                                                                          IstEq
                                                                                                                            (StackIM.MemA
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn sp ★
                                                                                                                              StackIM.SchI
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn)
                                                                                                                            STATE)) $$
                                                                                                                  [HcloseOffer1
                                                                                                                    HofferDiff
                                                                                                                    IST5]
                                                                                                                · isplitl [HcloseOffer1]
                                                                                                                  · iexact HcloseOffer1
                                                                                                                  · isplitl [HofferDiff]
                                                                                                                    · iexact HofferDiff
                                                                                                                    · iexact IST5
                                                                                                                iapply
                                                                                                                  (MemTactics.wsim_mem_cas
                                                                                                                    (Γ := Γ)
                                                                                                                    («Σ» := «Σ»)
                                                                                                                    (α := α)
                                                                                                                    (β := β)
                                                                                                                    (τ := τ)
                                                                                                                    (fl_s := sandbox_fnsemmap
                                                                                                                      (Mod.fnsems
                                                                                                                        (StackIM.StackMMod
                                                                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                                                                          (α := α) (β := β)
                                                                                                                          (τ := τ) mn sp)))
                                                                                                                    (fl_t := sandbox_fnsemmap
                                                                                                                      (Mod.fnsems
                                                                                                                        (StackIM.StackIMod
                                                                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                                                                          (α := α) (β := β)
                                                                                                                          (τ := τ) mn sp)))
                                                                                                                    (Ist := Ist
                                                                                                                      (Γ := Γ) («Σ» := «Σ»)
                                                                                                                      (α := α) (β := β)
                                                                                                                      (τ := τ) mn sp STATE)
                                                                                                                    (RR := _)
                                                                                                                    (ps := true)
                                                                                                                    (pt := true)
                                                                                                                    (sp := sp)
                                                                                                                    (b := offerb)
                                                                                                                    (ofs := 1)
                                                                                                                    (v := (Vint 1 : val.{g+1}))
                                                                                                                    (v_old := (Vint 0 : val.{g+1}))
                                                                                                                    (v_new := (Vint 2 : val.{g+1}))
                                                                                                                    (succ := 0)
                                                                                                                    (E := iprop(CloseOffer ∗
                                                                                                                      hinv_ownE
                                                                                                                          (hhelp := inferInstance)
                                                                                                                          ((⊤ : CoPset) \
                                                                                                                            nclose (offerN N)) ∗
                                                                                                                        (IstEq
                                                                                                                            (StackHelpM
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn)
                                                                                                                            STATE ∗
                                                                                                                          IstEq
                                                                                                                            (StackIM.MemA
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn sp ★
                                                                                                                              StackIM.SchI
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn)
                                                                                                                            STATE)))
                                                                                                                    (msk := CRIS.MemA.mask
                                                                                                                      («Σ» := «Σ»))
                                                                                                                    (k_s := _)
                                                                                                                    (k_t := _)
                                                                                                                    (E1 := nclose N)
                                                                                                                    (E2 := (nclose N : CoPset) \
                                                                                                                      (↑(offerN N) : CoPset))
                                                                                                                    (grel := g')
                                                                                                                    (StackIMCommon.stackI_fl_tgt_lookup_mem_cas
                                                                                                                      (Γ := Γ) («Σ» := «Σ»)
                                                                                                                      (α := α) (β := β)
                                                                                                                      (τ := τ) mn sp)
                                                                                                                    (StackIMCommon.stack_memA_mask_img
                                                                                                                      («Σ» := «Σ»))
                                                                                                                    (by simp [MemA.compare_val])) $$
                                                                                                                  Hofferst HcasCtx1
                                                                                                                · iintro HcasCtx1
                                                                                                                  iintro !>
                                                                                                                  iexists (1 : Qp)
                                                                                                                  iexists (1 : Qp)
                                                                                                                  iexists (Vundef : val.{g+1})
                                                                                                                  iexists (Vundef : val.{g+1})
                                                                                                                  unfold MemA.val_r
                                                                                                                  dsimp
                                                                                                                  isplit
                                                                                                                  · ipure_intro
                                                                                                                    trivial
                                                                                                                  · isplit
                                                                                                                    · ipure_intro
                                                                                                                      trivial
                                                                                                                    · iintro _
                                                                                                                      iintro !>
                                                                                                                      iexact HcasCtx1
                                                                                                                iintro Hofferst
                                                                                                                iintro HcasCtx1
                                                                                                                icases HcasCtx1 with
                                                                                                                  ⟨HcloseOffer1,
                                                                                                                    HrestCtx1⟩
                                                                                                                icases HrestCtx1 with
                                                                                                                  ⟨HofferDiff,
                                                                                                                    IST5⟩
                                                                                                                ihave HafterCas1 :
                                                                                                                    iprop((((CloseOffer ∗
                                                                                                                              GTermSem.t
                                                                                                                                (β := β) n
                                                                                                                                (syn_offer_inv
                                                                                                                                  (Γ := Γ)
                                                                                                                                  («Σ» := «Σ»)
                                                                                                                                  (α := α)
                                                                                                                                  (β := β)
                                                                                                                                  (τ := τ)
                                                                                                                                  (n := n) N γo
                                                                                                                                  (offerb, 0)
                                                                                                                                  req_id v γs)) ∗
                                                                                                                            hinv_ownE
                                                                                                                              (hhelp := inferInstance)
                                                                                                                              ((⊤ : CoPset) \
                                                                                                                                nclose (offerN N))) ∗
                                                                                                                          (IstEq
                                                                                                                              (StackHelpM
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn)
                                                                                                                              STATE ∗
                                                                                                                            IstEq
                                                                                                                              (StackIM.MemA
                                                                                                                                  (Γ := Γ)
                                                                                                                                  («Σ» := «Σ»)
                                                                                                                                  (α := α)
                                                                                                                                  (β := β)
                                                                                                                                  (τ := τ) mn sp ★
                                                                                                                                StackIM.SchI
                                                                                                                                  (Γ := Γ)
                                                                                                                                  («Σ» := «Σ»)
                                                                                                                                  (α := α)
                                                                                                                                  (β := β)
                                                                                                                                  (τ := τ) mn)
                                                                                                                              STATE))) $$ [-]
                                                                                                                · iframe
                                                                                                                  iapply
                                                                                                                    (StackIMCommon.offer_inv_state_one
                                                                                                                      (Γ := Γ)
                                                                                                                      («Σ» := «Σ»)
                                                                                                                      (α := α)
                                                                                                                      (β := β)
                                                                                                                      (τ := τ)
                                                                                                                      (n := n) N γo
                                                                                                                      (offerb, 0)
                                                                                                                      req_id v γs)
                                                                                                                  ieval (simp) in Hofferst
                                                                                                                  ieval (simp)
                                                                                                                  iframe
                                                                                                                  iassumption
                                                                                                                have HcloseLaw1 :
                                                                                                                    iprop((CloseOffer ∗
                                                                                                                        GTermSem.t
                                                                                                                          (β := β) n
                                                                                                                          (syn_offer_inv
                                                                                                                            (Γ := Γ)
                                                                                                                            («Σ» := «Σ»)
                                                                                                                            (α := α)
                                                                                                                            (β := β)
                                                                                                                            (τ := τ)
                                                                                                                            (n := n) N γo
                                                                                                                            (offerb, 0)
                                                                                                                            req_id v γs)) ∗
                                                                                                                      hinv_ownE
                                                                                                                        (hhelp := inferInstance)
                                                                                                                        ((⊤ : CoPset) \
                                                                                                                          nclose (offerN N))) ⊢
                                                                                                                    uPred_fupd
                                                                                                                      (n + 1)
                                                                                                                      (nclose N)
                                                                                                                      ((nclose N : CoPset) \
                                                                                                                        nclose (offerN N))
                                                                                                                      (nclose N)
                                                                                                                      (hinv_ownE
                                                                                                                        (hhelp := inferInstance)
                                                                                                                        ⊤) := by
                                                                                                                  dsimp [CloseOffer]
                                                                                                                  exact
                                                                                                                    (sep_mono_left
                                                                                                                      wand_elim_left).trans
                                                                                                                      wand_elim_left
                                                                                                                icases HafterCas1 with
                                                                                                                  ⟨HcloseTrio1,
                                                                                                                    IST5⟩
                                                                                                                ihave HEcloseOffer1 :=
                                                                                                                  HcloseLaw1 $$ HcloseTrio1
                                                                                                                iapply
                                                                                                                  (Iris.ProofMode.elim_modal (io := .out)
                                                                                                                    (self :=
                                                                                                                      elim_fupd_wsim_simple
                                                                                                                        (Γ := Γ)
                                                                                                                        (α := α)
                                                                                                                        (β := β)
                                                                                                                        (fl_s := sandbox_fnsemmap
                                                                                                                          (Mod.fnsems
                                                                                                                            (StackIM.StackMMod
                                                                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                                                                              (α := α) (β := β)
                                                                                                                              (τ := τ) mn sp)))
                                                                                                                        (fl_t := sandbox_fnsemmap
                                                                                                                          (Mod.fnsems
                                                                                                                            (StackIM.StackIMod
                                                                                                                              (Γ := Γ) («Σ» := «Σ»)
                                                                                                                              (α := α) (β := β)
                                                                                                                              (τ := τ) mn sp)))
                                                                                                                        (Ist := Ist
                                                                                                                          (Γ := Γ) («Σ» := «Σ»)
                                                                                                                          (α := α) (β := β)
                                                                                                                          (τ := τ) mn sp STATE)
                                                                                                                        (R_s := Any.t.{g+1} ×
                                                                                                                          StackUnitMeta.{g})
                                                                                                                        (R_t := Any.t.{g+1})
                                                                                                                        (g := g')
                                                                                                                        (RR := _)
                                                                                                                        (ps := true)
                                                                                                                        (pt := true)
                                                                                                                        (Ew := nclose N)
                                                                                                                        (Ew' := nclose N)
                                                                                                                        (E0 := (nclose N : CoPset) \
                                                                                                                          (↑(offerN N) : CoPset))
                                                                                                                        (E1 := nclose N)
                                                                                                                        (n := n + 1)
                                                                                                                        (P := hinv_ownE
                                                                                                                          (hhelp := inferInstance) ⊤)
                                                                                                                        (p := false)
                                                                                                                        (i_s := _)
                                                                                                                        (i_t := _))
                                                                                                                    (by exact
                                                                                                                      Iris.Std.LawfulSet.subset_refl))
                                                                                                                isplitl [HEcloseOffer1]
                                                                                                                · iexact HEcloseOffer1
                                                                                                                · iintro HE
                                                                                                                  iunfold
                                                                                                                    BI.intuitionisticallyIf
                                                                                                                    in HE
                                                                                                                  ieval
                                                                                                                    (simp only
                                                                                                                      [Bool.false_eq_true,
                                                                                                                        ↓reduceIte])
                                                                                                                    in HE
                                                                                                                  ihave ISTnested1 :
                                                                                                                      IstHelp
                                                                                                                        (hhelp := inferInstance)
                                                                                                                        iprop(
                                                                                                                          IstEq
                                                                                                                            (StackHelpM
                                                                                                                              (Γ := Γ)
                                                                                                                              («Σ» := «Σ»)
                                                                                                                              (α := α)
                                                                                                                              (β := β)
                                                                                                                              (τ := τ) mn)
                                                                                                                            STATE ∗
                                                                                                                          IstEq
                                                                                                                            (StackIM.MemA
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn sp ★
                                                                                                                              StackIM.SchI
                                                                                                                                (Γ := Γ)
                                                                                                                                («Σ» := «Σ»)
                                                                                                                                (α := α)
                                                                                                                                (β := β)
                                                                                                                                (τ := τ) mn)
                                                                                                                            STATE) ⊤ $$
                                                                                                                      [HE IST5]
                                                                                                                  · iunfold IstHelp
                                                                                                                    isplitl [HE]
                                                                                                                    · iexact HE
                                                                                                                    · iexact IST5
                                                                                                                  ihave IST :=
                                                                                                                    (IstHelp_nested_equiv
                                                                                                                      (IstEq
                                                                                                                        (StackHelpM
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ) mn)
                                                                                                                        STATE)
                                                                                                                      (IstEq
                                                                                                                        (StackIM.MemA
                                                                                                                            (Γ := Γ)
                                                                                                                            («Σ» := «Σ»)
                                                                                                                            (α := α)
                                                                                                                            (β := β)
                                                                                                                            (τ := τ) mn sp ★
                                                                                                                          StackIM.SchI
                                                                                                                            (Γ := Γ)
                                                                                                                            («Σ» := «Σ»)
                                                                                                                            (α := α)
                                                                                                                            (β := β)
                                                                                                                            (τ := τ) mn)
                                                                                                                        STATE) ⊤).mpr $$
                                                                                                                      ISTnested1
                                                                                                                  cNormT
                                                                                                                  iapply
                                                                                                                    tac_wsim_yield_N_r.{g,
                                                                                                                      g+2, g+2}
                                                                                                                  · exact Iris.Std.lookup_empty
                                                                                                                  · exact Iris.Std.lookup_empty
                                                                                                                  · simp
                                                                                                                      [CFilter.msk_filter_out,
                                                                                                                        msk_real,
                                                                                                                        msk_scp,
                                                                                                                        msk_true,
                                                                                                                        SchHdr.yield,
                                                                                                                        fn_name,
                                                                                                                        fnsig]
                                                                                                                    rw [bool_decide_eq_true]
                                                                                                                    exact
                                                                                                                      StackIMCommon.sch_yield_not_mem_helping_exports
                                                                                                                        mn
                                                                                                                  · isplitl [IST]
                                                                                                                    · iexact IST
                                                                                                                    · iintro IST
                                                                                                                      cStepsT
                                                                                                                      letI cMaskPassOfferCmp1 :
                                                                                                                          CMaskPass
                                                                                                                            (CFilter.msk_filter_out
                                                                                                                              (Helping.exports mn)
                                                                                                                              (msk_real
                                                                                                                                (msk_scp
                                                                                                                                  CRIS.StackI.scopes
                                                                                                                                  msk_true)))
                                                                                                                            (subevent
                                                                                                                              (E := callE.{g+1})
                                                                                                                              (F := crisE.{g+1} «Σ»)
                                                                                                                              Any.t.{g+1}
                                                                                                                              (callE.Call
                                                                                                                                (fn_name MemHdr.cmp.{g+1})
                                                                                                                                ((([Vint 0,
                                                                                                                                      Vint 1] :
                                                                                                                                  List val.{g+1})↑) :
                                                                                                                                  Any.t.{g+1}))) :=
                                                                                                                        { eq := by
                                                                                                                            simp
                                                                                                                              [CFilter.msk_filter_out,
                                                                                                                                msk_real,
                                                                                                                                msk_scp,
                                                                                                                                msk_true,
                                                                                                                                MemHdr.cmp,
                                                                                                                                fn_name,
                                                                                                                                fnsig]
                                                                                                                            rw [bool_decide_eq_true]
                                                                                                                            exact
                                                                                                                              StackIMCommon.mem_cmp_not_mem_helping_exports
                                                                                                                                mn }
                                                                                                                      replace_t
                                                                                                                      all_goals
                                                                                                                        try exact CProgNormT.eq
                                                                                                                      have hMemOfferCmp1
                                                                                                                          (k : Any.t.{g+1} →
                                                                                                                            itree
                                                                                                                              (crisE.{g+1} «Σ»)
                                                                                                                              Any.t.{g+1}) :
                                                                                                                          msim_call_tgt
                                                                                                                              (fn_name MemHdr.cmp.{g+1})
                                                                                                                              ((([Vint 0,
                                                                                                                                    Vint 1] :
                                                                                                                                List val.{g+1})↑) :
                                                                                                                                Any.t.{g+1}) k =
                                                                                                                            (x <-
                                                                                                                                MemTactics.mem_call
                                                                                                                                  («Σ» := «Σ»)
                                                                                                                                  MemHdr.cmp.{g+1}
                                                                                                                                  [Vint 0, Vint 1] ;;
                                                                                                                              k x) := by
                                                                                                                        rfl
                                                                                                                      rw [hMemOfferCmp1]
                                                                                                                      iapply
                                                                                                                        (MemTactics.wsim_mem_cmp_int
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ)
                                                                                                                          (fl_s := sandbox_fnsemmap
                                                                                                                            (Mod.fnsems
                                                                                                                              (StackIM.StackMMod
                                                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                                                (α := α) (β := β)
                                                                                                                                (τ := τ) mn sp)))
                                                                                                                          (fl_t := sandbox_fnsemmap
                                                                                                                            (Mod.fnsems
                                                                                                                              (StackIM.StackIMod
                                                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                                                (α := α) (β := β)
                                                                                                                                (τ := τ) mn sp)))
                                                                                                                          (Ist := Ist
                                                                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                                                                            (α := α) (β := β)
                                                                                                                            (τ := τ) mn sp STATE)
                                                                                                                          (RR := _)
                                                                                                                          (ps := true)
                                                                                                                          (pt := true)
                                                                                                                          (sp := sp)
                                                                                                                          (n1 := 0)
                                                                                                                          (n2 := 1)
                                                                                                                          (msk := CRIS.MemA.mask
                                                                                                                            («Σ» := «Σ»))
                                                                                                                          (k_s := _)
                                                                                                                          (k_t := _)
                                                                                                                          (E1 := nclose N)
                                                                                                                          (E2 := nclose N)
                                                                                                                          (grel := g')
                                                                                                                          (StackIMCommon.stackI_fl_tgt_lookup_mem_cmp
                                                                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                                                                            (α := α) (β := β)
                                                                                                                            (τ := τ) mn sp)
                                                                                                                          (StackIMCommon.stack_memA_mask_img
                                                                                                                            («Σ» := «Σ»)))
                                                                                                                      letI hOfferCmpRet0 :
                                                                                                                          COptionNorm
                                                                                                                            (Any.downcast
                                                                                                                              (T := val.{g+1})
                                                                                                                              ((((Vint 0 : val.{g+1})↑) :
                                                                                                                                Any.t.{g+1})))
                                                                                                                            (some
                                                                                                                              (Vint 0 : val.{g+1})) :=
                                                                                                                        ⟨Any.upcast_downcast
                                                                                                                          (Vint 0 : val.{g+1})⟩
                                                                                                                      cStepsT
                                                                                                                      _atomicRewriteT (simp)
                                                                                                                      cStepsT
                                                                                                                      simp [ITree.on_left]
                                                                                                                      sYieldS
                                                                                                                      cStepsT
                                                                                                                      iapply
                                                                                                                        (wsim_HelpDone_try_run.{g+2,
                                                                                                                          g+2, g}
                                                                                                                          (Γ := Γ)
                                                                                                                          («Σ» := «Σ»)
                                                                                                                          (α := α)
                                                                                                                          (β := β)
                                                                                                                          (τ := τ)
                                                                                                                          (fl_s := sandbox_fnsemmap
                                                                                                                            (Mod.fnsems
                                                                                                                              (StackIM.StackMMod
                                                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                                                (α := α) (β := β)
                                                                                                                                (τ := τ) mn sp)))
                                                                                                                          (fl_t := sandbox_fnsemmap
                                                                                                                            (Mod.fnsems
                                                                                                                              (StackIM.StackIMod
                                                                                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                                                                                (α := α) (β := β)
                                                                                                                                (τ := τ) mn sp)))
                                                                                                                          (jobs := StackM.jobCode
                                                                                                                            (Γ := Γ) («Σ» := «Σ»))
                                                                                                                          (mn := mn)
                                                                                                                          (sp :=
                                                                                                                            (∅ : specmap.{g+1} «Σ»))
                                                                                                                          (R_s := Any.t.{g+1} ×
                                                                                                                            StackUnitMeta.{g})
                                                                                                                          (R_t := Any.t.{g+1})
                                                                                                                          (RR := fun rets rett =>
                                                                                                                            iprop(own_bupd
                                                                                                                                (winv
                                                                                                                                  (nclose N,
                                                                                                                                    nclose N)) ∗ emp ∗
                                                                                                                              ist_with_eq
                                                                                                                                (Ist
                                                                                                                                  (Γ := Γ)
                                                                                                                                  («Σ» := «Σ»)
                                                                                                                                  (α := α)
                                                                                                                                  (β := β)
                                                                                                                                  (τ := τ) mn sp
                                                                                                                                  STATE)
                                                                                                                                rets.1 rett))
                                                                                                                          (reqid := req_id)
                                                                                                                          (ret :=
                                                                                                                            stack_help_ret_sany
                                                                                                                              (Vundef : val.{g+1}))
                                                                                                                          (Ist := Ist
                                                                                                                            (Γ := Γ) («Σ» := «Σ»)
                                                                                                                            (α := α) (β := β)
                                                                                                                            (τ := τ) mn sp STATE)
                                                                                                                          (ps := true)
                                                                                                                          (pt := true)
                                                                                                                          (k_s := _)
                                                                                                                          (k_t := Ret
                                                                                                                            (E := crisE.{g+1} «Σ»)
                                                                                                                            (R := Any.t.{g+1})
                                                                                                                            (((Vundef : val.{g+1})↑) :
                                                                                                                              Any.t.{g+1}))
                                                                                                                          (E1 := nclose N)
                                                                                                                          (E2 := nclose N)
                                                                                                                          (g := g')) $$
                                                                                                                        Hdone [-]
                                                                                                                      cStepsS
                                                                                                                      sYieldS
                                                                                                                      cStepsS
                                                                                                                      iapply wsim_unfold
                                                                                                                      iintro WINV
                                                                                                                      cStep
                                                                                                                      isplitl [WINV]
                                                                                                                      · iapply own_bupd_intro
                                                                                                                        iexact WINV
                                                                                                                      · isimp only [emp_sep.to_eq]
                                                                                                                        iunfold ist_with_eq
                                                                                                                        isplitl []
                                                                                                                        · ipure_intro
                                                                                                                          rfl
                                                                                                                        · iexact IST
                                                                                                              · ihave Hstate2Dec :
                                                                                                                    iprop(⌜offerst = 2⌝ ∨
                                                                                                                      ⌜offerst ≠ 2⌝)
                                                                                                                · by_cases h : offerst = 2
                                                                                                                  · ileft
                                                                                                                    ipure_intro
                                                                                                                    exact h
                                                                                                                  · iright
                                                                                                                    ipure_intro
                                                                                                                    exact h
                                                                                                                icases Hstate2Dec with
                                                                                                                  (%Hstate2 | %HstateNot2)
                                                                                                                · ieval
                                                                                                                    (simp [HstateNot0,
                                                                                                                      HstateNot1,
                                                                                                                      Hstate2])
                                                                                                                    in HofferCase
                                                                                                                  iexfalso
                                                                                                                  iapply
                                                                                                                    (StackIMCommon.stack_token_exclusive
                                                                                                                      (Γ := Γ)
                                                                                                                      («Σ» := «Σ»)
                                                                                                                      (γo := γo))
                                                                                                                  iframe
                                                                                                                · ieval
                                                                                                                    (simp [HstateNot0,
                                                                                                                      HstateNot1,
                                                                                                                      HstateNot2])
                                                                                                                    in HofferCase
                                                                                                                  iexfalso
                                                                                                                  iexact HofferCase

end StackIM

end

end CRIS
