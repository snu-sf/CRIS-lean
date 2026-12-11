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

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

attribute [local simp] subevent_call_cris_eq
attribute [local instance_reducible] val_type_sem val_types_sem SModTr.trans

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

local instance cProgNormS_stackpop_sandbox_trans_bind
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ»)
    {R : Type r} {S : Type s}
    (itr : itree (crisE.{g+1} «Σ») R)
    (ktr : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormS
      (SB.sandbox msk
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
          (ITree.bind itr ktr)))
      (ITree.bind
        (SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr))
        (fun x => SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)))) where
  eq := by
    rw [SRed.bind, SBRed.bind]

private theorem sandbox_trans_bind_ret (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ»)
    {R : Type r} {S : Type s} (itr : itree (crisE.{g+1} «Σ») R) (f : R → S) :
    ITree.bind (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr))
        (fun x => Ret (f x)) =
      SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (ITree.bind itr (fun x => Ret (f x)))) := by
  rw [SRed.bind, SBRed.bind]
  simp only [SRed.ret, SBRed.ret]

theorem pop_simF (mn : String) (sp : specmap.{g+1} «Σ») :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := StackIM.StackMMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
      (Kt := StackIM.StackIMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
      (Ist := StackIM.Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) mn sp)
      (fname.funid (fn_name StackHdr.pop.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %STATE %WFS %WFT %fs %Hfs
  have Hsrc :
      PartialMap.get?
          (sandbox_fnsemmap (Mod.fnsems
            (StackIM.StackMMod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) mn sp)))
          (fname.funid (fn_name StackHdr.pop.{g+1})) =
        some (some (StackIMCommon.stackM_pop_body (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) mn)) := by
    simpa [StackIM.StackMMod, StackIM.HelpingOn, StackIM.MemA, StackIM.SchI,
      StackIMCommon.StackMMod, StackIMCommon.HelpingOn, StackIMCommon.MemA,
      StackIMCommon.SchI] using
      StackIMCommon.stackM_fl_src_lookup_pop (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp
  rw [Hsrc] at Hfs
  cases Hfs
  iexists (StackIMCommon.stackI_pop_body (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (τ := τ) mn)
  isplitl []
  · ipure_intro
    have Htgt :=
      StackIMCommon.stackI_fl_tgt_lookup_pop (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ) mn sp
    simpa [StackIM.StackIMod, StackIM.HelpingDummy, StackIM.MemA, StackIM.SchI,
      StackIMCommon.StackIMod, StackIMCommon.HelpingDummy,
      StackIMCommon.MemA, StackIMCommon.SchI] using Htgt
  · _cStart_fun_body
    rename_i arg
    irename: (StackIM.Ist (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn sp STATE) => IST
    unfold StackIMCommon.stackM_pop_body StackIMCommon.stackI_pop_body
    unfold StackIMCommon.stackM_pop_fnsem StackIMCommon.stackI_pop_fnsem
    unfold StackIMCommon.stackI_filtered_fnsem
    unfold StackIMCommon.stackI_pop_raw_fnsem
    try unfold SB.sandbox_body
    try dsimp only [Prod.fst, Prod.snd]
    try unfold SMod.fnsem_to_mod
    try dsimp only [Prod.fst, Prod.snd]
    try unfold SModTr.trans_fnsem
    try unfold SModTr.HoareFun
    try unfold cfunU
    try unfold CFilter.filter_fnsem
    try dsimp only
    unfold CRIS.StackM.pop CRIS.StackI.pop
    cStepsS
    cStepsT
    iapply atomic_fun_src
    iintro %N
    iintro %γsU
    iintro ASM
    rcases γsU with ⟨γs⟩
    icases ASM as (s) ASM
    icases ASM with ⟨%Harg, Hstack⟩
    subst arg
    icases Hstack as (n) Hstack
    iunfold is_stack in Hstack
    icases Hstack as (stackb) Hstack
    icases Hstack as (stackofs) Hstack
    icases Hstack as (γ) Hstack
    icases Hstack with ⟨%Hs, Hinv⟩
    subst s
    letI : helpingGS.{g} «Σ» :=
      subHG_helpingGS (Γ := Γ) («Σ» := «Σ»)
        (inferInstance : helpingGS.{g} Γ.toGRA)
    letI : concGS «Σ» :=
      crisG_conc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    cStepsT
    cStepsS
    iapply wsim_reset
    cCoind CIH g' LEg with (γs)
    istart
    iintro Hloop
    icases Hloop with ⟨IST, #Hinv⟩
    _atomicRewriteT (simp only [Any.upcast_downcast])
    aUnfoldT
    unfold CRIS.StackI._pop
    cHideT
    cNormS
    cStepsT
    iapply (wsim_yield_namespace_ir (Γ := Γ) (α := α) (β := β)
      (τ := τ) N (g := g')
      (msk_s := msk_scp CRIS.StackM.scopes msk_true)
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
        letI hArgs : COptionNorm
            (pargs [Tptr] [Vptr (stackb, stackofs)])
            (some (ULift.up (stackb, stackofs))) := ⟨rfl⟩
        rw [hArgs.eq]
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
          (msk_s := msk_scp CRIS.StackM.scopes msk_true)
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
              (IstEq (StackIM.StackHelpM (Γ := Γ) («Σ» := «Σ») (α := α)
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
              (F := ⊤) (N := stackN N) (γ := γ)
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
                (Ist := StackIM.Ist (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) mn sp STATE)
                (R_s := Any.t.{g+1} × StackListMeta.{g})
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
                  (PartialMap.get? (∅ : specmap.{g+1} «Σ»).1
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
                  by_cases Hempty : stack_rep = Vint 0
                  · subst stack_rep
                    cStepsT
                    sYieldS
                    cForceS (ULift.up false : ULift.{g+2,0} Bool)
                    aUnfoldS
                    sYieldS
                    cStepsS
                    iintro %lU
                    cStepsS
                    iintro ASM
                    icombine Hs ASM gives %HlU
                    subst l
                    rcases lU with ⟨l⟩
                    cases l with
                    | nil =>
                        cForceS (Sum.inr
                          (((Vundef : val.{g+1})↑) : Any.t.{g+1}) :
                          EventUnit.{g+1} ⊕ Any.t.{g+1})
                        cForcesS
                        isplitl [ASM]
                        · iexact ASM
                        · ihave HstackClose : stack_inv (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ) n N γs stackb stackofs $$
                              [Hs «H↦» Hlist Hoffer]
                          · iunfold stack_inv
                            iexists (Vint 0 : val.{g+1})
                            iexists offer_rep
                            iexists ([] : List val.{g+1})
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
                              (Ist := StackIM.Ist (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ) mn sp STATE)
                              (R_s := Any.t.{g+1} × StackListMeta.{g})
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
                                    (StackIM.StackHelpM (Γ := Γ) («Σ» := «Σ»)
                                      (α := α) (β := β) (τ := τ) mn) STATE ∗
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
                              (IstEq (StackIM.StackHelpM (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ) mn) STATE)
                              (IstEq
                                (StackIM.MemA (Γ := Γ) («Σ» := «Σ»)
                                    (α := α) (β := β) (τ := τ) mn sp ★
                                  StackIM.SchI (Γ := Γ) («Σ» := «Σ»)
                                    (α := α) (β := β) (τ := τ) mn)
                                STATE) ⊤).mpr $$ ISTnested
                            iapply tac_wsim_yield_N_r.{g,g+2,g+2}
                            · exact Iris.Std.lookup_empty
                            · exact Iris.Std.lookup_empty
                            · simp [CFilter.msk_filter_out, msk_real, msk_scp,
                                msk_true, SchHdr.yield, fn_name, fnsig]
                              rw [bool_decide_eq_true]
                              exact StackIMCommon.sch_yield_not_mem_helping_exports mn
                            · isplitl [IST]
                              · iexact IST
                              · iintro IST
                                simp only [ITree.on_left]
                                cStepsT
                                sYieldS
                                cStepsS
                                iapply wsim_unfold
                                iintro WINV
                                cStep
                                isplitl [WINV]
                                · iapply own_bupd_intro
                                  iexact WINV
                                · iunfold ist_with_eq
                                  isplitl []
                                  · ipure_intro
                                    rfl
                                  · isplitl []
                                    · ipure_intro
                                      rfl
                                    · iexact IST
                    | cons v l =>
                        iunfold list_inv in Hlist
                        icases Hlist as (headb) Hlist
                        icases Hlist as (headofs) Hlist
                        icases Hlist as (stackrep) Hlist
                        icases Hlist as (q₀) Hlist
                        icases Hlist as (q₁) Hlist
                        icases Hlist with ⟨%Hrep, _Hlist⟩
                        simp at Hrep
                  · ihave HlistParts := (list_inv_comparable (Γ := Γ)
                        («Σ» := «Σ») l stack_rep) $$ Hlist
                    icases HlistParts with ⟨Hlist, Hval, #Hcomp⟩
                    cases l with
                    | nil =>
                        iunfold list_inv in Hlist
                        isimpl in Hlist
                        icases Hlist with %Hrep
                        exact (Hempty Hrep).elim
                    | cons v l =>
                        iunfold list_inv in Hlist
                        icases Hlist as (headb) Hlist
                        icases Hlist as (headofs) Hlist
                        icases Hlist as (stackrep) Hlist
                        icases Hlist as (q₀) Hlist
                        icases Hlist as (q₁) Hlist
                        icases Hlist with ⟨%Hrep, «↦v», «↦next», Hlist⟩
                        subst stack_rep
                        ieval (rewrite [← Qp.div_2 q₁]) in «↦next»
                        icases «↦next» with ⟨«↦next», «↦next2»⟩
                        ihave HlistClose : list_inv (Γ := Γ) («Σ» := «Σ»)
                            (v :: l) (Vptr (headb, headofs)) $$
                            [«↦v» «↦next2» Hlist]
                        · iunfold list_inv
                          iexists headb
                          iexists headofs
                          iexists stackrep
                          iexists q₀
                          iexists (q₁ / 2)
                          isplitl []
                          · ipure_intro
                            rfl
                          · isplitl [«↦v»]
                            · iexact «↦v»
                            · isplitl [«↦next2»]
                              · iexact «↦next2»
                              · iexact Hlist
                        ihave HstackClose : stack_inv (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) n N γs stackb stackofs $$
                            [Hs «H↦» HlistClose Hoffer]
                        · iunfold stack_inv
                          iexists (Vptr (headb, headofs) : val.{g+1})
                          iexists offer_rep
                          iexists (v :: l)
                          isplitl [Hs]
                          · iexact Hs
                          · isplitl [«H↦»]
                            · iexact «H↦»
                            · isplitl [HlistClose]
                              · iexact HlistClose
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
                            (Ist := StackIM.Ist (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ) mn sp STATE)
                            (R_s := Any.t.{g+1} × StackListMeta.{g})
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
                                  (StackIM.StackHelpM (Γ := Γ) («Σ» := «Σ»)
                                    (α := α) (β := β) (τ := τ) mn) STATE ∗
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
                            (IstEq (StackIM.StackHelpM (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ) mn) STATE)
                            (IstEq
                              (StackIM.MemA (Γ := Γ) («Σ» := «Σ»)
                                  (α := α) (β := β) (τ := τ) mn sp ★
                                StackIM.SchI (Γ := Γ) («Σ» := «Σ»)
                                  (α := α) (β := β) (τ := τ) mn)
                              STATE) ⊤).mpr $$ ISTnested
                          cStepsT
                          iapply tac_wsim_yield_N_r.{g,g+2,g+2}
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
                              iapply tac_wsim_yield_N_r.{g,g+2,g+2}
                              · exact Iris.Std.lookup_empty
                              · exact Iris.Std.lookup_empty
                              · simp [CFilter.msk_filter_out, msk_real, msk_scp,
                                  msk_true, SchHdr.yield, fn_name, fnsig]
                                rw [bool_decide_eq_true]
                                exact
                                  StackIMCommon.sch_yield_not_mem_helping_exports mn
                              · isplitl [IST]
                                · iexact IST
                                · iintro IST
                                  cStepsT
                                  letI cMaskPassHeadLoad :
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
                                            (fn_name MemHdr.load.{g+1})
                                            ((([Vptr (headb, headofs + 1)] :
                                              List val.{g+1})↑) :
                                              Any.t.{g+1}))) :=
                                    { eq := by
                                        simp [CFilter.msk_filter_out, msk_real,
                                          msk_scp, msk_true, MemHdr.load,
                                          fn_name, fnsig]
                                        rw [bool_decide_eq_true]
                                        exact
                                          StackIMCommon.mem_load_not_mem_helping_exports
                                            mn }
                                  _atomicRewriteT
                                    (unfold SModTr.HoareCall; rw [hLoadSpec.eq])
                                  cNormT
                                  cStepsT
                                  iapply (MemTactics.wsim_mem_load_memA
                                    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                                    (τ := τ) (sp := sp) (b := headb)
                                    (ofs := headofs + 1) (q := q₁ / 2)
                                    (v := stackrep) (E1 := nclose N)
                                    (E2 := nclose N) (grel := g')) $$ %?_ «↦next»
                                  · exact StackIMCommon.stackI_fl_tgt_lookup_mem_load
                                      (Γ := Γ) («Σ» := «Σ») (α := α)
                                      (β := β) (τ := τ) mn sp
                                  · iintro «↦next»
                                    cStepsT
                                    iapply tac_wsim_yield_N_r.{g,g+2,g+2}
                                    · exact Iris.Std.lookup_empty
                                    · exact Iris.Std.lookup_empty
                                    · simp [CFilter.msk_filter_out, msk_real,
                                        msk_scp, msk_true, SchHdr.yield,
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
                                              (StackIM.StackHelpM (Γ := Γ)
                                                («Σ» := «Σ») (α := α) (β := β)
                                                (τ := τ) mn) STATE)
                                            (IstEq
                                              (StackIM.MemA (Γ := Γ)
                                                  («Σ» := «Σ») (α := α) (β := β)
                                                  (τ := τ) mn sp ★
                                                StackIM.SchI (Γ := Γ)
                                                  («Σ» := «Σ») (α := α) (β := β)
                                                  (τ := τ) mn)
                                              STATE) ⊤).mp $$ IST
                                        iunfold IstHelp in ISTnested
                                        icases ISTnested with ⟨HE, IST⟩
                                        ihave Hacc :=
                                          (hinv_acc (Γ := Γ) («Σ» := «Σ»)
                                            (τ := τ) (α := α) (β := β)
                                            (Ew := nclose N) (E := nclose N)
                                            (F := ⊤) (N := stackN N) (γ := γ)
                                            (P := syn_stack_inv N γs stackb stackofs)
                                            HstackN HstackTop
                                            (by exact
                                              Iris.Std.LawfulSet.subset_refl)) $$
                                            Hinv HE
                                        iapply (Iris.ProofMode.elim_modal (io := .out)
                                          (self := elim_fupd_wsim_simple
                                            (Γ := Γ) (α := α) (β := β)
                                            (fl_s := sandbox_fnsemmap (Mod.fnsems
                                              (StackIM.StackMMod (Γ := Γ)
                                                («Σ» := «Σ») (α := α) (β := β)
                                                (τ := τ) mn sp)))
                                            (fl_t := sandbox_fnsemmap (Mod.fnsems
                                              (StackIM.StackIMod (Γ := Γ)
                                                («Σ» := «Σ») (α := α) (β := β)
                                                (τ := τ) mn sp)))
                                            (Ist := StackIM.Ist (Γ := Γ)
                                              («Σ» := «Σ») (α := α) (β := β)
                                              (τ := τ) mn sp STATE)
                                            (R_s := Any.t.{g+1} ×
                                              StackListMeta.{g})
                                            (R_t := Any.t.{g+1}) (g := g')
                                            (RR := _) (ps := true) (pt := true)
                                            (Ew := nclose N) (Ew' := nclose N)
                                            (E0 := nclose N)
                                            (E1 := (nclose N : CoPset) \
                                              (↑(stackN N) : CoPset))
                                            (n := n + 1) (P := _) (p := false)
                                            (i_s := _) (i_t := _))
                                          (by exact
                                            Iris.Std.LawfulSet.subset_refl))
                                        isplitl [Hacc]
                                        · iexact Hacc
                                        · iintro Hopened
                                          iunfold BI.intuitionisticallyIf in Hopened
                                          ieval (simp only [Bool.false_eq_true,
                                            ↓reduceIte]) in Hopened
                                          icases Hopened with
                                            ⟨Hstack, HEdiff, Hclose⟩
                                          ihave HstackInv :=
                                            (sl_red (β := β)
                                              (syn_stack_inv (Γ := Γ)
                                                («Σ» := «Σ») (α := α) (β := β)
                                                (τ := τ) (n := n) N γs stackb
                                                stackofs)
                                              (stack_inv (Γ := Γ) («Σ» := «Σ»)
                                                (α := α) (β := β) (τ := τ) n N
                                                γs stackb stackofs)).mp $$ Hstack
                                          iunfold stack_inv in HstackInv
                                          icases HstackInv as (stack_rep1) HstackInv
                                          icases HstackInv as (offer_rep1) HstackInv
                                          icases HstackInv as (l1) HstackInv
                                          icases HstackInv with
                                            ⟨Hs, «H↦», Hlist, Hoffer⟩
                                          ihave HlistParts :=
                                            (list_inv_comparable (Γ := Γ)
                                              («Σ» := «Σ») l1 stack_rep1) $$ Hlist
                                          icases HlistParts with
                                            ⟨Hlist, Hval2, #_Hcomp2⟩
                                          have HstackRepComparable :
                                              (Vptr (headb, headofs) : val.{g+1}) =
                                                  Vint 0 ∨
                                                ∃ b : mblock, ∃ ofs : ptrofs,
                                                  Vptr (headb, headofs) =
                                                    Vptr (b, ofs) :=
                                            Or.inr ⟨headb, headofs, rfl⟩
                                          ihave Hsucc :=
                                            (StackIMCommon.list_inv_compare_preserve
                                              (Γ := Γ) («Σ» := «Σ»)
                                              (Vptr (headb, headofs))
                                              HstackRepComparable l1 stack_rep1) $$
                                              Hlist
                                          iclear Hcomp
                                          icases Hsucc with ⟨Hlist, Hsucc⟩
                                          icases Hsucc as (succ) %Hcomp
                                          ihave Hcmp : iprop(
                                              (∃ q : Qp, ∃ vv : val.{g+1},
                                                MemA.val_r («Σ» := «Σ»)
                                                  (Vptr (headb, headofs)) q vv) ∗
                                              (∃ q : Qp, ∃ vv : val.{g+1},
                                                MemA.val_r («Σ» := «Σ»)
                                                  stack_rep1 q vv)) $$ [Hval Hval2]
                                          · isplitl [Hval]
                                            · iexact Hval
                                            · iexact Hval2
                                          letI hCasSpec : COptionNorm
                                              (PartialMap.get?
                                                (∅ : specmap.{g+1} «Σ»).1
                                                (fname.funid
                                                  (fn_name MemHdr.cas.{g+1})))
                                              none := ⟨Iris.Std.lookup_empty⟩
                                          letI cMaskPassCas :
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
                                                    (fn_name MemHdr.cas.{g+1})
                                                    ((([Vptr (stackb, stackofs),
                                                        Vptr (headb, headofs),
                                                        stackrep] :
                                                      List val.{g+1})↑) :
                                                      Any.t.{g+1}))) :=
                                            { eq := by
                                                simp [CFilter.msk_filter_out,
                                                  msk_real, msk_scp, msk_true,
                                                  MemHdr.cas, fn_name, fnsig]
                                                rw [bool_decide_eq_true]
                                                exact
                                                  StackIMCommon.mem_cas_not_mem_helping_exports
                                                    mn }
                                          _atomicRewriteT
                                            (unfold SModTr.HoareCall;
                                              rw [hCasSpec.eq])
                                          cNormT
                                          cStepsT
                                          iapply
                                            (MemTactics.wsim_mem_cas
                                              (Γ := Γ) («Σ» := «Σ») (α := α)
                                              (β := β) (τ := τ)
                                              (fl_s := sandbox_fnsemmap
                                                (Mod.fnsems
                                                  (StackIM.StackMMod (Γ := Γ)
                                                    («Σ» := «Σ») (α := α)
                                                    (β := β) (τ := τ) mn sp)))
                                              (fl_t := sandbox_fnsemmap
                                                (Mod.fnsems
                                                  (StackIM.StackIMod (Γ := Γ)
                                                    («Σ» := «Σ») (α := α)
                                                    (β := β) (τ := τ) mn sp)))
                                              (Ist := StackIM.Ist (Γ := Γ)
                                                («Σ» := «Σ») (α := α) (β := β)
                                                (τ := τ) mn sp STATE)
                                              (RR := _) (ps := true) (pt := true)
                                              (sp := sp) (b := stackb)
                                              (ofs := stackofs) (v := stack_rep1)
                                              (v_old := Vptr (headb, headofs))
                                              (v_new := stackrep) (succ := succ)
                                              (E := iprop(
                                                (∃ q : Qp, ∃ vv : val.{g+1},
                                                  MemA.val_r («Σ» := «Σ»)
                                                    (Vptr (headb, headofs)) q vv) ∗
                                                (∃ q : Qp, ∃ vv : val.{g+1},
                                                  MemA.val_r («Σ» := «Σ»)
                                                    stack_rep1 q vv)))
                                              (k_s := _) (k_t := _)
                                              (E1 := nclose N)
                                              (E2 := (nclose N : CoPset) \
                                                (↑(stackN N) : CoPset))
                                              (grel := g')
                                              (msk := CRIS.MemA.mask («Σ» := «Σ»))
                                              (StackIMCommon.stackI_fl_tgt_lookup_mem_cas
                                                (Γ := Γ) («Σ» := «Σ») (α := α)
                                                (β := β) (τ := τ) mn sp)
                                              (StackIMCommon.stack_memA_mask_img
                                                («Σ» := «Σ»)) Hcomp) $$ «H↦» Hcmp
                                          · iintro Hcmp
                                            iintro !>
                                            icases Hcmp with ⟨Hval, Hval2⟩
                                            icases Hval2 as (qcur) Hval2
                                            icases Hval2 as (vcur) Hval2
                                            icases Hval as (qold) Hval
                                            icases Hval as (vold) Hval
                                            iexists qcur
                                            iexists qold
                                            iexists vcur
                                            iexists vold
                                            isplitl [Hval2]
                                            · iexact Hval2
                                            · isplitl [Hval]
                                              · iexact Hval
                                              · iintro Hcmp
                                                iintro !>
                                                icases Hcmp with
                                                  ⟨Hval2, Hval⟩
                                                isplitl [Hval]
                                                · iexists qold
                                                  iexists vold
                                                  iexact Hval
                                                · iexists qcur
                                                  iexists vcur
                                                  iexact Hval2
                                          · iintro «H↦»
                                            iintro Hcmp
                                            icases Hcmp with ⟨Hval, Hval2⟩
                                            cStepsT
                                            by_cases Hsucc : succ = 1
                                            · subst succ
                                              ieval (simp) in «H↦»
                                              sYieldS
                                              cForceS (ULift.up false :
                                                ULift.{g+2,0} Bool)
                                              aUnfoldS
                                              sYieldS
                                              cStepsS
                                              iintro %lU
                                              cStepsS
                                              iintro ASM
                                              ihave HlistRep1 :=
                                                (StackIMCommon.list_inv_rep_comparable
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  l1 stack_rep1) $$ Hlist
                                              icases HlistRep1 with
                                                ⟨Hlist,
                                                  %HstackRep1Comparable⟩
                                              have HstackRepEq :
                                                  stack_rep1 =
                                                    Vptr (headb, headofs) :=
                                                StackIMCommon.compare_val_eq_of_one
                                                  stack_rep1
                                                  (Vptr (headb, headofs))
                                                  HstackRep1Comparable
                                                  HstackRepComparable Hcomp
                                              subst stack_rep1
                                              cases l1 with
                                              | nil =>
                                                  iunfold list_inv in Hlist
                                                  isimpl in Hlist
                                                  icases Hlist with %Hnil
                                                  simp at Hnil
                                              | cons v1 l1 =>
                                                  iunfold list_inv in Hlist
                                                  icases Hlist as (headb1) Hlist
                                                  icases Hlist as (headofs1) Hlist
                                                  icases Hlist as (stackrep1) Hlist
                                                  icases Hlist as (qhead) Hlist
                                                  icases Hlist as (qnext) Hlist
                                                  icases Hlist with
                                                    ⟨%Hrep, Hpt1, Hpt2, Hlist⟩
                                                  have Hbofs :
                                                      (headb, headofs) =
                                                        (headb1, headofs1) := by
                                                    injection Hrep
                                                  have Hb : headb = headb1 :=
                                                    congrArg Prod.fst Hbofs
                                                  have Hofs : headofs = headofs1 :=
                                                    congrArg Prod.snd Hbofs
                                                  subst headb1
                                                  subst headofs1
                                                  icombine «↦next» Hpt2 gives
                                                    %HnextValid
                                                  have HnextEq :
                                                      stackrep = stackrep1 :=
                                                    HnextValid.2
                                                  subst stackrep1
                                                  icombine Hs ASM gives %HlU
                                                  rw [HlU]
                                                  iunfold stack_content in ASM
                                                  have UPD :
                                                      stackStateAuth (v1 :: l1) •
                                                          stackStateFrag (v1 :: l1) ~~>₀
                                                        stackStateAuth l1 •
                                                          stackStateFrag l1 := by
                                                    unfold stackStateAuth
                                                      stackStateFrag
                                                    apply ulift_update
                                                    apply Discrete.Auth.auth_update
                                                    apply Discrete.LocalUpdate.option
                                                    exact Discrete.LocalUpdate.exclusive
                                                      (x := Excl.excl (v1 :: l1))
                                                      (y := Excl.excl (v1 :: l1))
                                                      (x' := Excl.excl l1) trivial
                                                  imod (own_update_2
                                                    (A := stackStateRA.{g}) γs
                                                    UPD) $$ [Hs ASM] with Hstate
                                                  · isplitl [Hs]
                                                    · iexact Hs
                                                    · iexact ASM
                                                  ieval (rewrite [own_op]) in Hstate
                                                  icases Hstate with ⟨Hs, ASM⟩
                                                  cForceS (Sum.inr
                                                    (((v1 : val.{g+1})↑) :
                                                      Any.t.{g+1}) :
                                                    EventUnit.{g+1} ⊕
                                                      Any.t.{g+1})
                                                  cForcesS
                                                  isplitl [ASM]
                                                  · iunfold stack_content
                                                    iexact ASM
                                                  · ihave HstackClose :
                                                        stack_inv (Γ := Γ)
                                                          («Σ» := «Σ») (α := α)
                                                          (β := β) (τ := τ) n N
                                                          γs stackb stackofs $$
                                                        [Hs «H↦» Hlist Hoffer]
                                                    · iunfold stack_inv
                                                      iexists stackrep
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
                                                        (syn_stack_inv (Γ := Γ)
                                                          («Σ» := «Σ») (α := α)
                                                          (β := β) (τ := τ)
                                                          (n := n) N γs stackb
                                                          stackofs)
                                                        (stack_inv (Γ := Γ)
                                                          («Σ» := «Σ») (α := α)
                                                          (β := β) (τ := τ) n N
                                                          γs stackb stackofs)).mpr $$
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
                                                                    (α := α) (β := β)
                                                                    (τ := τ) mn sp)))
                                                            (fl_t :=
                                                              sandbox_fnsemmap
                                                                (Mod.fnsems
                                                                  (StackIM.StackIMod
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (τ := τ) mn sp)))
                                                            (Ist := StackIM.Ist
                                                              (Γ := Γ) («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (τ := τ) mn sp STATE)
                                                            (R_s := Any.t.{g+1} ×
                                                              StackListMeta.{g})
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
                                                              (hhelp := inferInstance)
                                                              ⊤)
                                                            (p := false) (i_s := _)
                                                            (i_t := _))
                                                        (by exact
                                                          Iris.Std.LawfulSet.subset_refl))
                                                    isplitl [HE]
                                                    · iexact HE
                                                    · iintro HE
                                                      iunfold
                                                        BI.intuitionisticallyIf in HE
                                                      ieval (simp only
                                                        [Bool.false_eq_true,
                                                          ↓reduceIte]) in HE
                                                      ihave ISTnested :
                                                          IstHelp
                                                            (hhelp := inferInstance)
                                                            iprop(IstEq
                                                                (StackIM.StackHelpM
                                                                  (Γ := Γ)
                                                                  («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (τ := τ) mn) STATE ∗
                                                              IstEq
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
                                                                STATE) ⊤ $$ [HE IST]
                                                      · iunfold IstHelp
                                                        isplitl [HE]
                                                        · iexact HE
                                                        · iexact IST
                                                      ihave IST :=
                                                        (IstHelp_nested_equiv
                                                          (IstEq
                                                            (StackIM.StackHelpM
                                                              (Γ := Γ) («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (τ := τ) mn) STATE)
                                                          (IstEq
                                                            (StackIM.MemA
                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β)
                                                                (τ := τ) mn sp ★
                                                              StackIM.SchI
                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β)
                                                              (τ := τ) mn)
                                                            STATE) ⊤).mpr $$ ISTnested
                                                      iapply
                                                        tac_wsim_yield_N_r.{g,g+2,g+2}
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
                                                          ihave HEcmp : iprop(
                                                              (∃ q : Qp,
                                                                ∃ vv : val.{g+1},
                                                                  MemA.val_r
                                                                    («Σ» := «Σ»)
                                                                    (Vptr
                                                                      (headb,
                                                                        headofs))
                                                                    q vv) ∗
                                                              (∃ q : Qp,
                                                                ∃ vv : val.{g+1},
                                                                  MemA.val_r
                                                                    («Σ» := «Σ»)
                                                                    (Vptr
                                                                      (headb,
                                                                        headofs))
                                                                    q vv)) $$
                                                              [Hval2 Hval]
                                                          · isplitl [Hval2]
                                                            · iexact Hval2
                                                            · iexact Hval
                                                          letI hCmpSpec :
                                                              COptionNorm
                                                                (PartialMap.get?
                                                                  (∅ : specmap.{g+1}
                                                                    «Σ»).1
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
                                                                    ((([Vptr
                                                                          (headb,
                                                                            headofs),
                                                                        Vptr
                                                                          (headb,
                                                                            headofs)] :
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
                                                          _atomicRewriteT
                                                            (unfold SModTr.HoareCall;
                                                              rw [hCmpSpec.eq])
                                                          cNormT
                                                          cStepsT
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
                                                                      (α := α) (β := β)
                                                                      (τ := τ) mn sp)))
                                                              (fl_t :=
                                                                sandbox_fnsemmap
                                                                  (Mod.fnsems
                                                                    (StackIM.StackIMod
                                                                      (Γ := Γ)
                                                                      («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (τ := τ) mn sp)))
                                                              (Ist := StackIM.Ist
                                                                (Γ := Γ) («Σ» := «Σ»)
                                                                (α := α) (β := β)
                                                                (τ := τ) mn sp STATE)
                                                              (RR := _) (ps := true)
                                                              (pt := true) (sp := sp)
                                                              (v1 := Vptr
                                                                (headb, headofs))
                                                              (v2 := Vptr
                                                                (headb, headofs))
                                                              (succ := 1)
                                                              (E := iprop(
                                                                (∃ q : Qp,
                                                                  ∃ vv : val.{g+1},
                                                                    MemA.val_r
                                                                      («Σ» := «Σ»)
                                                                      (Vptr
                                                                        (headb,
                                                                          headofs))
                                                                      q vv) ∗
                                                                (∃ q : Qp,
                                                                  ∃ vv : val.{g+1},
                                                                    MemA.val_r
                                                                      («Σ» := «Σ»)
                                                                      (Vptr
                                                                        (headb,
                                                                          headofs))
                                                                      q vv)))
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
                                                            icases HvalCur as
                                                              (qcur) HvalCur
                                                            icases HvalCur as
                                                              (vcur) HvalCur
                                                            icases HvalOld as
                                                              (qold) HvalOld
                                                            icases HvalOld as
                                                              (vold) HvalOld
                                                            iexists qcur
                                                            iexists qold
                                                            iexists vcur
                                                            iexists vold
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
                                                                · iexists qcur
                                                                  iexists vcur
                                                                  iexact HvalCurBack
                                                                · iexists qold
                                                                  iexists vold
                                                                  iexact HvalOldBack
                                                          · iintro HEcmpBack
                                                            iclear HEcmpBack
                                                            letI hCmpDown :
                                                                COptionNorm
                                                                  (Any.downcast
                                                                    (T := val.{g+1})
                                                                    ((((Vint 1) :
                                                                        val.{g+1})↑) :
                                                                      Any.t.{g+1}))
                                                                  (some
                                                                    (Vint 1 :
                                                                      val.{g+1})) :=
                                                              ⟨Any.upcast_downcast
                                                                (Vint 1 :
                                                                  val.{g+1})⟩
                                                            cStepsT
                                                            cNormT
                                                            iapply
                                                              tac_wsim_yield_N_r.{g,g+2,g+2}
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
                                                                letI cMaskPassDataLoad :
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
                                                                            MemHdr.load.{g+1})
                                                                          ((([Vptr
                                                                              (headb,
                                                                                headofs)] :
                                                                              List
                                                                                val.{g+1})↑) :
                                                                            Any.t.{g+1}))) :=
                                                                  { eq := by
                                                                      simp
                                                                        [CFilter.msk_filter_out,
                                                                          msk_real,
                                                                          msk_scp,
                                                                          msk_true,
                                                                          MemHdr.load,
                                                                          fn_name,
                                                                          fnsig]
                                                                      rw
                                                                        [bool_decide_eq_true]
                                                                      exact
                                                                        StackIMCommon.mem_load_not_mem_helping_exports
                                                                          mn }
                                                                _atomicRewriteT
                                                                  (unfold
                                                                      SModTr.HoareCall;
                                                                    rw [hLoadSpec.eq])
                                                                cNormT
                                                                cStepsT
                                                                iapply
                                                                  (MemTactics.wsim_mem_load_memA
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α) (β := β)
                                                                    (τ := τ) (sp := sp)
                                                                    (b := headb)
                                                                    (ofs := headofs)
                                                                    (q := qhead)
                                                                    (v := v1)
                                                                    (E1 := nclose N)
                                                                    (E2 := nclose N)
                                                                    (grel := g')) $$
                                                                    %?_ Hpt1
                                                                · exact
                                                                    StackIMCommon.stackI_fl_tgt_lookup_mem_load
                                                                      (Γ := Γ)
                                                                      («Σ» := «Σ»)
                                                                      (α := α) (β := β)
                                                                      (τ := τ) mn sp
                                                                · iintro Hpt1
                                                                  cStepsT
                                                                  iapply
                                                                    tac_wsim_yield_N_r.{g,g+2,g+2}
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
                                                                      simp only
                                                                        [ITree.on_left]
                                                                      cStepsT
                                                                      sYieldS
                                                                      cStepsS
                                                                      iapply
                                                                        wsim_unfold
                                                                      iintro WINV
                                                                      cStep
                                                                      isplitl [WINV]
                                                                      · iapply
                                                                          own_bupd_intro
                                                                        iexact WINV
                                                                      · iunfold
                                                                          ist_with_eq
                                                                        isplitl []
                                                                        · ipure_intro
                                                                          simp [HlU]
                                                                        · isplitl []
                                                                          · ipure_intro
                                                                            rfl
                                                                          · iexact IST
                                            · have HsuccZero : succ = 0 :=
                                                (StackIMCommon.compare_val_zero_or_one
                                                  stack_rep1
                                                  (Vptr (headb, headofs)) succ
                                                  Hcomp).resolve_right Hsucc
                                              subst succ
                                              ieval (simp) in «H↦»
                                              ihave HstackClose :
                                                  stack_inv (Γ := Γ) («Σ» := «Σ»)
                                                    (α := α) (β := β) (τ := τ)
                                                    n N γs stackb stackofs $$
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
                                                  (syn_stack_inv (Γ := Γ)
                                                    («Σ» := «Σ») (α := α)
                                                    (β := β) (τ := τ) (n := n)
                                                    N γs stackb stackofs)
                                                  (stack_inv (Γ := Γ)
                                                    («Σ» := «Σ») (α := α)
                                                    (β := β) (τ := τ) n N γs
                                                    stackb stackofs)).mpr $$
                                                  HstackClose
                                              ihave Hclose1 := BI.and_elim_l $$ Hclose
                                              ihave HE := Hclose1 $$ Hstack HEdiff
                                              iapply
                                                (Iris.ProofMode.elim_modal (io := .out)
                                                  (self := elim_fupd_wsim_simple
                                                    (Γ := Γ) (α := α) (β := β)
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
                                                    (Ist := StackIM.Ist
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      (α := α) (β := β) (τ := τ)
                                                      mn sp STATE)
                                                    (R_s := Any.t.{g+1} ×
                                                      StackListMeta.{g})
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
                                                    (p := false) (i_s := _)
                                                    (i_t := _))
                                                  (by exact
                                                    Iris.Std.LawfulSet.subset_refl))
                                              isplitl [HE]
                                              · iexact HE
                                              · iintro HE
                                                iunfold BI.intuitionisticallyIf in HE
                                                ieval (simp only
                                                  [Bool.false_eq_true,
                                                    ↓reduceIte]) in HE
                                                ihave ISTnested :
                                                    IstHelp (hhelp := inferInstance)
                                                      iprop(IstEq
                                                          (StackIM.StackHelpM
                                                            (Γ := Γ) («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (τ := τ) mn) STATE ∗
                                                        IstEq
                                                          (StackIM.MemA (Γ := Γ)
                                                              («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (τ := τ) mn sp ★
                                                            StackIM.SchI (Γ := Γ)
                                                              («Σ» := «Σ»)
                                                              (α := α) (β := β)
                                                              (τ := τ) mn)
                                                          STATE) ⊤ $$ [HE IST]
                                                · iunfold IstHelp
                                                  isplitl [HE]
                                                  · iexact HE
                                                  · iexact IST
                                                ihave IST :=
                                                  (IstHelp_nested_equiv
                                                    (IstEq
                                                      (StackIM.StackHelpM
                                                        (Γ := Γ) («Σ» := «Σ»)
                                                        (α := α) (β := β)
                                                        (τ := τ) mn) STATE)
                                                    (IstEq
                                                      (StackIM.MemA (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ) mn sp ★
                                                        StackIM.SchI (Γ := Γ)
                                                          («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ) mn)
                                                      STATE) ⊤).mpr $$ ISTnested
                                                iapply
                                                  tac_wsim_yield_N_r.{g,g+2,g+2}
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
                                                    ihave HEcmp : iprop(
                                                        (∃ q : Qp,
                                                          ∃ vv : val.{g+1},
                                                            MemA.val_r («Σ» := «Σ»)
                                                              stack_rep1 q vv) ∗
                                                        (∃ q : Qp,
                                                          ∃ vv : val.{g+1},
                                                            MemA.val_r («Σ» := «Σ»)
                                                              (Vptr (headb, headofs))
                                                              q vv)) $$ [Hval2 Hval]
                                                    · isplitl [Hval2]
                                                      · iexact Hval2
                                                      · iexact Hval
                                                    letI hCmpSpec : COptionNorm
                                                        (get? (∅ : specmap «Σ»).1
                                                          (fname.funid
                                                            (fn_name
                                                              MemHdr.cmp.{g+1})))
                                                        none :=
                                                      ⟨Iris.Std.lookup_empty⟩
                                                    letI cMaskPassCmpFail :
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
                                                              (fn_name
                                                                MemHdr.cmp.{g+1})
                                                              ((([stack_rep1,
                                                                  Vptr
                                                                    (headb,
                                                                      headofs)] :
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
                                                    _atomicRewriteT
                                                      (unfold SModTr.HoareCall;
                                                        rw [hCmpSpec.eq])
                                                    cNormT
                                                    cStepsT
                                                    iapply
                                                      (MemTactics.wsim_mem_cmp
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
                                                        (Ist := StackIM.Ist
                                                          (Γ := Γ) («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ) mn sp STATE)
                                                        (RR := _) (ps := true)
                                                        (pt := true) (sp := sp)
                                                        (v1 := stack_rep1)
                                                        (v2 := Vptr
                                                          (headb, headofs))
                                                        (succ := 0)
                                                        (E := iprop(
                                                          (∃ q : Qp,
                                                            ∃ vv : val.{g+1},
                                                              MemA.val_r
                                                                («Σ» := «Σ»)
                                                                stack_rep1 q vv) ∗
                                                          (∃ q : Qp,
                                                            ∃ vv : val.{g+1},
                                                              MemA.val_r
                                                                («Σ» := «Σ»)
                                                                (Vptr
                                                                  (headb,
                                                                    headofs))
                                                                q vv)))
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
                                                      icases HvalCur as
                                                        (qcur) HvalCur
                                                      icases HvalCur as
                                                        (vcur) HvalCur
                                                      icases HvalOld as
                                                        (qold) HvalOld
                                                      icases HvalOld as
                                                        (vold) HvalOld
                                                      iexists qcur
                                                      iexists qold
                                                      iexists vcur
                                                      iexists vold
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
                                                          · iexists qcur
                                                            iexists vcur
                                                            iexact HvalCurBack
                                                          · iexists qold
                                                            iexists vold
                                                            iexact HvalOldBack
                                                    · iintro HEcmpBack
                                                      iclear HEcmpBack
                                                      letI hCmpDownZero :
                                                          COptionNorm
                                                            (Any.downcast
                                                              (T := val.{g+1})
                                                              ((((Vint 0) :
                                                                  val.{g+1})↑) :
                                                                Any.t.{g+1}))
                                                            (some
                                                              (Vint 0 :
                                                                val.{g+1})) :=
                                                        ⟨Any.upcast_downcast
                                                          (Vint 0 : val.{g+1})⟩
                                                      cStepsT
                                                      cNormT
                                                      iapply
                                                        tac_wsim_yield_N_r.{g,g+2,g+2}
                                                      · exact
                                                          Iris.Std.lookup_empty
                                                      · exact
                                                          Iris.Std.lookup_empty
                                                      · simp
                                                          [CFilter.msk_filter_out,
                                                            msk_real, msk_scp,
                                                            msk_true,
                                                            SchHdr.yield,
                                                            fn_name, fnsig]
                                                        rw
                                                          [bool_decide_eq_true]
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
                                                                (StackIM.StackHelpM
                                                                  (Γ := Γ)
                                                                  («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (τ := τ) mn) STATE)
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
                                                              («Σ» := «Σ»)
                                                              (τ := τ) (α := α)
                                                              (β := β)
                                                              (Ew := nclose N)
                                                              (E := nclose N)
                                                              (F := ⊤)
                                                              (N := stackN N)
                                                              (γ := γ)
                                                              (P := syn_stack_inv
                                                                N γs stackb stackofs)
                                                              HstackN HstackTop
                                                              (by exact
                                                                Iris.Std.LawfulSet.subset_refl)) $$
                                                              Hinv HE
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
                                                                  (Ist := StackIM.Ist
                                                                    (Γ := Γ)
                                                                    («Σ» := «Σ»)
                                                                    (α := α)
                                                                    (β := β)
                                                                    (τ := τ) mn sp
                                                                    STATE)
                                                                  (R_s :=
                                                                    Any.t.{g+1} ×
                                                                      StackListMeta.{g})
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
                                                                    (nclose N :
                                                                        CoPset) \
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
                                                              BI.intuitionisticallyIf in
                                                              Hopened
                                                            ieval (simp only
                                                              [Bool.false_eq_true,
                                                                ↓reduceIte]) in Hopened
                                                            icases Hopened with
                                                              ⟨Hstack, HEdiff,
                                                                Hclose⟩
                                                            ihave HstackInv :=
                                                              (sl_red (β := β)
                                                                (syn_stack_inv
                                                                  (Γ := Γ)
                                                                  («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (τ := τ) (n := n)
                                                                  N γs stackb
                                                                  stackofs)
                                                                (stack_inv
                                                                  (Γ := Γ)
                                                                  («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (τ := τ) n N γs
                                                                  stackb
                                                                  stackofs)).mp $$
                                                                Hstack
                                                            iunfold stack_inv in HstackInv
                                                            icases HstackInv as
                                                              (stack_rep2) HstackInv
                                                            icases HstackInv as
                                                              (offer_rep2) HstackInv
                                                            icases HstackInv as
                                                              (l2) HstackInv
                                                            icases HstackInv with
                                                              ⟨Hs2, «H↦2», Hlist2,
                                                                Hoffer2⟩
                                                            icases Hoffer2 with
                                                              ⟨«↦offer», Hoffer2⟩
                                                            letI cMaskPassOfferLoad :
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
                                                                        MemHdr.load.{g+1})
                                                                      ((([Vptr
                                                                          (stackb,
                                                                            stackofs +
                                                                              1)] :
                                                                          List
                                                                            val.{g+1})↑) :
                                                                        Any.t.{g+1}))) :=
                                                              { eq := by
                                                                  simp
                                                                    [CFilter.msk_filter_out,
                                                                      msk_real,
                                                                      msk_scp,
                                                                      msk_true,
                                                                      MemHdr.load,
                                                                      fn_name,
                                                                      fnsig]
                                                                  rw
                                                                    [bool_decide_eq_true]
                                                                  exact
                                                                    StackIMCommon.mem_load_not_mem_helping_exports
                                                                      mn }
                                                            _atomicRewriteT
                                                              (unfold SModTr.HoareCall;
                                                                rw [hLoadSpec.eq])
                                                            cNormT
                                                            cStepsT
                                                            iapply
                                                              (MemTactics.wsim_mem_load_memA
                                                                (Γ := Γ)
                                                                («Σ» := «Σ»)
                                                                (α := α) (β := β)
                                                                (τ := τ) (sp := sp)
                                                                (b := stackb)
                                                                (ofs := stackofs + 1)
                                                                (q := (1 : Qp))
                                                                (v := offer_rep2)
                                                                (E1 := nclose N)
                                                                (E2 :=
                                                                  (nclose N : CoPset) \
                                                                    (↑(stackN N) :
                                                                      CoPset))
                                                                (grel := g')) $$
                                                                %?_ «↦offer»
                                                            · exact
                                                                StackIMCommon.stackI_fl_tgt_lookup_mem_load
                                                                  (Γ := Γ)
                                                                  («Σ» := «Σ»)
                                                                  (α := α) (β := β)
                                                                  (τ := τ) mn sp
                                                            · iintro «↦offer»
                                                              cStepsT
                                                              cases offer_rep2 with
                                                              | Vint offerst =>
                                                                  by_cases HofferZero :
                                                                      offerst = 0
                                                                  · subst offerst
                                                                    cStepsT
                                                                    ihave HofferClose : iprop(
                                                                        mem_points_to_singleton
                                                                          (stackb,
                                                                            stackofs + 1)
                                                                          (DFrac.own 1)
                                                                          (Vint 0) ∗
                                                                        is_offer
                                                                          (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (τ := τ) n N γs
                                                                          (Vint 0)) $$
                                                                      [«↦offer» Hoffer2]
                                                                    · isplitl [«↦offer»]
                                                                      · iexact «↦offer»
                                                                      · iexact Hoffer2
                                                                    ihave HstackClose :
                                                                        stack_inv
                                                                          (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (τ := τ) n N γs
                                                                          stackb stackofs $$
                                                                      [Hs2 «H↦2» Hlist2
                                                                        HofferClose]
                                                                    · iunfold stack_inv
                                                                      iexists stack_rep2
                                                                      iexists
                                                                        (Vint 0 : val.{g+1})
                                                                      iexists l2
                                                                      isplitl [Hs2]
                                                                      · iexact Hs2
                                                                      · isplitl [«H↦2»]
                                                                        · iexact «H↦2»
                                                                        · isplitl [Hlist2]
                                                                          · iexact Hlist2
                                                                          · iexact HofferClose
                                                                    ihave Hstack :=
                                                                      (sl_red (β := β)
                                                                        (syn_stack_inv
                                                                          (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (τ := τ) (n := n)
                                                                          N γs stackb
                                                                          stackofs)
                                                                        (stack_inv
                                                                          (Γ := Γ)
                                                                          («Σ» := «Σ»)
                                                                          (α := α) (β := β)
                                                                          (τ := τ) n N γs
                                                                          stackb
                                                                          stackofs)).mpr $$
                                                                        HstackClose
                                                                    ihave Hclose1 :=
                                                                      BI.and_elim_l $$ Hclose
                                                                    ihave HE :=
                                                                      Hclose1 $$ Hstack HEdiff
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
                                                                            (Ist := StackIM.Ist
                                                                              (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (α := α)
                                                                              (β := β)
                                                                              (τ := τ) mn
                                                                              sp STATE)
                                                                            (R_s :=
                                                                              Any.t.{g+1} ×
                                                                                StackListMeta.{g})
                                                                            (R_t :=
                                                                              Any.t.{g+1})
                                                                            (g := g')
                                                                            (RR := _)
                                                                            (ps := true)
                                                                            (pt := true)
                                                                            (Ew := nclose N)
                                                                            (Ew' := nclose N)
                                                                            (E0 :=
                                                                              (nclose N :
                                                                                  CoPset) \
                                                                                (↑(stackN N) :
                                                                                  CoPset))
                                                                            (E1 := nclose N)
                                                                            (n := n + 1)
                                                                            (P := hinv_ownE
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
                                                                      ieval (simp only
                                                                        [Bool.false_eq_true,
                                                                          ↓reduceIte]) in HE
                                                                      ihave ISTnested :
                                                                          IstHelp
                                                                            (hhelp :=
                                                                              inferInstance)
                                                                            iprop(IstEq
                                                                                (StackIM.StackHelpM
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
                                                                                    (τ := τ)
                                                                                    mn sp ★
                                                                                  StackIM.SchI
                                                                                    (Γ := Γ)
                                                                                    («Σ» := «Σ»)
                                                                                    (α := α)
                                                                                    (β := β)
                                                                                    (τ := τ)
                                                                                    mn)
                                                                                STATE) ⊤ $$
                                                                        [HE IST]
                                                                      · iunfold IstHelp
                                                                        isplitl [HE]
                                                                        · iexact HE
                                                                        · iexact IST
                                                                      ihave IST :=
                                                                        (IstHelp_nested_equiv
                                                                          (IstEq
                                                                            (StackIM.StackHelpM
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
                                                                      cStepsT
                                                                      simp only [ITree.on_left]
                                                                      cStepsT
                                                                      _atomicRewriteT (rw [sandbox_trans_bind_ret])
                                                                      have CIHloop := CIH γs
                                                                      simp only
                                                                        [Any.upcast_downcast, CRIS.StackI._pop, hArgs.eq, Iris.Std.LawfulSet.union_empty_left]
                                                                        at CIHloop
                                                                      cByCoind CIHloop
                                                                      iexact Hinv
                                                                  · iunfold is_offer in Hoffer2
                                                                    ieval
                                                                      (simp [HofferZero])
                                                                      in Hoffer2
                                                                    iexfalso
                                                                    iexact Hoffer2
                                                              | Vptr offer =>
                                                                  rcases offer with
                                                                    ⟨offerb, offerofs⟩
                                                                  iunfold is_offer in Hoffer2
                                                                  icases Hoffer2 as
                                                                    (γo) Hoffer2
                                                                  icases Hoffer2 as
                                                                    (γoi) Hoffer2
                                                                  icases Hoffer2 as
                                                                    (v') Hoffer2
                                                                  icases Hoffer2 as
                                                                    (reqid) #OfferInv
                                                                  cStepsT
                                                                  ihave HofferClose :
                                                                      is_offer
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ) n N γs
                                                                        (Vptr
                                                                          (offerb,
                                                                            offerofs)) $$
                                                                    [OfferInv]
                                                                  · iunfold is_offer
                                                                    iexists γo
                                                                    iexists γoi
                                                                    iexists v'
                                                                    iexists reqid
                                                                    iexact OfferInv
                                                                  ihave HofferPair : iprop(
                                                                      mem_points_to_singleton
                                                                        (stackb,
                                                                          stackofs + 1)
                                                                        (DFrac.own 1)
                                                                        (Vptr
                                                                          (offerb,
                                                                            offerofs)) ∗
                                                                      is_offer
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ) n N γs
                                                                        (Vptr
                                                                          (offerb,
                                                                            offerofs))) $$
                                                                    [«↦offer» HofferClose]
                                                                  · isplitl [«↦offer»]
                                                                    · iexact «↦offer»
                                                                    · iexact HofferClose
                                                                  ihave HstackClose :
                                                                      stack_inv
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ) n N γs
                                                                        stackb stackofs $$
                                                                    [Hs2 «H↦2» Hlist2
                                                                      HofferPair]
                                                                  · iunfold stack_inv
                                                                    iexists stack_rep2
                                                                    iexists
                                                                      (Vptr
                                                                        (offerb,
                                                                          offerofs) :
                                                                        val.{g+1})
                                                                    iexists l2
                                                                    isplitl [Hs2]
                                                                    · iexact Hs2
                                                                    · isplitl [«H↦2»]
                                                                      · iexact «H↦2»
                                                                      · isplitl [Hlist2]
                                                                        · iexact Hlist2
                                                                        · iexact HofferPair
                                                                  ihave Hstack :=
                                                                    (sl_red (β := β)
                                                                      (syn_stack_inv
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ) (n := n)
                                                                        N γs stackb
                                                                        stackofs)
                                                                      (stack_inv
                                                                        (Γ := Γ)
                                                                        («Σ» := «Σ»)
                                                                        (α := α) (β := β)
                                                                        (τ := τ) n N γs
                                                                        stackb
                                                                        stackofs)).mpr $$
                                                                      HstackClose
                                                                  ihave Hclose1 :=
                                                                    BI.and_elim_l $$ Hclose
                                                                  ihave HE :=
                                                                    Hclose1 $$ Hstack HEdiff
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
                                                                          (Ist := StackIM.Ist
                                                                            (Γ := Γ)
                                                                            («Σ» := «Σ»)
                                                                            (α := α)
                                                                            (β := β)
                                                                            (τ := τ) mn sp
                                                                            STATE)
                                                                          (R_s :=
                                                                            Any.t.{g+1} ×
                                                                              StackListMeta.{g})
                                                                          (R_t :=
                                                                            Any.t.{g+1})
                                                                          (g := g')
                                                                          (RR := _)
                                                                          (ps := true)
                                                                          (pt := true)
                                                                          (Ew := nclose N)
                                                                          (Ew' := nclose N)
                                                                          (E0 :=
                                                                            (nclose N :
                                                                                CoPset) \
                                                                              (↑(stackN N) :
                                                                                CoPset))
                                                                          (E1 := nclose N)
                                                                          (n := n + 1)
                                                                          (P := hinv_ownE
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
                                                                    ieval (simp only
                                                                      [Bool.false_eq_true,
                                                                        ↓reduceIte]) in HE
                                                                    ihave ISTnested :
                                                                        IstHelp
                                                                          (hhelp :=
                                                                            inferInstance)
                                                                          iprop(IstEq
                                                                              (StackIM.StackHelpM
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
                                                                                  (τ := τ)
                                                                                  mn sp ★
                                                                                StackIM.SchI
                                                                                  (Γ := Γ)
                                                                                  («Σ» := «Σ»)
                                                                                  (α := α)
                                                                                  (β := β)
                                                                                  (τ := τ)
                                                                                  mn)
                                                                              STATE) ⊤ $$
                                                                      [HE IST]
                                                                    · iunfold IstHelp
                                                                      isplitl [HE]
                                                                      · iexact HE
                                                                      · iexact IST
                                                                    ihave IST :=
                                                                      (IstHelp_nested_equiv
                                                                        (IstEq
                                                                          (StackIM.StackHelpM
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
                                                                        ISTnested
                                                                    cNormT
                                                                    iapply
                                                                      tac_wsim_yield_N_r.{g,g+2,g+2}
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
                                                                              (StackIM.StackHelpM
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
                                                                              STATE) ⊤).mp $$
                                                                            IST
                                                                        iunfold IstHelp in ISTnested
                                                                        icases ISTnested with
                                                                          ⟨HEoffer, IST⟩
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
                                                                          exact
                                                                            CoPset.mem_full
                                                                        ihave HaccOffer :=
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
                                                                            (γ := γo)
                                                                            (P :=
                                                                              syn_offer_inv
                                                                                N γoi
                                                                                (offerb,
                                                                                  offerofs)
                                                                                reqid v'
                                                                                γs)
                                                                            HofferN
                                                                            HofferTop
                                                                            (by exact
                                                                              Iris.Std.LawfulSet.subset_refl)) $$
                                                                            OfferInv HEoffer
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
                                                                                (Ist := StackIM.Ist
                                                                                  (Γ := Γ)
                                                                                  («Σ» := «Σ»)
                                                                                  (α := α)
                                                                                  (β := β)
                                                                                  (τ := τ) mn
                                                                                  sp STATE)
                                                                                (R_s :=
                                                                                  Any.t.{g+1} ×
                                                                                    StackListMeta.{g})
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
                                                                                  (nclose N :
                                                                                      CoPset) \
                                                                                    (↑(offerN N) :
                                                                                      CoPset))
                                                                                (n := n + 1)
                                                                                (P := _)
                                                                                (p := false)
                                                                                (i_s := _)
                                                                                (i_t := _))
                                                                            (by exact
                                                                              Iris.Std.LawfulSet.subset_refl))
                                                                        isplitl [HaccOffer]
                                                                        · iexact HaccOffer
                                                                        · iintro HopenedOffer
                                                                          iunfold
                                                                            BI.intuitionisticallyIf
                                                                            in HopenedOffer
                                                                          ieval
                                                                            (simp only
                                                                              [Bool.false_eq_true,
                                                                                ↓reduceIte])
                                                                            in HopenedOffer
                                                                          icases HopenedOffer with
                                                                            ⟨HofferBody,
                                                                              HofferDiff,
                                                                              HcloseOffer⟩
                                                                          ihave HofferInv :=
                                                                            (sl_red (β := β)
                                                                              (syn_offer_inv
                                                                                (Γ := Γ)
                                                                                («Σ» := «Σ»)
                                                                                (α := α)
                                                                                (β := β)
                                                                                (τ := τ)
                                                                                (n := n) N
                                                                                γoi
                                                                                (offerb,
                                                                                  offerofs)
                                                                                reqid v' γs)
                                                                              (offer_inv
                                                                                (Γ := Γ)
                                                                                («Σ» := «Σ»)
                                                                                N γoi
                                                                                (offerb,
                                                                                  offerofs)
                                                                                reqid v'
                                                                                γs)).mp $$
                                                                              HofferBody
                                                                          iunfold offer_inv in
                                                                            HofferInv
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
                                                                                        (offerb,
                                                                                          offerofs + 1),
                                                                                      Vint 0,
                                                                                      Vint 1] :
                                                                                        List
                                                                                          val.{g+1})↑) :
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
                                                                                rw
                                                                                  [bool_decide_eq_true]
                                                                                exact
                                                                                  StackIMCommon.mem_cas_not_mem_helping_exports
                                                                                    mn }
                                                                          _atomicRewriteT
                                                                            (unfold
                                                                                SModTr.HoareCall;
                                                                              rw [hCasSpec.eq])
                                                                          cNormT
                                                                          cStepsT
                                                                          iapply
                                                                            (MemTactics.wsim_mem_cas_int_emp_memA
                                                                              (Γ := Γ)
                                                                              («Σ» := «Σ»)
                                                                              (α := α)
                                                                              (β := β)
                                                                              (τ := τ)
                                                                              (sp := sp)
                                                                              (b := offerb)
                                                                              (ofs :=
                                                                                offerofs + 1)
                                                                              (cur := offerst)
                                                                              (old := 0)
                                                                              (new := 1)
                                                                              (E1 := nclose N)
                                                                              (E2 :=
                                                                                (nclose N :
                                                                                    CoPset) \
                                                                                  (↑(offerN N) :
                                                                                    CoPset))
                                                                              (grel := g')) $$
                                                                              %?_ Hofferst
                                                                          · exact
                                                                              StackIMCommon.stackI_fl_tgt_lookup_mem_cas
                                                                                (Γ := Γ)
                                                                                («Σ» := «Σ»)
                                                                                (α := α)
                                                                                (β := β)
                                                                                (τ := τ) mn sp
                                                                          · iintro Hofferst
                                                                            letI hOfferCasDown :
                                                                                COptionNorm
                                                                                  (Any.downcast
                                                                                    (T :=
                                                                                      val.{g+1})
                                                                                    ((((Vint
                                                                                        offerst) :
                                                                                        val.{g+1})↑) :
                                                                                      Any.t.{g+1}))
                                                                                  (some
                                                                                    (Vint offerst :
                                                                                      val.{g+1})) :=
                                                                              ⟨Any.upcast_downcast
                                                                                (Vint offerst :
                                                                                  val.{g+1})⟩
                                                                            cStepsT
                                                                            by_cases Hstate0 :
                                                                                offerst = 0
                                                                            · subst offerst
                                                                              ieval (simp) in
                                                                                Hofferst HofferCase
                                                                              icases HofferCase with
                                                                                ⟨Hofferv, Hoffer⟩
                                                                              clear CIH
                                                                              iapply
                                                                                (wsim_mono_knowledge
                                                                                  (Γ := Γ)
                                                                                  («Σ» := «Σ»)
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
                                                                                    StackIM.Ist
                                                                                      (Γ := Γ)
                                                                                      («Σ» := «Σ»)
                                                                                      (α := α)
                                                                                      (β := β)
                                                                                      (τ := τ)
                                                                                      mn sp STATE)
                                                                                  (Ep :=
                                                                                    (nclose N,
                                                                                      (nclose N :
                                                                                          CoPset) \
                                                                                        (↑(offerN N) :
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
                                                                                cForceS
                                                                                  (ULift.up true :
                                                                                    ULift.{g+2,0} Bool)
                                                                                cStepsS
                                                                                cNormS
                                                                                cStepS
                                                                                letI hHelpSpec :
                                                                                    COptionNorm
                                                                                      (PartialMap.get?
                                                                                        ((∅ :
                                                                                          specmap.{g+1}
                                                                                            «Σ»).1)
                                                                                        (fname.funid
                                                                                          (Helping.help mn)))
                                                                                      none :=
                                                                                  ⟨Iris.Std.lookup_empty⟩
                                                                                _atomicRewriteS
                                                                                  (rw [hHelpSpec.eq])
                                                                                _atomicRewriteS
                                                                                  (unfold
                                                                                    SModTr.HoareCall)
                                                                                _atomicRewriteS
                                                                                  (simp only)
                                                                                _atomicRewriteS
                                                                                  (unfold
                                                                                    SModTr.triggerCall)
                                                                                _atomicRewriteS
                                                                                  (unfold
                                                                                      itreeS.trigger
                                                                                      ITree.trigger
                                                                                    <;> rw [SBRed.vis])
                                                                                _atomicRewriteS
                                                                                  (simp
                                                                                    [msk_scp,
                                                                                      msk_true,
                                                                                      SB.msk_default,
                                                                                      subevent_call_cris_eq,
                                                                                      SBRed.ret,
                                                                                      SRed.ret,
                                                                                      itreeS.bind_ret_l])
                                                                                _atomicRewriteS
                                                                                  (rw
                                                                                    [itreeS.bind_vis])
                                                                                _atomicRewriteS
                                                                                  (simp only
                                                                                    [itreeS.bind_ret_l])
                                                                                _atomicRewriteS
                                                                                  (exact
                                                                                    (by
                                                                                      simpa
                                                                                        [itreeS.vis]
                                                                                        using
                                                                                          (bind_trigger_vis
                                                                                            (E :=
                                                                                              callE.{g+1})
                                                                                            (F :=
                                                                                              crisE.{g+1}
                                                                                                «Σ»)
                                                                                            (callE.Call
                                                                                              (Helping.help
                                                                                                mn)
                                                                                              (Any.upcast
                                                                                                (T :=
                                                                                                  HelpNamespace.{g})
                                                                                                (ULift.up
                                                                                                  (some
                                                                                                    N))))
                                                                                            _).symm))
                                                                                have HfindHelp :
                                                                                    PartialMap.get?
                                                                                        (sandbox_fnsemmap
                                                                                          (Mod.fnsems
                                                                                            (StackIM.StackMMod
                                                                                              (Γ := Γ)
                                                                                              («Σ» := «Σ»)
                                                                                              (α := α)
                                                                                              (β := β)
                                                                                              (τ := τ)
                                                                                              mn sp)))
                                                                                        (fname.funid
                                                                                          (Helping.help
                                                                                            mn)) =
                                                                                      some
                                                                                        (some
                                                                                          (StackIMCommon.helpingOn_help_body
                                                                                            (Γ := Γ)
                                                                                            («Σ» := «Σ»)
                                                                                            (α := α)
                                                                                            (β := β)
                                                                                            (τ := τ)
                                                                                            mn)) := by
                                                                                  simpa
                                                                                    [StackIM.StackMMod,
                                                                                      StackIM.HelpingOn,
                                                                                      StackIM.MemA,
                                                                                      StackIM.SchI,
                                                                                      StackIMCommon.StackMMod,
                                                                                      StackIMCommon.HelpingOn,
                                                                                      StackIMCommon.MemA,
                                                                                      StackIMCommon.SchI]
                                                                                    using
                                                                                      StackIMCommon.stackM_fl_src_lookup_helping_help
                                                                                        (Γ := Γ)
                                                                                        («Σ» := «Σ»)
                                                                                        (α := α)
                                                                                        (β := β)
                                                                                        (τ := τ)
                                                                                        mn sp
                                                                                iapply
                                                                                  (wsim_inline_src
                                                                                    (fn :=
                                                                                      Helping.help mn)
                                                                                    (f_s :=
                                                                                      StackIMCommon.helpingOn_help_body
                                                                                        (Γ := Γ)
                                                                                        («Σ» := «Σ»)
                                                                                        (α := α)
                                                                                        (β := β)
                                                                                        (τ := τ)
                                                                                        mn))
                                                                                · exact HfindHelp
                                                                                unfold
                                                                                  StackIMCommon.helpingOn_help_body
                                                                                  StackIMCommon.helpingOn_help_fnsem
                                                                                  SB.sandbox_body
                                                                                  SModTr.trans_fnsem
                                                                                  SModTr.HoareFun
                                                                                  SModTr.trans
                                                                                cNormS
                                                                                cStepsS
                                                                                prependRetT ()
                                                                                iapply
                                                                                  (wsim_helping_help_ibot
                                                                                    (Γ := Γ)
                                                                                    («Σ» := «Σ»)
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
                                                                                        StackListMeta.{g})
                                                                                    (R_t :=
                                                                                      Any.t.{g+1})
                                                                                    (RR := _)
                                                                                    (reqid := reqid)
                                                                                    (N := N)
                                                                                    (N2 := N)
                                                                                    (E :=
                                                                                      (nclose N :
                                                                                          CoPset) \
                                                                                        (↑(offerN N) :
                                                                                          CoPset))
                                                                                    (arg :=
                                                                                      stack_help_arg_sany
                                                                                        v' γs)
                                                                                    (Ist :=
                                                                                      StackIM.Ist
                                                                                        (Γ := Γ)
                                                                                        («Σ» := «Σ»)
                                                                                        (α := α)
                                                                                        (β := β)
                                                                                        (τ := τ)
                                                                                        mn sp STATE)
                                                                                    (ps := true)
                                                                                    (pt := true)
                                                                                    (ktr_s := _)
                                                                                    (itr_t := _)
                                                                                    (ktr_t := _)) $$
                                                                                  Hoffer
                                                                                iexists (n + 1)
                                                                                ihave HcloseOfferLater :=
                                                                                  BI.and_elim_r $$
                                                                                    HcloseOffer
                                                                                let CloseOffer :
                                                                                    iProp «Σ» :=
                                                                                  iprop(
                                                                                    GTermSem.t
                                                                                          (β := β) n
                                                                                          (syn_offer_inv
                                                                                            (Γ := Γ)
                                                                                            («Σ» := «Σ»)
                                                                                            (α := α)
                                                                                            (β := β)
                                                                                            (τ := τ)
                                                                                            (n := n)
                                                                                            N γoi
                                                                                            (offerb,
                                                                                              offerofs)
                                                                                            reqid v'
                                                                                            γs) -∗
                                                                                      hinv_ownE
                                                                                          (hhelp :=
                                                                                            inferInstance)
                                                                                          ((⊤ :
                                                                                              CoPset) \
                                                                                            (↑(offerN N) :
                                                                                              CoPset)) -∗
                                                                                        uPred_fupd
                                                                                          (Γ := Γ)
                                                                                          («Σ» := «Σ»)
                                                                                          (α := α)
                                                                                          (β := β)
                                                                                          (n + 1)
                                                                                          (nclose N)
                                                                                          (nclose N)
                                                                                          (nclose N)
                                                                                          (hinv_ownE
                                                                                            (hhelp :=
                                                                                              inferInstance)
                                                                                            ⊤))
                                                                                let Rest : iProp «Σ» :=
                                                                                  iprop(
                                                                                    □ (hinv
                                                                                          (Γ := Γ)
                                                                                          («Σ» := «Σ»)
                                                                                          (α := α)
                                                                                          (τ := τ)
                                                                                          (stackN N) γ
                                                                                          (syn_stack_inv
                                                                                            (Γ := Γ)
                                                                                            («Σ» := «Σ»)
                                                                                            (α := α)
                                                                                            (β := β)
                                                                                            (τ := τ)
                                                                                            (n := n)
                                                                                            N γs stackb
                                                                                            stackofs)) ∗
                                                                                      mem_points_to_singleton
                                                                                          («Σ» := «Σ»)
                                                                                          (headb,
                                                                                            headofs + 1)
                                                                                          (DFrac.own
                                                                                            (q₁ / 2))
                                                                                          stackrep ∗
                                                                                      (IstEq
                                                                                              (StackIM.StackHelpM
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
                                                                                              STATE) ∗
                                                                                        hinv_ownE
                                                                                            (hhelp :=
                                                                                              inferInstance)
                                                                                            ((⊤ :
                                                                                                CoPset) \
                                                                                              (↑(offerN N) :
                                                                                                CoPset)) ∗
                                                                                          mem_points_to_singleton
                                                                                              («Σ» := «Σ»)
                                                                                              (offerb,
                                                                                                offerofs + 1)
                                                                                              (DFrac.own
                                                                                                (1 : Qp))
                                                                                              (Vint 1) ∗
                                                                                            mem_points_to_singleton
                                                                                              («Σ» := «Σ»)
                                                                                              (offerb,
                                                                                                offerofs)
                                                                                              (DFrac.own
                                                                                                (1 : Qp))
                                                                                              v')
                                                                                ihave HRest : Rest $$
                                                                                    [Hinv «↦next» IST
                                                                                      HofferDiff Hofferst
                                                                                      Hofferv]
                                                                                · dsimp [Rest]
                                                                                  isplitl []
                                                                                  · iexact Hinv
                                                                                  · isplitl [«↦next»]
                                                                                    · iexact «↦next»
                                                                                    · isplitl [IST]
                                                                                      · iexact IST
                                                                                      · isplitl
                                                                                          [HofferDiff]
                                                                                        · iexact
                                                                                            HofferDiff
                                                                                        · isplitl
                                                                                            [Hofferst]
                                                                                          · iexact
                                                                                              Hofferst
                                                                                          · iexact
                                                                                              Hofferv
                                                                                ihave Hframed :
                                                                                    uPred_fupd
                                                                                      (Γ := Γ)
                                                                                      («Σ» := «Σ»)
                                                                                      (α := α)
                                                                                      (β := β)
                                                                                      (n + 1)
                                                                                      (nclose N)
                                                                                      ((nclose N :
                                                                                          CoPset) \
                                                                                        (↑(offerN N) :
                                                                                          CoPset))
                                                                                      (nclose N)
                                                                                      iprop(CloseOffer ∗
                                                                                        Rest) $$
                                                                                    [HcloseOfferLater
                                                                                      HRest]
                                                                                · iapply
                                                                                    (uPred_fupd_frame_r
                                                                                      (Γ := Γ)
                                                                                      («Σ» := «Σ»)
                                                                                      (α := α)
                                                                                      (β := β)
                                                                                      (n + 1)
                                                                                      (nclose N)
                                                                                      ((nclose N :
                                                                                          CoPset) \
                                                                                        (↑(offerN N) :
                                                                                          CoPset))
                                                                                      (nclose N)
                                                                                      CloseOffer Rest)
                                                                                  isplitl
                                                                                    [HcloseOfferLater]
                                                                                  · iexact
                                                                                      HcloseOfferLater
                                                                                  · iexact HRest
                                                                                iapply
                                                                                  (uPred_fupd_mono
                                                                                    (Γ := Γ)
                                                                                    («Σ» := «Σ»)
                                                                                    (α := α)
                                                                                    (β := β)
                                                                                    (n + 1)
                                                                                    (nclose N)
                                                                                    ((nclose N :
                                                                                        CoPset) \
                                                                                      (↑(offerN N) :
                                                                                        CoPset))
                                                                                    (nclose N)
                                                                                    iprop(CloseOffer ∗ Rest)
                                                                                    _)
                                                                                · iintro Hpacked
                                                                                  icases Hpacked with
                                                                                    ⟨HcloseOfferLater,
                                                                                      HRest⟩
                                                                                  ieval
                                                                                    (dsimp only [Rest]) in
                                                                                    HRest
                                                                                  icases HRest with
                                                                                    ⟨Hinv, «↦next», IST,
                                                                                      HofferDiff, Hofferst,
                                                                                      Hofferv⟩
                                                                                  aUnfoldS
                                                                                  cNormS
                                                                                  sYieldS
                                                                                  cStepsS
                                                                                  replace_s
                                                                                  · unfold
                                                                                      CRIS.StackM.jobCode
                                                                                    rfl
                                                                                  · letI hHelpArgDown :
                                                                                        COptionNorm
                                                                                          (SAny.downcast
                                                                                            (T :=
                                                                                              StackJobArgSAny.{g})
                                                                                            (stack_help_arg_sany
                                                                                              v' γs))
                                                                                          (some
                                                                                            (StackHdr.val_shrink
                                                                                                v',
                                                                                              γs)) :=
                                                                                      ⟨SAny.upcast_downcast
                                                                                        (T :=
                                                                                          StackJobArgSAny.{g})
                                                                                        (StackHdr.val_shrink
                                                                                            v',
                                                                                          γs)⟩
                                                                                    rw [hHelpArgDown.eq]
                                                                                    cNormS
                                                                                    rw
                                                                                      [StackHdr.val_lift_shrink]
                                                                                    cNormS
                                                                                    try simp only
                                                                                      [itreeS.bind_ret_l,
                                                                                        itreeS.bind_ret_r,
                                                                                        SRed.ret,
                                                                                        SBRed.ret]
                                                                                    letI cMaskPassInnerTake :
                                                                                        CMaskPass
                                                                                          (msk_pure
                                                                                            («Σ» := «Σ»))
                                                                                          (subevent
                                                                                            (E :=
                                                                                              coreE.{g+1})
                                                                                            (F :=
                                                                                              crisE.{g+1}
                                                                                                «Σ»)
                                                                                            StackListMeta.{g}
                                                                                            (coreE.Take
                                                                                              StackListMeta.{g})) :=
                                                                                      { eq := by
                                                                                          simp
                                                                                            [msk_pure,
                                                                                              SB.msk_default,
                                                                                              subevent_core_cris_eq] }
                                                                                    letI cMaskPassOuterTake :
                                                                                        CMaskPass
                                                                                          (msk_scp
                                                                                            (HelpingOn.scopes
                                                                                              mn)
                                                                                            (msk_true
                                                                                              («Σ» := «Σ»)))
                                                                                          (subevent
                                                                                            (E :=
                                                                                              coreE.{g+1})
                                                                                            (F :=
                                                                                              crisE.{g+1}
                                                                                                «Σ»)
                                                                                            StackListMeta.{g}
                                                                                            (coreE.Take
                                                                                              StackListMeta.{g})) :=
                                                                                      { eq := by
                                                                                          simp
                                                                                            [msk_scp,
                                                                                              msk_true,
                                                                                              SB.msk_default,
                                                                                              subevent_core_cris_eq] }
                                                                                    simp only
                                                                                      [cMaskPassInnerTake.eq]
                                                                                    cNormS
                                                                                    iapply wsim_take_src
                                                                                    iintro %lU
                                                                                    change
                                                                                      StackListMeta.{g}
                                                                                      at lU
                                                                                    cNormS
                                                                                    letI cMaskPassInnerAssume :
                                                                                        CMaskPass
                                                                                          (msk_pure
                                                                                            («Σ» := «Σ»))
                                                                                          (subevent
                                                                                            (E :=
                                                                                              agE.{g+1}
                                                                                                «Σ»)
                                                                                            (F :=
                                                                                              crisE.{g+1}
                                                                                                «Σ»)
                                                                                            EventUnit.{g+1}
                                                                                            (agE.Assume
                                                                                              (stack_content
                                                                                                γs
                                                                                                lU.down))) :=
                                                                                      { eq := by
                                                                                          simp
                                                                                            [msk_pure,
                                                                                              SB.msk_default,
                                                                                              subevent_ag_cris_eq] }
                                                                                    letI cMaskPassOuterAssume :
                                                                                        CMaskPass
                                                                                          (msk_scp
                                                                                            (HelpingOn.scopes
                                                                                              mn)
                                                                                            (msk_true
                                                                                              («Σ» := «Σ»)))
                                                                                          (subevent
                                                                                            (E :=
                                                                                              agE.{g+1}
                                                                                                «Σ»)
                                                                                            (F :=
                                                                                              crisE.{g+1}
                                                                                                «Σ»)
                                                                                            EventUnit.{g+1}
                                                                                            (agE.Assume
                                                                                              (stack_content
                                                                                                γs
                                                                                                lU.down))) :=
                                                                                      { eq := by
                                                                                          simp
                                                                                            [msk_scp,
                                                                                              msk_true,
                                                                                              SB.msk_default,
                                                                                              subevent_ag_cris_eq] }
                                                                                    simp [msk_pure, subevent_ag_cris_eq]
                                                                                    cNormS
                                                                                    iapply wsim_assume_src
                                                                                    iintro ASM
                                                                                    icases Hinv with #Hinv
                                                                                    ihave HaccStack :=
                                                                                      (hinv_acc
                                                                                        (Γ := Γ)
                                                                                        («Σ» := «Σ»)
                                                                                        (τ := τ)
                                                                                        (α := α)
                                                                                        (β := β)
                                                                                        (Ew := nclose N)
                                                                                        (E := nclose N)
                                                                                        (F :=
                                                                                          (⊤ : CoPset) \
                                                                                            (↑(offerN N) :
                                                                                              CoPset))
                                                                                        (N := stackN N)
                                                                                        (γ := γ)
                                                                                        (P :=
                                                                                          syn_stack_inv N γs
                                                                                            stackb stackofs)
                                                                                        HstackN
                                                                                        (by
                                                                                          intro i hi
                                                                                          apply Iris.Std.LawfulSet.mem_diff.mpr
                                                                                          exact ⟨CoPset.mem_full, fun hj =>
                                                                                            ndot_ne_disjoint N (by decide : "stack" ≠ "offer") i ⟨hi, hj⟩⟩)
                                                                                        (by exact
                                                                                          Iris.Std.LawfulSet.subset_refl)) $$
                                                                                        Hinv HofferDiff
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
                                                                                            (Ist := StackIM.Ist
                                                                                              (Γ := Γ)
                                                                                              («Σ» := «Σ»)
                                                                                              (α := α)
                                                                                              (β := β)
                                                                                              (τ := τ) mn sp
                                                                                              STATE)
                                                                                            (R_s := SAny.t.{g})
                                                                                            (R_t := PUnit.{g+3})
                                                                                            (g := ibot)
                                                                                            (RR := _)
                                                                                            (ps := true)
                                                                                            (pt := true)
                                                                                            (Ew := nclose N)
                                                                                            (Ew' := nclose N)
                                                                                            (E0 := nclose N)
                                                                                            (E1 :=
                                                                                              (nclose N :
                                                                                                  CoPset) \
                                                                                                (↑(stackN N) :
                                                                                                  CoPset))
                                                                                            (n := n + 1)
                                                                                            (P := _)
                                                                                            (p := false)
                                                                                            (i_s := _)
                                                                                            (i_t := _))
                                                                                        (by exact
                                                                                          Iris.Std.LawfulSet.subset_refl))
                                                                                    isplitl [HaccStack]
                                                                                    · iexact HaccStack
                                                                                    · iintro HopenedStack
                                                                                      iunfold
                                                                                        BI.intuitionisticallyIf in
                                                                                        HopenedStack
                                                                                      ieval (simp only
                                                                                        [Bool.false_eq_true,
                                                                                          ↓reduceIte]) in
                                                                                        HopenedStack
                                                                                      icases HopenedStack with
                                                                                        ⟨Hstack, HstackDiff,
                                                                                          HcloseStack⟩
                                                                                      ihave HstackInv :=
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
                                                                                            stackb stackofs)).mp $$
                                                                                          Hstack
                                                                                      iunfold stack_inv in
                                                                                        HstackInv
                                                                                      icases HstackInv as
                                                                                        (stack_rep3) HstackInv
                                                                                      icases HstackInv as
                                                                                        (offer_rep3) HstackInv
                                                                                      icases HstackInv as
                                                                                        (l3) HstackInv
                                                                                      icases HstackInv with
                                                                                        ⟨Hs, «H↦», Hlist,
                                                                                          Hoffer⟩
                                                                                      ihave %HlU :
                                                                                          ⌜lU.down = l3⌝ $$
                                                                                        [Hs ASM]
                                                                                      · iapply
                                                                                          (StackIMCommon.stack_state_auth_frag_agree
                                                                                            (Γ := Γ)
                                                                                            («Σ» := «Σ»)
                                                                                            γs l3
                                                                                            lU.down) $$
                                                                                            Hs ASM
                                                                                      rw [HlU]
                                                                                      imod
                                                                                        (StackIMCommon.stack_state_push_update
                                                                                          (Γ := Γ)
                                                                                          («Σ» := «Σ»)
                                                                                          γs l3 v') $$
                                                                                          [Hs ASM] with
                                                                                          ⟨Hs, ASM⟩
                                                                                      · iframe Hs ASM
                                                                                      cNormS
                                                                                      iapply
                                                                                        wsim_guarantee_src
                                                                                      isplitl [ASM]
                                                                                      · iexact ASM
                                                                                      · cNormS
                                                                                        cForcesS
                                                                                        iframe
                                                                                        ihave HcloseStackLater :=
                                                                                          BI.and_elim_r $$
                                                                                            HcloseStack
                                                                                        let CloseStack :
                                                                                            iProp «Σ» :=
                                                                                          iprop(
                                                                                            GTermSem.t
                                                                                                  (β := β) n
                                                                                                  (syn_stack_inv
                                                                                                    (Γ := Γ)
                                                                                                    («Σ» := «Σ»)
                                                                                                    (α := α)
                                                                                                    (β := β)
                                                                                                    (τ := τ)
                                                                                                    (n := n) N γs
                                                                                                    stackb stackofs) -∗
                                                                                              hinv_ownE
                                                                                                  (hhelp :=
                                                                                                    inferInstance)
                                                                                                  (((⊤ : CoPset) \
                                                                                                      (↑(offerN N) :
                                                                                                        CoPset)) \
                                                                                                    (↑(stackN N) :
                                                                                                      CoPset)) -∗
                                                                                                uPred_fupd
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (n + 1)
                                                                                                  (nclose N)
                                                                                                  (nclose N)
                                                                                                  (nclose N)
                                                                                                  (hinv_ownE
                                                                                                    (hhelp :=
                                                                                                      inferInstance)
                                                                                                    ((⊤ : CoPset) \
                                                                                                      (↑(offerN N) :
                                                                                                        CoPset))))
                                                                                        let RestStack :
                                                                                            iProp «Σ» :=
                                                                                          iprop(
                                                                                            CloseOffer ∗
                                                                                              mem_points_to_singleton
                                                                                                («Σ» := «Σ»)
                                                                                                (headb,
                                                                                                  headofs + 1)
                                                                                                (DFrac.own
                                                                                                  (q₁ / 2))
                                                                                                stackrep ∗
                                                                                              (IstEq
                                                                                                      (StackIM.StackHelpM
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
                                                                                                      STATE) ∗
                                                                                                mem_points_to_singleton
                                                                                                    («Σ» := «Σ»)
                                                                                                    (offerb,
                                                                                                      offerofs + 1)
                                                                                                    (DFrac.own
                                                                                                      (1 : Qp))
                                                                                                    (Vint 1) ∗
                                                                                                  mem_points_to_singleton
                                                                                                      («Σ» := «Σ»)
                                                                                                      (offerb,
                                                                                                        offerofs)
                                                                                                      (DFrac.own
                                                                                                        (1 : Qp))
                                                                                                      v' ∗
                                                                                                    hinv_ownE
                                                                                                        (hhelp :=
                                                                                                          inferInstance)
                                                                                                        (((⊤ : CoPset) \
                                                                                                            (↑(offerN N) :
                                                                                                              CoPset)) \
                                                                                                          (↑(stackN N) :
                                                                                                            CoPset)) ∗
                                                                                                      mem_points_to_singleton
                                                                                                          («Σ» := «Σ»)
                                                                                                          (stackb,
                                                                                                            stackofs)
                                                                                                          (DFrac.own
                                                                                                            (1 : Qp))
                                                                                                          stack_rep3 ∗
                                                                                                        list_inv
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            l3
                                                                                                            stack_rep3 ∗
                                                                                                          (mem_points_to_singleton
                                                                                                                («Σ» := «Σ»)
                                                                                                                (stackb,
                                                                                                                  stackofs + 1)
                                                                                                                (DFrac.own
                                                                                                                  (1 : Qp))
                                                                                                                offer_rep3 ∗
                                                                                                              is_offer
                                                                                                                (Γ := Γ)
                                                                                                                («Σ» := «Σ»)
                                                                                                                (α := α)
                                                                                                                (β := β)
                                                                                                                (τ := τ)
                                                                                                                n N γs
                                                                                                                offer_rep3) ∗
                                                                                                            own γs
                                                                                                              (stackStateAuth
                                                                                                                (v' :: l3)))
                                                                                        ihave HRestStack :
                                                                                            RestStack $$
                                                                                          [HcloseOfferLater
                                                                                            «↦next» IST
                                                                                            Hofferst Hofferv
                                                                                            HstackDiff «H↦»
                                                                                            Hlist Hoffer Hs]
                                                                                        · dsimp [RestStack]
                                                                                          iframe
                                                                                        ihave HframedStack :
                                                                                            uPred_fupd
                                                                                              (Γ := Γ)
                                                                                              («Σ» := «Σ»)
                                                                                              (α := α)
                                                                                              (β := β)
                                                                                              (n + 1)
                                                                                              (nclose N)
                                                                                              ((nclose N :
                                                                                                  CoPset) \
                                                                                                (↑(stackN N) :
                                                                                                  CoPset))
                                                                                              (nclose N)
                                                                                              iprop(CloseStack ∗
                                                                                                RestStack) $$
                                                                                          [HcloseStackLater
                                                                                            HRestStack]
                                                                                        · iapply
                                                                                            (uPred_fupd_frame_r
                                                                                              (Γ := Γ)
                                                                                              («Σ» := «Σ»)
                                                                                              (α := α)
                                                                                              (β := β)
                                                                                              (n + 1)
                                                                                              (nclose N)
                                                                                              ((nclose N :
                                                                                                  CoPset) \
                                                                                                (↑(stackN N) :
                                                                                                  CoPset))
                                                                                              (nclose N)
                                                                                              CloseStack
                                                                                              RestStack)
                                                                                          isplitl
                                                                                            [HcloseStackLater]
                                                                                          · iexact
                                                                                              HcloseStackLater
                                                                                          · iexact HRestStack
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
                                                                                                (Ist := StackIM.Ist
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ)
                                                                                                  mn sp STATE)
                                                                                                (R_s := SAny.t.{g})
                                                                                                (R_t := PUnit.{g+3})
                                                                                                (g := ibot)
                                                                                                (RR := _)
                                                                                                (ps := true)
                                                                                                (pt := true)
                                                                                                (Ew := nclose N)
                                                                                                (Ew' := nclose N)
                                                                                                (E0 :=
                                                                                                  (nclose N :
                                                                                                      CoPset) \
                                                                                                    (↑(stackN N) :
                                                                                                      CoPset))
                                                                                                (E1 := nclose N)
                                                                                                (n := n + 1)
                                                                                                (P := iprop(
                                                                                                  CloseStack ∗
                                                                                                    RestStack))
                                                                                                (p := false)
                                                                                                (i_s := _)
                                                                                                (i_t := _))
                                                                                            (by exact
                                                                                              Iris.Std.LawfulSet.subset_refl))
                                                                                        isplitl [HframedStack]
                                                                                        · iexact HframedStack
                                                                                        · iintro HpackedStack
                                                                                          iunfold
                                                                                            BI.intuitionisticallyIf in
                                                                                            HpackedStack
                                                                                          ieval (simp only
                                                                                            [Bool.false_eq_true,
                                                                                              ↓reduceIte]) in
                                                                                            HpackedStack
                                                                                          icases HpackedStack with
                                                                                            ⟨HcloseStackLater,
                                                                                              HRestStack⟩
                                                                                          ieval
                                                                                            (dsimp only [RestStack]) in
                                                                                            HRestStack
                                                                                          icases HRestStack with
                                                                                            ⟨HcloseOfferLater,
                                                                                              «↦next», IST,
                                                                                              Hofferst, Hofferv,
                                                                                              HstackDiff, «H↦»,
                                                                                              Hlist, Hoffer, Hs⟩
                                                                                          simp [ITree.on_left]
                                                                                          iapply wsim_unfold
                                                                                          iintro WINV
                                                                                          cStep
                                                                                          iframe
                                                                                          iintro #Done
                                                                                          cStepsS
                                                                                          aUnfoldS
                                                                                          _atomicRewriteS
                                                                                            (rw [SRed._bind])
                                                                                          _atomicRewriteS
                                                                                            (rw [SBRed.bind])
                                                                                          sYieldS
                                                                                          cStepsS
                                                                                          letI cMaskPassStackTake :
                                                                                              CMaskPass
                                                                                                (msk_scp
                                                                                                  CRIS.StackM.scopes
                                                                                                  (msk_true
                                                                                                    («Σ» := «Σ»)))
                                                                                                (subevent
                                                                                                  (E :=
                                                                                                    coreE.{g+1})
                                                                                                  (F :=
                                                                                                    crisE.{g+1}
                                                                                                      «Σ»)
                                                                                                  StackListMeta.{g}
                                                                                                  (coreE.Take
                                                                                                    StackListMeta.{g})) :=
                                                                                            { eq := by
                                                                                                simp
                                                                                                  [msk_scp,
                                                                                                    msk_true,
                                                                                                    SB.msk_default,
                                                                                                    subevent_core_cris_eq] }
                                                                                          _atomicRewriteS
                                                                                            (rw [SRed._vis_coreE])
                                                                                          _atomicRewriteS
                                                                                            (rw [SBRed.vis])
                                                                                          _atomicRewriteS
                                                                                            (simp only
                                                                                              [cMaskPassStackTake.eq])
                                                                                          cNormS
                                                                                          iapply wsim_take_src
                                                                                          iintro %lU2
                                                                                          change
                                                                                            StackListMeta.{g}
                                                                                            at lU2
                                                                                          cNormS
                                                                                          letI cMaskPassStackAssume :
                                                                                              CMaskPass
                                                                                                (msk_scp
                                                                                                  CRIS.StackM.scopes
                                                                                                  (msk_true
                                                                                                    («Σ» := «Σ»)))
                                                                                                (subevent
                                                                                                  (E :=
                                                                                                    agE.{g+1}
                                                                                                      «Σ»)
                                                                                                  (F :=
                                                                                                    crisE.{g+1}
                                                                                                      «Σ»)
                                                                                                  EventUnit.{g+1}
                                                                                                  (agE.Assume
                                                                                                    (stack_content
                                                                                                      γs
                                                                                                      lU2.down))) :=
                                                                                            { eq := by
                                                                                                simp
                                                                                                  [msk_scp,
                                                                                                    msk_true,
                                                                                                    SB.msk_default,
                                                                                                    subevent_ag_cris_eq] }
                                                                                          _atomicRewriteS
                                                                                            (rw [SRed._vis_agE])
                                                                                          _atomicRewriteS
                                                                                            (rw [SBRed.vis])
                                                                                          _atomicRewriteS
                                                                                            (simp only
                                                                                              [cMaskPassStackAssume.eq])
                                                                                          cNormS
                                                                                          iapply
                                                                                            wsim_assume_src
                                                                                          iintro ASM2
                                                                                          ihave %HlU2 :
                                                                                              ⌜lU2.down =
                                                                                                v' :: l3⌝ $$
                                                                                            [Hs ASM2]
                                                                                          · iapply
                                                                                              (StackIMCommon.stack_state_auth_frag_agree
                                                                                                (Γ := Γ)
                                                                                                («Σ» := «Σ»)
                                                                                                γs
                                                                                                (v' :: l3)
                                                                                                lU2.down) $$
                                                                                                Hs ASM2
                                                                                          rw [HlU2]
                                                                                          iunfold stack_content in
                                                                                            ASM2
                                                                                          have UPD :
                                                                                              stackStateAuth
                                                                                                    (v' :: l3) •
                                                                                                  stackStateFrag
                                                                                                    (v' :: l3) ~~>₀
                                                                                                stackStateAuth l3 •
                                                                                                  stackStateFrag l3 := by
                                                                                            unfold stackStateAuth
                                                                                              stackStateFrag
                                                                                            apply ulift_update
                                                                                            apply Discrete.Auth.auth_update
                                                                                            apply Discrete.LocalUpdate.option
                                                                                            exact
                                                                                              Discrete.LocalUpdate.exclusive
                                                                                                (x :=
                                                                                                  Excl.excl
                                                                                                    (v' :: l3))
                                                                                                (y :=
                                                                                                  Excl.excl
                                                                                                    (v' :: l3))
                                                                                                (x' :=
                                                                                                  Excl.excl l3)
                                                                                                trivial
                                                                                          imod
                                                                                            (own_update_2
                                                                                              (A :=
                                                                                                stackStateRA.{g})
                                                                                              γs UPD) $$
                                                                                            [Hs ASM2] with
                                                                                            Hstate
                                                                                          · isplitl [Hs]
                                                                                            · iexact Hs
                                                                                            · iexact ASM2
                                                                                          ieval
                                                                                            (rewrite [own_op]) in
                                                                                            Hstate
                                                                                          icases Hstate with
                                                                                            ⟨Hs, ASM2⟩
                                                                                          letI cMaskPassStackChoose :
                                                                                              CMaskPass
                                                                                                (msk_scp
                                                                                                  CRIS.StackM.scopes
                                                                                                  (msk_true
                                                                                                    («Σ» := «Σ»)))
                                                                                                (subevent
                                                                                                  (E :=
                                                                                                    coreE.{g+1})
                                                                                                  (F :=
                                                                                                    crisE.{g+1}
                                                                                                      «Σ»)
                                                                                                  (EventUnit.{g+1} ⊕
                                                                                                    Any.t.{g+1})
                                                                                                  (coreE.Choose
                                                                                                    (EventUnit.{g+1} ⊕
                                                                                                      Any.t.{g+1}))) :=
                                                                                            { eq := by
                                                                                                simp
                                                                                                  [msk_scp,
                                                                                                    msk_true,
                                                                                                    SB.msk_default,
                                                                                                    subevent_core_cris_eq] }
                                                                                          _atomicRewriteS
                                                                                            (rw [SRed._vis_coreE])
                                                                                          _atomicRewriteS
                                                                                            (rw [SBRed.vis])
                                                                                          _atomicRewriteS
                                                                                            (simp only
                                                                                              [cMaskPassStackChoose.eq])
                                                                                          cNormS
                                                                                          cForceS
                                                                                            (Sum.inr
                                                                                              (((v' :
                                                                                                    val.{g+1})↑) :
                                                                                                Any.t.{g+1}) :
                                                                                              EventUnit.{g+1} ⊕
                                                                                                Any.t.{g+1})
                                                                                          letI cMaskPassStackGuarantee :
                                                                                              CMaskPass
                                                                                                (msk_scp
                                                                                                  CRIS.StackM.scopes
                                                                                                  (msk_true
                                                                                                    («Σ» := «Σ»)))
                                                                                                (subevent
                                                                                                  (E :=
                                                                                                    agE.{g+1}
                                                                                                      «Σ»)
                                                                                                  (F :=
                                                                                                    crisE.{g+1}
                                                                                                      «Σ»)
                                                                                                  EventUnit.{g+1}
                                                                                                  (agE.Guarantee
                                                                                                    (stack_content
                                                                                                      γs l3))) :=
                                                                                            { eq := by
                                                                                                simp
                                                                                                  [msk_scp,
                                                                                                    msk_true,
                                                                                                    SB.msk_default,
                                                                                                    subevent_ag_cris_eq] }
                                                                                          _atomicRewriteS
                                                                                            (rw [SRed._vis_agE])
                                                                                          _atomicRewriteS
                                                                                            (rw [SBRed.vis])
                                                                                          _atomicRewriteS
                                                                                            (simp only
                                                                                              [cMaskPassStackGuarantee.eq])
                                                                                          cNormS
                                                                                          iapply
                                                                                            wsim_guarantee_src
                                                                                          isplitl [ASM2]
                                                                                          · iunfold
                                                                                              stack_content
                                                                                            iexact ASM2
                                                                                          · ihave HstackClose :
                                                                                                stack_inv
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ) n N γs
                                                                                                  stackb stackofs $$
                                                                                              [Hs «H↦» Hlist
                                                                                                Hoffer]
                                                                                            · iunfold stack_inv
                                                                                              iexists stack_rep3
                                                                                              iexists offer_rep3
                                                                                              iexists l3
                                                                                              isplitl [Hs]
                                                                                              · iexact Hs
                                                                                              · isplitl [«H↦»]
                                                                                                · iexact «H↦»
                                                                                                · isplitl [Hlist]
                                                                                                  · iexact Hlist
                                                                                                  · iexact Hoffer
                                                                                            ihave HstackSyn :=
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
                                                                                                  stackb stackofs)).mpr $$
                                                                                                HstackClose
                                                                                            ihave HEStack :=
                                                                                              HcloseStackLater $$
                                                                                                HstackSyn
                                                                                                HstackDiff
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
                                                                                                    (Ist := StackIM.Ist
                                                                                                      (Γ := Γ)
                                                                                                      («Σ» := «Σ»)
                                                                                                      (α := α)
                                                                                                      (β := β)
                                                                                                      (τ := τ)
                                                                                                      mn sp STATE)
                                                                                                    (R_s :=
                                                                                                      Any.t.{g+1} ×
                                                                                                        StackListMeta.{g})
                                                                                                    (R_t := Any.t.{g+1})
                                                                                                    (g := ibot)
                                                                                                    (RR := _)
                                                                                                    (ps := true)
                                                                                                    (pt := false)
                                                                                                    (Ew := nclose N)
                                                                                                    (Ew' := nclose N)
                                                                                                    (E0 := nclose N)
                                                                                                    (E1 := nclose N)
                                                                                                    (n := n + 1)
                                                                                                    (P :=
                                                                                                      hinv_ownE
                                                                                                        (hhelp :=
                                                                                                          inferInstance)
                                                                                                        ((⊤ : CoPset) \
                                                                                                          (↑(offerN N) :
                                                                                                            CoPset)))
                                                                                                    (p := false)
                                                                                                    (i_s := _)
                                                                                                    (i_t := _))
                                                                                                (by exact
                                                                                                  Iris.Std.LawfulSet.subset_refl))
                                                                                            isplitl [HEStack]
                                                                                            · iexact HEStack
                                                                                            · iintro HofferDiff
                                                                                              iunfold
                                                                                                BI.intuitionisticallyIf in
                                                                                                HofferDiff
                                                                                              ieval (simp only
                                                                                                [Bool.false_eq_true,
                                                                                                  ↓reduceIte]) in
                                                                                                HofferDiff
                                                                                              ihave HofferSyn :=
                                                                                                StackIMCommon.offer_inv_state_one
                                                                                                  (Γ := Γ)
                                                                                                  («Σ» := «Σ»)
                                                                                                  (α := α)
                                                                                                  (β := β)
                                                                                                  (τ := τ)
                                                                                                  n N γoi
                                                                                                  (offerb,
                                                                                                    offerofs)
                                                                                                  reqid v' γs $$
                                                                                                [Hofferst Done]
                                                                                              · isplitl [Hofferst]
                                                                                                · iexact Hofferst
                                                                                                · iexact Done
                                                                                              ihave HEOffer :=
                                                                                                HcloseOfferLater $$
                                                                                                  HofferSyn
                                                                                                  HofferDiff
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
                                                                                                        StackIM.Ist
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ)
                                                                                                          mn sp STATE)
                                                                                                      (R_s :=
                                                                                                        Any.t.{g+1} ×
                                                                                                          StackListMeta.{g})
                                                                                                      (R_t :=
                                                                                                        Any.t.{g+1})
                                                                                                      (g := ibot)
                                                                                                      (RR := _)
                                                                                                      (ps := true)
                                                                                                      (pt := false)
                                                                                                      (Ew := nclose N)
                                                                                                      (Ew' := nclose N)
                                                                                                      (E0 := nclose N)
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
                                                                                              isplitl [HEOffer]
                                                                                              · iexact HEOffer
                                                                                              · iintro HEOffer
                                                                                                iunfold
                                                                                                  BI.intuitionisticallyIf in
                                                                                                  HEOffer
                                                                                                ieval (simp only
                                                                                                  [Bool.false_eq_true,
                                                                                                    ↓reduceIte]) in
                                                                                                  HEOffer
                                                                                                ihave ISTnested :
                                                                                                    IstHelp
                                                                                                      (hhelp :=
                                                                                                        inferInstance)
                                                                                                      iprop(IstEq
                                                                                                          (StackIM.StackHelpM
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
                                                                                                          STATE) ⊤ $$
                                                                                                [HEOffer IST]
                                                                                                · iunfold IstHelp
                                                                                                  isplitl [HEOffer]
                                                                                                  · iexact HEOffer
                                                                                                  · iexact IST
                                                                                                ihave IST :=
                                                                                                  (IstHelp_nested_equiv
                                                                                                    (IstEq
                                                                                                      (StackIM.StackHelpM
                                                                                                        (Γ := Γ)
                                                                                                        («Σ» := «Σ»)
                                                                                                        (α := α)
                                                                                                        (β := β)
                                                                                                        (τ := τ)
                                                                                                        mn)
                                                                                                      STATE)
                                                                                                    (IstEq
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
                                                                                                      STATE) ⊤).mpr $$
                                                                                                    ISTnested
                                                                                                _atomicRewriteS
                                                                                                  (rw [SRed._bind])
                                                                                                _atomicRewriteS
                                                                                                  (rw [SBRed.bind])
                                                                                                iapply
                                                                                                  (wsim_yield_namespace_ir
                                                                                                    (Γ := Γ)
                                                                                                    (α := α)
                                                                                                    (β := β)
                                                                                                    (τ := τ)
                                                                                                    N
                                                                                                    (g := ibot)
                                                                                                    (msk_s :=
                                                                                                      msk_scp
                                                                                                        CRIS.StackM.scopes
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
                                                                                                    cStepsT
                                                                                                    _atomicRewriteT
                                                                                                      (rw [SRed._bind])
                                                                                                    _atomicRewriteT
                                                                                                      (rw [SBRed.bind])
                                                                                                    _atomicRewriteT
                                                                                                      (rw [itreeS.bind_bind])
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
                                                                                                    _atomicRewriteT
                                                                                                      (unfold ccallU)
                                                                                                    _atomicRewriteT
                                                                                                      (rw [SRed._bind])
                                                                                                    _atomicRewriteT
                                                                                                      (rw [SRed._call])
                                                                                                    _atomicRewriteT
                                                                                                      (rw [SBRed.bind])
                                                                                                    _atomicRewriteT
                                                                                                      (rw [SBRed.tau])
                                                                                                    _atomicRewriteT
                                                                                                      (unfold
                                                                                                          SModTr.HoareCall;
                                                                                                        rw [hCmpSpec.eq])
                                                                                                    cNormT
                                                                                                    cStepsT
                                                                                                    _atomicRewriteT
                                                                                                      (rw [SBRed.vis])
                                                                                                    _atomicRewriteT
                                                                                                      (simp only [cMaskPassOfferCmp0.eq, cond_true, SBRed.ret])
                                                                                                    _atomicRewriteT
                                                                                                      (rw [itreeS.bind_vis])
                                                                                                    _atomicRewriteT
                                                                                                      (simp only
                                                                                                        [itreeS.bind_ret_l])
                                                                                                    _atomicRewriteT
                                                                                                      (exact
                                                                                                        (by
                                                                                                          simpa
                                                                                                            [itreeS.vis]
                                                                                                            using
                                                                                                              (bind_trigger_vis
                                                                                                                (E :=
                                                                                                                  callE.{g+1})
                                                                                                                (F :=
                                                                                                                  crisE.{g+1}
                                                                                                                    «Σ»)
                                                                                                                (callE.Call
                                                                                                                  (fn_name
                                                                                                                    MemHdr.cmp.{g+1})
                                                                                                                  ((([Vint 0,
                                                                                                                        Vint 0] :
                                                                                                                    List val.{g+1})↑) :
                                                                                                                    Any.t.{g+1}))
                                                                                                                _).symm))
                                                                                                    replace_t
                                                                                                    all_goals
                                                                                                      try exact CProgNormT.eq
                                                                                                    have hMemOfferCmp0
                                                                                                        (k : Any.t.{g+1} →
                                                                                                          itree
                                                                                                            (crisE.{g+1} «Σ»)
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
                                                                                                          StackIM.Ist
                                                                                                            (Γ := Γ)
                                                                                                            («Σ» := «Σ»)
                                                                                                            (α := α)
                                                                                                            (β := β)
                                                                                                            (τ := τ)
                                                                                                            mn sp STATE)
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
                                                                                                        (grel := ibot)
                                                                                                        (StackIMCommon.stackI_fl_tgt_lookup_mem_cmp
                                                                                                          (Γ := Γ)
                                                                                                          («Σ» := «Σ»)
                                                                                                          (α := α)
                                                                                                          (β := β)
                                                                                                          (τ := τ)
                                                                                                          mn sp)
                                                                                                        (StackIMCommon.stack_memA_mask_img
                                                                                                          («Σ» := «Σ»)))
                                                                                                    letI hOfferCmpRet1 :
                                                                                                        COptionNorm
                                                                                                          (Any.downcast
                                                                                                            (T := val.{g+1})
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
                                                                                                    _atomicRewriteT
                                                                                                      (simp
                                                                                                        [hOfferCmpRet1.eq,
                                                                                                          unwrapU,
                                                                                                          SRed._ret,
                                                                                                          SBRed.ret,
                                                                                                          itreeS.bind_ret_l])
                                                                                                    cStepsT
                                                                                                    _atomicRewriteT
                                                                                                      (rw [SRed._bind])
                                                                                                    _atomicRewriteT
                                                                                                      (rw [SBRed.bind])
                                                                                                    _atomicRewriteT
                                                                                                      (rw [itreeS.bind_bind])
                                                                                                    iapply
                                                                                                      (wsim_yield_namespace_ir
                                                                                                        (Γ := Γ)
                                                                                                        (α := α)
                                                                                                        (β := β)
                                                                                                        (τ := τ)
                                                                                                        N
                                                                                                        (g := ibot)
                                                                                                        (msk_s :=
                                                                                                          msk_scp
                                                                                                            CRIS.StackM.scopes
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
                                                                                                        cStepsT
                                                                                                        _atomicRewriteT
                                                                                                          (rw [SRed._bind])
                                                                                                        _atomicRewriteT
                                                                                                          (rw [SBRed.bind])
                                                                                                        _atomicRewriteT
                                                                                                          (rw [itreeS.bind_bind])
                                                                                                        cNormT
                                                                                                        iapply
                                                                                                          tac_wsim_yield_N_r.{g,g+2,g+2}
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
                                                                                                            letI cMaskPassOfferValueLoad :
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
                                                                                                                      (fn_name
                                                                                                                        MemHdr.load.{g+1})
                                                                                                                      ((([Vptr
                                                                                                                            (offerb,
                                                                                                                              offerofs)] :
                                                                                                                          List val.{g+1})↑) :
                                                                                                                        Any.t.{g+1}))) :=
                                                                                                              { eq := by
                                                                                                                  simp
                                                                                                                    [CFilter.msk_filter_out,
                                                                                                                      msk_real,
                                                                                                                      msk_scp,
                                                                                                                      msk_true,
                                                                                                                      MemHdr.load,
                                                                                                                      fn_name,
                                                                                                                      fnsig]
                                                                                                                  rw
                                                                                                                    [bool_decide_eq_true]
                                                                                                                  exact
                                                                                                                    StackIMCommon.mem_load_not_mem_helping_exports
                                                                                                                      mn }
                                                                                                            _atomicRewriteT
                                                                                                              (rw [← subevent_call_cris_eq, SRed._vis_call])
                                                                                                            _atomicRewriteT
                                                                                                              (rw [SBRed.tau])
                                                                                                            _atomicRewriteT
                                                                                                              (unfold
                                                                                                                  SModTr.HoareCall;
                                                                                                                rw [hLoadSpec.eq])
                                                                                                            cNormT
                                                                                                            cStepsT
                                                                                                            _atomicRewriteT
                                                                                                              (rw [SBRed.vis])
                                                                                                            _atomicRewriteT
                                                                                                              (simp only [cMaskPassOfferValueLoad.eq, cond_true, SBRed.ret])
                                                                                                            _atomicRewriteT
                                                                                                              (rw [itreeS.bind_vis])
                                                                                                            _atomicRewriteT
                                                                                                              (simp only
                                                                                                                [itreeS.bind_ret_l])
                                                                                                            _atomicRewriteT
                                                                                                              (exact
                                                                                                                (by
                                                                                                                  simpa
                                                                                                                    [itreeS.vis]
                                                                                                                    using
                                                                                                                      (bind_trigger_vis
                                                                                                                        (E :=
                                                                                                                          callE.{g+1})
                                                                                                                        (F :=
                                                                                                                          crisE.{g+1}
                                                                                                                            «Σ»)
                                                                                                                        (callE.Call
                                                                                                                          (fn_name
                                                                                                                            MemHdr.load.{g+1})
                                                                                                                          ((([Vptr
                                                                                                                                (offerb,
                                                                                                                                  offerofs)] :
                                                                                                                              List val.{g+1})↑) :
                                                                                                                            Any.t.{g+1}))
                                                                                                                        _).symm))
                                                                                                            replace_t
                                                                                                            all_goals
                                                                                                              try exact CProgNormT.eq
                                                                                                            have hMemOfferValueLoad
                                                                                                                (k : Any.t.{g+1} →
                                                                                                                  itree
                                                                                                                    (crisE.{g+1} «Σ»)
                                                                                                                    Any.t.{g+1}) :
                                                                                                                msim_call_tgt
                                                                                                                    (fn_name
                                                                                                                      MemHdr.load.{g+1})
                                                                                                                    ((([Vptr
                                                                                                                          (offerb,
                                                                                                                            offerofs)] :
                                                                                                                        List val.{g+1})↑) :
                                                                                                                      Any.t.{g+1}) k =
                                                                                                                  (x <-
                                                                                                                      MemTactics.mem_call
                                                                                                                        («Σ» := «Σ»)
                                                                                                                        MemHdr.load.{g+1}
                                                                                                                        [Vptr
                                                                                                                          (offerb,
                                                                                                                            offerofs)] ;;
                                                                                                                    k x) := by
                                                                                                              rfl
                                                                                                            rw [hMemOfferValueLoad]
                                                                                                            iapply
                                                                                                              (MemTactics.wsim_mem_load_memA
                                                                                                                (Γ := Γ)
                                                                                                                («Σ» := «Σ»)
                                                                                                                (α := α)
                                                                                                                (β := β)
                                                                                                                (τ := τ)
                                                                                                                (sp := sp)
                                                                                                                (b := offerb)
                                                                                                                (ofs := offerofs)
                                                                                                                (q := (1 : Qp))
                                                                                                                (v := v')
                                                                                                                (E1 := nclose N)
                                                                                                                (E2 := nclose N)
                                                                                                                (grel := ibot)) $$
                                                                                                              %?_ Hofferv
                                                                                                            · exact
                                                                                                                StackIMCommon.stackI_fl_tgt_lookup_mem_load
                                                                                                                  (Γ := Γ)
                                                                                                                  («Σ» := «Σ»)
                                                                                                                  (α := α)
                                                                                                                  (β := β)
                                                                                                                  (τ := τ)
                                                                                                                  mn sp
                                                                                                            · iintro Hofferv
                                                                                                              letI hOfferValueDown :
                                                                                                                  COptionNorm
                                                                                                                    (Any.downcast
                                                                                                                      (T := val.{g+1})
                                                                                                                      ((((v' :
                                                                                                                          val.{g+1})↑) :
                                                                                                                        Any.t.{g+1})))
                                                                                                                    (some
                                                                                                                      (v' :
                                                                                                                        val.{g+1})) :=
                                                                                                                ⟨Any.upcast_downcast
                                                                                                                  (v' :
                                                                                                                    val.{g+1})⟩
                                                                                                              cStepsT
                                                                                                              _atomicRewriteT
                                                                                                                (simp
                                                                                                                  [hOfferValueDown.eq,
                                                                                                                    unwrapU,
                                                                                                                    SRed._ret,
                                                                                                                    SBRed.ret,
                                                                                                                    itreeS.bind_ret_l])
                                                                                                              cStepsT
                                                                                                              _atomicRewriteT
                                                                                                                (rw [SRed._bind])
                                                                                                              _atomicRewriteT
                                                                                                                (rw [SBRed.bind])
                                                                                                              _atomicRewriteT
                                                                                                                (rw [itreeS.bind_bind])
                                                                                                              cNormT
                                                                                                              iapply
                                                                                                                tac_wsim_yield_N_r.{g,g+2,g+2}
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
                                                                                                                  sYieldS
                                                                                                                  _atomicRewriteS
                                                                                                                    (simp
                                                                                                                      [SRed._ret,
                                                                                                                        SBRed.ret])
                                                                                                                  _atomicRewriteT
                                                                                                                    (simp
                                                                                                                      [SRed._ret,
                                                                                                                        SBRed.ret,
                                                                                                                        itreeS.bind_ret_l])
                                                                                                                  cStepsS
                                                                                                                  cStepsT
                                                                                                                  iapply wsim_unfold
                                                                                                                  iintro WINV
                                                                                                                  cStep
                                                                                                                  isplitl [WINV]
                                                                                                                  · iapply own_bupd_intro
                                                                                                                    iexact WINV
                                                                                                                  · isplitl []
                                                                                                                    · ipure_intro
                                                                                                                      simp [HlU2]
                                                                                                                    · iunfold ist_with_eq
                                                                                                                      isplitl []
                                                                                                                      · ipure_intro
                                                                                                                        rfl
                                                                                                                      · iexact IST
                                                                                · iexact Hframed
                                                                            · ieval
                                                                                (simp [Hstate0]) in
                                                                                Hofferst HofferCase
                                                                              ihave HofferInvClose :
                                                                                  offer_inv
                                                                                    (Γ := Γ)
                                                                                    («Σ» := «Σ»)
                                                                                    N γoi
                                                                                    (offerb,
                                                                                      offerofs)
                                                                                    reqid v'
                                                                                    γs $$
                                                                                [Hofferst
                                                                                  HofferCase]
                                                                              · iunfold offer_inv
                                                                                iexists offerst
                                                                                ieval
                                                                                  (simp [Hstate0])
                                                                                isplitl [Hofferst]
                                                                                · iexact Hofferst
                                                                                · iexact HofferCase
                                                                              ihave HofferSyn :=
                                                                                (sl_red (β := β)
                                                                                  (syn_offer_inv
                                                                                    (Γ := Γ)
                                                                                    («Σ» := «Σ»)
                                                                                    (α := α)
                                                                                    (β := β)
                                                                                    (τ := τ)
                                                                                    (n := n) N
                                                                                    γoi
                                                                                    (offerb,
                                                                                      offerofs)
                                                                                    reqid v'
                                                                                    γs)
                                                                                  (offer_inv
                                                                                    (Γ := Γ)
                                                                                    («Σ» := «Σ»)
                                                                                    N γoi
                                                                                    (offerb,
                                                                                      offerofs)
                                                                                    reqid v'
                                                                                    γs)).mpr $$
                                                                                  HofferInvClose
                                                                              ihave HcloseOffer1 :=
                                                                                BI.and_elim_l $$
                                                                                  HcloseOffer
                                                                              ihave HEoffer :=
                                                                                HcloseOffer1 $$
                                                                                  HofferSyn
                                                                                  HofferDiff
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
                                                                                      (Ist := StackIM.Ist
                                                                                        (Γ := Γ)
                                                                                        («Σ» := «Σ»)
                                                                                        (α := α)
                                                                                        (β := β)
                                                                                        (τ := τ)
                                                                                        mn sp
                                                                                        STATE)
                                                                                      (R_s :=
                                                                                        Any.t.{g+1} ×
                                                                                          StackListMeta.{g})
                                                                                      (R_t :=
                                                                                        Any.t.{g+1})
                                                                                      (g := g')
                                                                                      (RR := _)
                                                                                      (ps := true)
                                                                                      (pt := true)
                                                                                      (Ew := nclose N)
                                                                                      (Ew' := nclose N)
                                                                                      (E0 :=
                                                                                        (nclose N :
                                                                                            CoPset) \
                                                                                          (↑(offerN N) :
                                                                                            CoPset))
                                                                                      (E1 := nclose N)
                                                                                      (n := n + 1)
                                                                                      (P := hinv_ownE
                                                                                        (hhelp :=
                                                                                          inferInstance)
                                                                                        ⊤)
                                                                                      (p := false)
                                                                                      (i_s := _)
                                                                                      (i_t := _))
                                                                                  (by exact
                                                                                    Iris.Std.LawfulSet.subset_refl))
                                                                              isplitl [HEoffer]
                                                                              · iexact HEoffer
                                                                              · iintro HEoffer
                                                                                iunfold
                                                                                  BI.intuitionisticallyIf
                                                                                  in HEoffer
                                                                                ieval (simp only
                                                                                  [Bool.false_eq_true,
                                                                                    ↓reduceIte]) in
                                                                                  HEoffer
                                                                                ihave ISTnested :
                                                                                    IstHelp
                                                                                      (hhelp :=
                                                                                        inferInstance)
                                                                                      iprop(IstEq
                                                                                          (StackIM.StackHelpM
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
                                                                                          STATE) ⊤ $$
                                                                                  [HEoffer IST]
                                                                                · iunfold IstHelp
                                                                                  isplitl [HEoffer]
                                                                                  · iexact HEoffer
                                                                                  · iexact IST
                                                                                ihave IST :=
                                                                                  (IstHelp_nested_equiv
                                                                                    (IstEq
                                                                                      (StackIM.StackHelpM
                                                                                        (Γ := Γ)
                                                                                        («Σ» := «Σ»)
                                                                                        (α := α)
                                                                                        (β := β)
                                                                                        (τ := τ)
                                                                                        mn)
                                                                                      STATE)
                                                                                    (IstEq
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
                                                                                      STATE) ⊤).mpr $$
                                                                                    ISTnested
                                                                                cNormT
                                                                                iapply
                                                                                  tac_wsim_yield_N_r.{g,g+2,g+2}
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
                                                                                    letI cMaskPassOfferCmpFail :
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
                                                                                              ((([Vint offerst,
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
                                                                                    have hMemOfferCmpFail
                                                                                        (k : Any.t.{g+1} →
                                                                                          itree
                                                                                            (crisE.{g+1} «Σ»)
                                                                                            Any.t.{g+1}) :
                                                                                        msim_call_tgt
                                                                                            (fn_name
                                                                                              MemHdr.cmp.{g+1})
                                                                                            ((([Vint offerst,
                                                                                                  Vint 0] :
                                                                                              List val.{g+1})↑) :
                                                                                              Any.t.{g+1}) k =
                                                                                          (x <-
                                                                                              MemTactics.mem_call
                                                                                                («Σ» := «Σ»)
                                                                                                MemHdr.cmp.{g+1}
                                                                                                [Vint offerst,
                                                                                                  Vint 0] ;;
                                                                                            k x) := by
                                                                                      rfl
                                                                                    rw [hMemOfferCmpFail]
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
                                                                                          StackIM.Ist
                                                                                            (Γ := Γ)
                                                                                            («Σ» := «Σ»)
                                                                                            (α := α)
                                                                                            (β := β)
                                                                                            (τ := τ)
                                                                                            mn sp STATE)
                                                                                        (RR := _)
                                                                                        (ps := true)
                                                                                        (pt := true)
                                                                                        (sp := sp)
                                                                                        (n1 := offerst)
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
                                                                                          (τ := τ)
                                                                                          mn sp)
                                                                                        (StackIMCommon.stack_memA_mask_img
                                                                                          («Σ» := «Σ»)))
                                                                                    letI hOfferCmpRet0 :
                                                                                        COptionNorm
                                                                                          (Any.downcast
                                                                                            (T := val.{g+1})
                                                                                            ((((Vint 0 :
                                                                                                val.{g+1})↑) :
                                                                                              Any.t.{g+1})))
                                                                                          (some
                                                                                            (Vint 0 :
                                                                                              val.{g+1})) :=
                                                                                      ⟨Any.upcast_downcast
                                                                                        (Vint 0 :
                                                                                          val.{g+1})⟩
                                                                                    cStepsT
                                                                                    _atomicRewriteT
                                                                                      (simp [Hstate0])
                                                                                    cStepsT
                                                                                    simp only
                                                                                      [ITree.on_left]
                                                                                    cNormT
                                                                                    iapply
                                                                                      tac_wsim_yield_N_r.{g,g+2,g+2}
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
                                                                                        cStepsT
                                                                                        _atomicRewriteT (rw [sandbox_trans_bind_ret])
                                                                                        have CIHloop :=
                                                                                          CIH γs
                                                                                        simp only
                                                                                          [Any.upcast_downcast, CRIS.StackI._pop, hArgs.eq, Iris.Std.LawfulSet.union_empty_left]
                                                                                          at CIHloop
                                                                                        cByCoind CIHloop
                                                                                        iexact Hinv
                                                              | Vundef =>
                                                                  iunfold is_offer in Hoffer2
                                                                  ieval (simp) in Hoffer2
                                                                  iexfalso
                                                                  iexact Hoffer2

end StackIM

end

end CRIS
