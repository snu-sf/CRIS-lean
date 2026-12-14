/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader
public import CRIS.Library.Scheduler.Atomic
public import ClightPlus.Mem.IA.ClightPlusMemIAproofCapture
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Shared actual U/N memory-initialization execution

Executes the existing init_mem bodies and capture loop with arbitrary sandboxed
function maps and two linear views of the same memory relation. CAPTURE is a
static annotation lookup; no initialized state or behavioral body proof is
assumed.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ClightPlusMemUNInitBody

open ClightPlusMemIAproof_capture

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})
variable (SpMem : specmap.{0} «Σ»)
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»)))

def sourceBody : fbody.{0} «Σ» := SB.sandbox_body
  (msk_scp MemN.scopes msk_true, SModTr.trans_fnsem (Γ := Γ) (β := β) SpMem
    (fsp_some (MemA.init_mem_spec («Σ» := «Σ») genv),cfunN MemName.init_mem (MemN.init_mem genv)))
def targetBody : fbody.{0} «Σ» := SB.sandbox_body
  (MemI.mask, SModTr.trans_fnsem (Γ := Γ) (β := β) (∅ : specmap «Σ»)
    (none, FailureMode.cfun .U (fntyp (List String) Unit) (MemI.init_mem_mode genv .U)))

variable [STATE : stateGS «Σ»]
/-- Execute the actual memory initialization and capture loop. The two linear
views retain the complete memory invariant across returns and paired calls. -/
theorem wsim_body
    (CAPTURE : PartialMap.get? SpMem.1 (fid MemName.capture) =
      some (MemA.capture_spec («Σ» := «Σ») : fspec_rel «Σ»))
    (Ist : iProp «Σ»)
    (TO : Ist ⊢ MemUNProof.Ist genv STATE)
    (FROM : MemUNProof.Ist genv STATE ⊢ Ist)
    (arg : Any.t.{0}) (ps pt : Bool) : Ist ⊢
    wsim (Γ := Γ) (β := β)
      (fl_s)
      (fl_t)
      (Ist) (∅,∅) ibot Any.t Any.t
      (ist_with_eq (Ist)) ps pt
      (sourceBody (Γ := Γ) (β := β) (τ := τ) genv SpMem arg)
      (targetBody (Γ := Γ) (β := β) (τ := τ) genv arg) := by
  iintro IST
  unfold sourceBody targetBody SB.sandbox_body
  unfold SModTr.trans_fnsem SModTr.HoareFun fsp_some
  try dsimp only
  unfold SModTr.takeFSpec SModTr.takeAny SModTr.chooseAny SModTr.triggerAssume SModTr.triggerGuarantee
  unfold cfunN FailureMode.cfun
  simp only [FailureMode.unwrap]
  try dsimp only
  cNormS
  cNormT
  ihave IST := TO $$ IST
  letI hNormMaskTake :
      (X : Type 1) →
        HNormBool ((msk_scp MemN.scopes (msk_true («Σ» := «Σ»))) _ (subevent X (coreE.Take X)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent X (coreE.Take X))) true := fun X =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  letI hNormMaskAssume :
      (P : iProp «Σ») →
        HNormBool ((msk_scp MemN.scopes (msk_true («Σ» := «Σ»))) _ (subevent EventUnit.{0} (agE.Assume
          P)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (agE.Assume P))) true := fun P =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  cNormS
  iapply wsim_take_src_fspec
  iintro %«public»
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MemA.init_mem_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  icases ASM with ⟨%HPRE, U⟩
  rcases HPRE with ⟨Hvarg, gwf⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  clear Hst_src Hvarg
  iunfold MemUNProof.Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEMS, MEM, %Hsim_mem, MEMOWN, INIT_RES⟩
  icases INIT_RES with (INIT_RES | INIT_RES)
  · icases INIT_RES with ⟨U2, G, #N⟩
    ihave UALL := uninit_sum ((1 : Iris.Std.Qp) / 2) ((1 : Iris.Std.Qp) / 2)
    ihave UALL := UALL $$ U
    ihave UALL := UALL $$ U2
    ieval (rewrite [Iris.Std.Qp.div_2]) in UALL
    imod update_to_init $$ UALL with #INIT
    unfold MemN.init_mem MemI.init_mem_mode
    simp only [FailureMode.ccall_N]
    cNormS
    cNormT
    iapply wsim_tau_tgt
    cNormT
    try unfold MemI.init_mem
    cNormT
    cNormT
    ihave G0 := genv_permissions_nil genv genv Pos.P1 $$ G
    iclear UALL
    istop
    let sim_goal (qs : List String) : iProp «Σ» :=
      wsim (Γ := Γ) (β := β)
        (fl_s)
        (fl_t)
        (Ist)
        (∅, ∅) ibot Any.t Any.t
        (ist_with_eq (Ist)) true true
        (SB.sandbox (msk_scp MemN.scopes (msk_true («Σ» := «Σ»)))
          (vret <- SModTr.trans (Γ := Γ) (β := β) SpMem
              (vret <- ITree.iter
                (fun bs => match bs with
                  | [] => itreeS.Ret (Sum.inr ())
                  | b :: bs' => ccallN MemName.capture [Vptr b Ptrofs.zero] ;;;
                      itreeS.Ret (Sum.inl bs'))
                (MemI.non_static_glob genv qs) ;;
                itreeS.Ret (vret↑ : Any.t)) ;;
            Vis (subevent Any.t (coreE.Choose Any.t)) fun ret =>
              Vis (subevent EventUnit (agE.Guarantee
                ((MemA.init_mem_spec genv).postcond «public» vret ret)))
                fun _ => itreeS.Ret ret))
        (x <- SB.sandbox (MemI.mask («Σ» := «Σ»))
            (SModTr.trans (Γ := Γ) (β := β) (∅ : specmap «Σ»)
              (ITree.iter
                (fun bs => match bs with
                  | [] => itreeS.Ret (Sum.inr ())
                  | b :: bs' => ccallU MemName.capture [Vptr b Ptrofs.zero] ;;;
                      itreeS.Ret (Sum.inl bs'))
                (MemI.non_static_glob genv qs))) ;;
          SB.sandbox (MemI.mask («Σ» := «Σ»))
            (SModTr.trans (Γ := Γ) (β := β) (∅ : specmap «Σ»)
              (itreeS.Ret (x↑ : Any.t))))
    change _ ⊢ sim_goal «public»
    have LOOP : ∀ (q1 q2 : List String) (mem_tgt : Mem.mem) (mem_src : memUR),
        q1 ++ q2 = «public» → sim_mem mem_src mem_tgt →
        iprop((Vnullptr ≃[m_null] Vnullptr) ∗ init ∗
          (MemI.v_mem ↦src (mem_tgt↑ : Any.t)) ∗
          (MemI.v_mem ↦tgt (mem_tgt↑ : Any.t)) ∗
          own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
          genv_permissions q1 genv genv Pos.P1) ⊢ sim_goal q2 := by
      intro q1 q2 mem_tgt mem_src Hq Hsim_mem
      induction q2 generalizing q1 mem_tgt mem_src with
      | nil =>
          have Hq' : q1 = «public» := by simpa only [List.append_nil] using Hq
          subst q1
          iintro ⟨#N, #INIT, MEMS, MEM, MEMOWN, G⟩
          dsimp only [sim_goal]
          simp only [MemI.non_static_glob]
          rw [itreeS.unfold_iter]
          cNormS
          cNormS
          rw [ITree.on_left]
          cNormS
          rw [itreeS.unfold_iter]
          cNormT
          cNormT
          rw [ITree.on_left]
          cNormT
          cNormS
          cNormS
          iapply wsim_choose_src
          iexists (((() : Unit)↑) : Any.t)
          cNormS
          iapply wsim_guarantee_src
          isplitl [G]
          · iunfold MemA.init_mem_spec, fspec_simple, fspec_mk
            isplitl []
            · ipure_intro
              rfl
            · isplitl []
              · ipure_intro
                rfl
              · isplitl [G]
                · iexact G
                · iexact N
          · cNormS
            iapply wsim_ret
            iunfold ist_with_eq
            isplitl []
            · ipure_intro
              rfl
            · iapply FROM
              iunfold MemUNProof.Ist
              iexists mem_tgt
              iexists mem_src
              isplitl [MEMS]
              · iexact MEMS
              · isplitl [MEM]
                · iexact MEM
                · isplitl []
                  · ipure_intro
                    exact Hsim_mem
                  · isplitl [MEMOWN]
                    · iexact MEMOWN
                    · iright
                      iexact INIT
      | cons qi q2 ih =>
          iintro ⟨#N, #INIT, MEMS, MEM, MEMOWN, G⟩
          cases E : (CEnv.load_genvenv genv).id2blk qi with
          | none =>
              ihave G' := genv_permissions_none q1 qi genv genv Pos.P1 E $$ G
              dsimp only [sim_goal]
              simp only [MemI.non_static_glob, E]
              have Hq' : (q1 ++ [qi]) ++ q2 = «public» := by
                simpa only [List.append_assoc, List.singleton_append] using Hq
              iapply ih (q1 ++ [qi]) mem_tgt mem_src Hq' Hsim_mem
              isplitl []
              · iexact N
              · isplitl []
                · iexact INIT
                · isplitl [MEMS]
                  · iexact MEMS
                  · isplitl [MEM]
                    · iexact MEM
                    · isplitl [MEMOWN]
                      · iexact MEMOWN
                      · iexact G'
          | some n =>
              letI passCallS : (arg : Any.t) →
                  HNormBool ((msk_scp MemN.scopes (msk_true («Σ» := «Σ»))) _ (subevent Any.t (callE.Call
                    (fn_name MemName.capture) arg)) ||
                    SB.msk_default («Σ» := «Σ») _ (subevent Any.t (callE.Call (fn_name MemName.capture)
                      arg))) true := fun arg =>
                ⟨by simp [msk_scp, msk_true, SB.msk_default, subevent_call_cris_eq]⟩
              letI passCallT : (arg : Any.t) →
                  HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent Any.t (callE.Call (fn_name
                    MemName.capture) arg)) ||
                    SB.msk_default («Σ» := «Σ») _ (subevent Any.t (callE.Call (fn_name MemName.capture)
                      arg))) true := fun arg =>
                ⟨by simp [MemI.mask, msk_real, msk_scp, msk_true,
                  SB.msk_default, subevent_call_cris_eq]⟩
              have Hspec : PartialMap.get? SpMem.1
                  (fname.funid (fn_name MemName.capture)) =
                  some (MemA.capture_spec («Σ» := «Σ») : fspec_rel «Σ») := CAPTURE
              letI : COptionNorm (PartialMap.get? SpMem.1 (fid MemName.capture))
                  (some (MemA.capture_spec («Σ» := «Σ») : fspec_rel «Σ»)) := ⟨Hspec⟩
              dsimp only [sim_goal]
              simp only [MemI.non_static_glob, E]
              aUnfoldS
              aUnfoldT
              cNormS
              cNormT
              cNormS
              cNormT
              iapply wsim_tau_tgt
              have Hempty : PartialMap.get? (∅ : specmap «Σ»).1
                  (fname.funid (fn_name MemName.capture)) = none := Iris.Std.lookup_empty
              rw [Hempty]
              iapply wsim_tau_src
              rw [Hspec]
              cNormT
              cNormS
              cNormS
              cNormS
              cases Hsim_mem with
              | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                ihave CAPINFO := genv_permissions_capture
                  q1 qi genv genv n 0 (● p) a s c gwf E $$ [G MEMOWN]
                · isplitl [G]
                  · ieval (rewrite [show Pos.of_succ_nat 0 = Pos.P1 from rfl])
                    iexact G
                  · iexact MEMOWN
                icases CAPINFO as (m b) ⟨MEMOWN, ALLOC, GWAND, #OFF, %PURE⟩
                rcases PURE with ⟨Hblk, Halloc⟩
                ieval (simp only [Nat.add_zero]) in OFF GWAND
                cForceS (Sum.inr (Sum.inl
                  (Vptr (Pos.of_succ_nat n) Ptrofs.zero, m, (1 : Iris.Std.Qp) / 2,
                    Ptrofs.zero, Unfreeable)))
                cForceS ((([Vptr (Pos.of_succ_nat n) Ptrofs.zero] : List val)↑) : Any.t)
                cNormS
                iapply wsim_guarantee_src
                isplitl [ALLOC]
                · iunfold MemA.capture_spec, add_fspec, MemA.capture_spec1,
                    fspec_simple, fspec_mk
                  isplitl []
                  · ipure_intro
                    rfl
                  · isplitl []
                    · ipure_intro
                      rfl
                    · iapply (live_offset_exchage_rev
                        (Vptr (Pos.of_succ_nat n) Ptrofs.zero) m Unfreeable
                        ((1 : Iris.Std.Qp) / 2) Ptrofs.zero)
                      iunfold has_offset
                      ieval (simp only [Hblk])
                      isplitl [ALLOC]
                      · iexact ALLOC
                      · iexact OFF
                · cNormS
                  cNormS
                  cNormT
                  ihave ISTCALL : MemUNProof.Ist genv STATE $$ [MEMS MEM MEMOWN]
                  · iunfold MemUNProof.Ist
                    iexists mem_tgt
                    iexists ((((● p, ● a), s), c) : memUR)
                    isplitl [MEMS]
                    · iexact MEMS
                    · isplitl [MEM]
                      · iexact MEM
                      · isplitl []
                        · ipure_intro
                          exact sim_mem.sim_mem_intro mem_tgt p a s c
                            SIM_CNT SIM_CONC SIM_ALLOC SIM_CA
                        · isplitl [MEMOWN]
                          · iexact MEMOWN
                          · iright
                            iexact INIT
                  ihave ISTCALL := FROM $$ ISTCALL
                  cCall [ISTCALL] as (ret) ISTCALL
                  ihave ISTCALL := TO $$ ISTCALL
                  cNormS
                  iapply wsim_take_src
                  iintro %vret
                  cNormS
                  iapply wsim_assume_src
                  iintro ASM
                  iunfold MemA.capture_spec, add_fspec, MemA.capture_spec1,
                    fspec_simple, fspec_mk in ASM
                  icases ASM with ⟨%Hvret, ASM⟩
                  icases ASM as (i) ⟨%Hret, LIVE, EQUIV⟩
                  iunfold MemUNProof.Ist in ISTCALL
                  icases ISTCALL as (mem_tgt' mem_src')
                    ⟨MEMS, MEM, %Hsim_mem', MEMOWN, INIT_RES⟩
                  icases INIT_RES with (UNINIT | _)
                  · icases UNINIT with ⟨U, _⟩
                    ihave CONTRA := uninit_init_contra ((1 : Iris.Std.Qp) / 2)
                    ihave CONTRA := CONTRA $$ U
                    ihave %HF := CONTRA $$ INIT
                    contradiction
                  · ihave HAS := live_offset_exchage
                      (Vptr (Pos.of_succ_nat n) Ptrofs.zero) m Unfreeable
                      ((1 : Iris.Std.Qp) / 2) Ptrofs.zero $$ LIVE
                    iunfold has_offset in HAS
                    ieval (simp only [Hblk]) in HAS
                    icases HAS with ⟨ALLOC, _⟩
                    ihave G' := GWAND $$ [ALLOC EQUIV]
                    · isplitl [ALLOC]
                      · iexact ALLOC
                      · iexists i
                        iexact EQUIV
                    rw [← Hvret, Hret]
                    simp only [Any.upcast_downcast]
                    cNormS
                    cNormT
                    simp only [ITree.on_left]
                    cNormS
                    cNormT
                    iapply wsim_tau_src
                    iapply wsim_tau_tgt
                    cNormS
                    cNormT
                    have Hq' : (q1 ++ [qi]) ++ q2 = «public» := by
                      simpa only [List.append_assoc, List.singleton_append] using Hq
                    have ih' := ih (q1 ++ [qi]) mem_tgt' mem_src' Hq' Hsim_mem'
                    simp only [sim_goal, SRed.bind, bind_bind, SBRed.bind] at ih'
                    simp only [SRed.bind, bind_bind, SBRed.bind]
                    iapply ih'
                    isplitl []
                    · iexact N
                    · isplitl []
                      · iexact INIT
                      · isplitl [MEMS]
                        · iexact MEMS
                        · isplitl [MEM]
                          · iexact MEM
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · ieval (rewrite [show Pos.of_succ_nat 0 = Pos.P1 from rfl]) in G'
                              iexact G'
    istart
    iintro R
    icases R with ⟨R, G⟩
    icases R with ⟨R, #INIT⟩
    icases R with ⟨R, #N⟩
    icases R with ⟨R, MEMOWN⟩
    icases R with ⟨MEMS, MEM⟩
    iapply LOOP [] «public» mem_tgt mem_src (by simp) Hsim_mem
    isplitl []
    · iexact N
    · isplitl []
      · iexact INIT
      · isplitl [MEMS]
        · iexact MEMS
        · isplitl [MEM]
          · iexact MEM
          · isplitl [MEMOWN]
            · iexact MEMOWN
            · iexact G
  · icases INIT_RES with INIT
    ihave CONTRA := uninit_init_contra ((1 : Iris.Std.Qp) / 2)
    ihave CONTRA := CONTRA $$ U
    ihave %HF := CONTRA $$ INIT
    contradiction

end ClightPlusMemUNInitBody
end
end ClightPlus
