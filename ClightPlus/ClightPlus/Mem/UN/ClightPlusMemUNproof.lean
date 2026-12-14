/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.IA.ClightPlusMemIAproof
public import ClightPlus.Mem.UN.ClightPlusMemUNproofSalloc
public import ClightPlus.Mem.UN.ClightPlusMemUNproofSfree
public import ClightPlus.Mem.UN.ClightPlusMemUNproofLoad
public import ClightPlus.Mem.UN.ClightPlusMemUNproofStore
public import ClightPlus.Mem.UN.ClightPlusMemUNproofSubptr
public import ClightPlus.Mem.UN.ClightPlusMemUNproofCmpptr
public import ClightPlus.Mem.UN.ClightPlusMemUNproofGetvalidptr
public import ClightPlus.Mem.UN.ClightPlusMemUNproofNonnull
public import ClightPlus.Mem.UN.ClightPlusMemUNproofMalloc
public import ClightPlus.Mem.UN.ClightPlusMemUNproofFree
public import ClightPlus.Mem.UN.ClightPlusMemUNproofMemcpy
public import ClightPlus.Mem.UN.ClightPlusMemUNproofCapture
public import ClightPlus.Mem.UN.ClightPlusMemUNproofInit
public import CRIS.Simulations.CtxRefine.MainAdequacy

@[expose] public section

/-! # Contextual refinement from U memory to annotated N memory

Port of the pinned `mem/UN/ClightPlusMemUNproof.v`.
-/

namespace ClightPlus
open CRIS itreeS Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace MemUNProof

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]
variable (genv : GEnv.t.{0}) (SpMem : specmap.{0} «Σ»)

/-- Every annotated operation has a contract, and every memory contract has a body. -/
theorem domain_exact (fn : fname) :
    fn ∈ FinMapDom.dom (MemN.fnsems («Σ» := «Σ») genv) ↔
      fn ∈ FinMapDom.dom (MemN.sp («Σ» := «Σ») genv).1 := by
  unfold MemN.fnsems MemN.sp MemA.sp
  dsimp only
  rw [fname_mem_dom_ofList_iff, fname_mem_dom_ofList_iff]
  rfl

/-- U and annotated N export exactly the same function names. -/
theorem domain_eq_U (fn : fname) :
    fn ∈ FinMapDom.dom (MemN.fnsems («Σ» := «Σ») genv) ↔
      fn ∈ FinMapDom.dom (MemI.fnsems («Σ» := «Σ») genv) := by
  unfold MemN.fnsems MemI.fnsems
  rw [fname_mem_dom_ofList_iff, fname_mem_dom_ofList_iff]
  rfl

set_option maxHeartbeats 2000000 in
@[rocq_alias ClightPlusMemUNproof.correct_mod]
theorem correct_mod (MemNInSp : MemN.sp genv ⊆ SpMem) :
    MemA.InitCond genv ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (β := β) contextuality.open
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
        (MemUNProof.Ist genv) := by
  iintro INIT
  iunfold ISim.t
  isplitl [INIT]
  · iunfold ISim.init_ist
    iintro %Hwf
    isplitl []
    · ipure_intro
      exact List.Subperm.refl _
    · iintro %STATE SRC TGT
      ihave ⟨%ovS, ⟨%HmemS, ⟨MEMS, _⟩⟩⟩ :=
        state_init_src_acc _ _ MemN.v_mem (by
          simp [MemN.t, SMod.to_mod, Mod.scopes, SMod.scopes,
            MemN.Mod, MemN.v_mem, MemN.scopes, MemI.v_mem, MemI.scopes, sf]) $$ SRC
      simp [MemN.t, SMod.to_mod, Mod.initial_st, SMod.initial_st,
        MemN.Mod, MemI.initial_st, MemN.v_mem, MemI.v_mem,
        Iris.Std.lookup_singleton] at HmemS
      ihave ⟨%ov, ⟨%Hmem, ⟨MEM, _⟩⟩⟩ :=
        state_init_tgt_acc _ _ MemI.v_mem (by
          simp [MemI.t, SMod.to_mod, Mod.scopes, SMod.scopes,
            MemI.Mod, MemI.v_mem, MemI.scopes, sf]) $$ TGT
      simp [MemI.t, SMod.to_mod, Mod.initial_st, SMod.initial_st,
        MemI.Mod, MemI.initial_st, MemI.v_mem,
        Iris.Std.lookup_singleton] at Hmem
      iunfold MemA.InitCond in INIT
      icases INIT with ⟨U, A, G⟩
      cases HLOAD : MemI.load_mem genv with
      | some m =>
          simp only [HLOAD] at Hmem HmemS
          subst ov
          subst ovS
          cases HALLOC : MemA.alloc_globals genv
              ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
                __pointstoRA × __allocatedRA × _blocksizeRA)
              Pos.P1 genv with
          | none =>
              have HFAIL := (init_fail_iff genv).mp HALLOC
              rw [HLOAD] at HFAIL
              contradiction
          | some res =>
              rcases res with ⟨p, a, s⟩
              have HRES := res_init_success genv p a s HALLOC
              ieval (rewrite [HRES]) in A
              ieval (rewrite [initMemResource_null_split p a s
                (Pos.of_succ_nat genv.length)]) in A
              ieval (rewrite [show
                (ULift.up
                  ((initMemResource p a s (Pos.of_succ_nat genv.length) •
                      _has_base none Ptrofs.zero) • _has_size none 0) :
                    ClightMemRA) =
                  (ULift.up
                    (initMemResource p a s (Pos.of_succ_nat genv.length) •
                      _has_base none Ptrofs.zero) : ClightMemRA) •
                    ULift.up (_has_size none 0) by rfl,
                own_op]) in A
              icases A with ⟨A, #Y⟩
              ieval (rewrite [show
                (ULift.up
                  (initMemResource p a s (Pos.of_succ_nat genv.length) •
                    _has_base none Ptrofs.zero) : ClightMemRA) =
                  (ULift.up
                    (initMemResource p a s (Pos.of_succ_nat genv.length)) :
                      ClightMemRA) •
                    ULift.up (_has_base none Ptrofs.zero) by rfl,
                own_op]) in A
              icases A with ⟨A, #X⟩
              iunfold initMemResource, initSizeTailAt, initAddressIA in A
              ihave IW := (init_wf genv m p a s HALLOC HLOAD) $$ A
              icases IW with ⟨%mem_tgt, %mem_src, %HM, A⟩
              rcases HM with ⟨HEQ, HSIM⟩
              ieval (rewrite [HEQ]) in MEM MEMS
              iunfold MemUNProof.Ist
              iexists mem_tgt
              iexists mem_src
              isplitl [MEMS]
              · iunfold MemN.v_mem in MEMS
                iexact MEMS
              isplitl [MEM]
              · iexact MEM
              isplitl []
              · ipure_intro
                exact HSIM
              isplitl [A]
              · iexact A
              · ileft
                isplitl [U]
                · iexact U
                isplitl [G]
                · iexact G
                · iapply has_base_size_equiv_null
                  · iexact Y
                  · iexact X
      | none =>
          simp only [HLOAD] at Hmem HmemS
          subst ov
          subst ovS
          cases HALLOC : MemA.alloc_globals genv
              ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
                __pointstoRA × __allocatedRA × _blocksizeRA)
              Pos.P1 genv with
          | some res =>
              have HFAIL := (init_fail_iff genv).mpr HLOAD
              rw [HALLOC] at HFAIL
              contradiction
          | none =>
              have HRES := res_init_failure genv HALLOC
              ieval (rewrite [HRES]) in A
              ieval (rewrite [failedMemResource_null_split,
                show
                  (ULift.up
                    ((failedMemResource • _has_base none Ptrofs.zero) •
                      _has_size none 0) : ClightMemRA) =
                    (ULift.up
                      (failedMemResource • _has_base none Ptrofs.zero) :
                        ClightMemRA) • ULift.up (_has_size none 0) by rfl,
                own_op]) in A
              icases A with ⟨A, #Y⟩
              ieval (rewrite [show
                (ULift.up
                  (failedMemResource • _has_base none Ptrofs.zero) :
                    ClightMemRA) =
                  (ULift.up failedMemResource : ClightMemRA) •
                    ULift.up (_has_base none Ptrofs.zero) by rfl,
                own_op]) in A
              icases A with ⟨A, #X⟩
              iunfold MemUNProof.Ist
              iexists MemI.default_mem genv
              iexists failedMemResource
              isplitl [MEMS]
              · iunfold MemN.v_mem in MEMS
                iexact MEMS
              isplitl [MEM]
              · iexact MEM
              isplitl []
              · ipure_intro
                exact failed_mem_sim genv
              isplitl [A]
              · iexact A
              · ileft
                isplitl [U]
                · iexact U
                isplitl [G]
                · iexact G
                · iapply has_base_size_equiv_null
                  · iexact Y
                  · iexact X
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · unfold MemN.t SMod.to_mod Mod.fnsems SMod.fnsems
        rw [cStart_map_Forall_extTreeMap_map]
        unfold MemN.Mod MemN.fnsems
        dsimp only
        apply fname_ofList_map_Forall
        intro k v H
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at H
        rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H
        all_goals
          injection H with Hk Hv
          subst k
          subst v
          rfl
      · intro fn Hfn
        unfold MemN.t at Hfn
        unfold MemI.t
        rw [cStart_dom_to_mod] at Hfn ⊢
        change fn ∈ FinMapDom.dom (MemN.fnsems genv) at Hfn
        change fn ∈ FinMapDom.dom (MemI.fnsems genv)
        unfold MemN.fnsems at Hfn
        unfold MemI.fnsems
        rw [fname_mem_dom_ofList_iff] at Hfn ⊢
        simpa only [List.map_cons, List.map_nil] using Hfn
    · iintro %fn %Hfn
      unfold MemN.t at Hfn
      rw [cStart_dom_to_mod] at Hfn
      change fn ∈ FinMapDom.dom (MemN.fnsems genv) at Hfn
      unfold MemN.fnsems at Hfn
      rw [fname_mem_dom_ofList_iff] at Hfn
      simp only [List.map_cons, List.map_nil, Prod.fst,
        List.mem_cons, List.not_mem_nil, _root_.or_false] at Hfn
      rcases Hfn with Hfn | Hfn | Hfn | Hfn | Hfn | Hfn | Hfn |
        Hfn | Hfn | Hfn | Hfn | Hfn | Hfn
      · subst fn
        exact ClightPlusMemUNproof_init.simF_init_mem (Γ := Γ) (β := β) (τ := τ) genv SpMem MemNInSp
      · subst fn
        exact ClightPlusMemUNproof_salloc.simF_salloc (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_sfree.simF_sfree (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_load.simF_load (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_store.simF_store (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_subptr.simF_sub_ptr (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_cmpptr.simF_cmp_ptr (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_getvalidptr.simF_get_valid_ptr (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_nonnull.simF_non_null (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_malloc.simF_malloc (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_free.simF_free (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_memcpy.simF_memcpy (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemUNproof_capture.simF_capture (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)

theorem ctx_refines_mem (MemNInSp : MemN.sp genv ⊆ SpMem) :
    MemA.InitCond genv ⊢@{iProp «Σ»}
      ctx_refines (Γ := Γ) (β := β)
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
        (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem) := by
  iintro INIT
  iapply (main_adequacy (τ := τ)
    (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
    (MemN.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
    (Ist genv))
  iapply correct_mod genv SpMem MemNInSp
  iexact INIT

end MemUNProof
end
end ClightPlus
