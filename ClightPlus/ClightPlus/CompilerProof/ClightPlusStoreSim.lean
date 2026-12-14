/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusExprgen
public import ClightPlus.CompilerProof.STS2SmallStep
public import ClightPlus.Mem.ClightPlusMemI
public import ClightPlus.CompilerProof.ClightPlusMatchEnv
public import ClightPlus.CompilerProof.ClightPlusLenvSim
public import ClightPlus.CompilerProof.ClightPlusSimLib
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Simulation of ClightPlus stores

Lean port of `compiler_proof/ClightPlusStoreSim.v`.
-/

namespace ClightPlus

open CRIS itreeS Paco
open Iris BI Iris.Std
open Ctypes Clight
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

section PROOF

open SimTAC

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

variable (res : GRAUR «Σ»)

@[rocq_alias step_store]
theorem step_store
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : Unit → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.store) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (memory_chunk × val × val) Unit)
                    MemI.store i))))))
    (chunk : memory_chunk) (addr v : val)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ») MemName.store
              (chunk, addr, v) ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ m' thl,
      Mem.storev chunk m addr v = some m' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr ()) ;;
         ktr' x) →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (PartialMap.insert pstate MemI.v_mem
              (some (((m' : mem)↑) : Any.t.{0})), res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  unfold_wrappers
  get_call
  get_fun MemI.store
  rw [SBRed.tau, Red.tau, itreeS.bind_tau] at H
  get_tau
  unfold CRIS.cgetU at H
  rw [itreeS.bind_bind] at H
  rw [itreeS.bind_bind] at H
  get_get
  removeUB
  normalize
  unfold CRIS.cput at H
  rw [itreeS.bind_bind] at H
  rw [itreeS.bind_ret_l] at H
  get_put
  get_tau
  rw [Any.upcast_downcast] at H
  normalize
  apply NEXT
  · assumption
  · exact H

@[rocq_alias step_memcpy]
theorem step_memcpy
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (tge : Senv.t) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.memcpy) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (_root_.Int × _root_.Int × List val) val)
                    MemI.memcpy i))))))
    (al sz : _root_.Int) (vl : List val)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ») MemName.memcpy
              (al, sz, vl) ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ m' thl,
      extcall_memcpy_sem sz al tge vl m E0 Vundef m' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr Vundef) ;;
         ktr' x) →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (PartialMap.insert pstate MemI.v_mem
              (some (((m' : mem)↑) : Any.t.{0})), res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  unfold_wrappers
  get_call
  get_fun MemI.memcpy
  rw [SBRed.tau, Red.tau, itreeS.bind_tau] at H
  get_tau
  removeUB
  · normalize
    get_ret
    get_tau
    rw [Any.upcast_downcast] at H
    normalize
    have HINSERT : PartialMap.insert pstate MemI.v_mem
        (some (((m : mem)↑) : Any.t.{0})) = pstate :=
      ExtensionalPartialMap.equiv_iff_eq.mp (Iris.Std.insert_id PSTATE)
    rename_i vl' vaddr vaddr' HSZ
    subst_vars
    rw [← HINSERT]
    apply NEXT
    · exact extcall_memcpy_sem_zero m vaddr vaddr' rfl
    · exact H
  · normalize
    unfold CRIS.cgetU at H
    rw [itreeS.bind_bind] at H
    get_get
    have take_false_bind {A : Type 1}
        (k : EventProp.{0} False → itree (crisE.{0} «Σ») A) :
        (h <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
            (EventProp.{0} False) (coreE.Take (EventProp.{0} False)) ;;
          k h) =
          CRIS.impossibleU (E := crisE.{0} «Σ») (A := A) := by
      unfold CRIS.impossibleU
      apply congrArg
      funext h
      exact False.elim h.down.down
    split at H
    · rw [itreeS.bind_ret_l] at H
      split at H
      · rw [itreeS.bind_ret_l] at H
        rename_i vl' vaddr vaddr' HSZ _ vp HVP _ vp' HVP'
        split at H
        · split at H
          · rw [itreeS.bind_bind] at H
            normalize
            rw [take_false_bind] at H
            apply SimLEM.kill_by_ub (L := L) (TH := H)
          · rename_i _ _ _ _ bdst odst bsrc osrc HALIGN
            split at H
            · rw [itreeS.bind_bind] at H
              normalize
              rw [take_false_bind] at H
              apply SimLEM.kill_by_ub (L := L) (TH := H)
            · rename_i _ _ _ _ HDISJOINT
              split at H
              · rename_i _ _ _ _ _ bytes HLOAD
                rw [itreeS.bind_ret_l] at H
                split at H
                · rename_i _ _ _ _ _ _ m' HSTORE
                  rw [itreeS.bind_ret_l] at H
                  unfold CRIS.cput at H
                  rw [itreeS.bind_bind] at H
                  rw [itreeS.bind_bind] at H
                  rw [itreeS.bind_ret_l] at H
                  rw [itreeS.bind_ret_l] at H
                  get_put
                  get_tau
                  rw [Any.upcast_downcast] at H
                  normalize
                  apply NEXT
                  · change sz ≠ 0 at HSZ
                    simp only [Bool.not_eq_true', Bool.not_eq_false,
                      Bool.and_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq] at HALIGN HDISJOINT
                    rcases HALIGN with
                      ⟨⟨HAL, HNONNEG, HSIZE_ALIGNED⟩,
                        HSRC_ALIGNED, HDST_ALIGNED⟩
                    have ALIGN :
                        al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8 := by
                      rcases HAL with HAL124 | HAL8
                      · rcases HAL124 with HAL12 | HAL4
                        · rcases HAL12 with HAL1 | HAL2
                          · exact Or.inl HAL1
                          · exact Or.inr (Or.inl HAL2)
                        · exact Or.inr (Or.inr (Or.inl HAL4))
                      · exact Or.inr (Or.inr (Or.inr HAL8))
                    have DISJOINT :
                        bsrc ≠ bdst ∨
                          Ptrofs.unsigned osrc = Ptrofs.unsigned odst ∨
                          Ptrofs.unsigned osrc + sz ≤
                            Ptrofs.unsigned odst ∨
                          Ptrofs.unsigned odst + sz ≤
                            Ptrofs.unsigned osrc := by
                      rcases HDISJOINT with HDISJ | HEQ
                      · rcases HDISJ with HORDER | HBLOCK
                        · rcases HORDER with HSRC | HDST
                          · exact Or.inr (Or.inr (Or.inl HSRC))
                          · exact Or.inr (Or.inr (Or.inr HDST))
                        · exact Or.inl HBLOCK
                      · exact Or.inr (Or.inl HEQ.symm)
                    have SZPOS : sz > 0 :=
                      lt_of_le_of_ne HNONNEG (Ne.symm HSZ)
                    exact extcall_memcpy_sem_intro
                      bdst odst bsrc osrc m bytes m' vaddr vaddr'
                      SZPOS HVP HVP' ALIGN HNONNEG HSIZE_ALIGNED
                      (fun _ => HSRC_ALIGNED) (fun _ => HDST_ALIGNED)
                      DISJOINT HLOAD HSTORE
                  · exact H
                · rw [itreeS.bind_bind] at H
                  normalize
                  rw [take_false_bind] at H
                  apply SimLEM.kill_by_ub (L := L) (TH := H)
              · rw [itreeS.bind_bind] at H
                normalize
                rw [take_false_bind] at H
                apply SimLEM.kill_by_ub (L := L) (TH := H)
        · rw [itreeS.bind_bind] at H
          normalize
          rw [take_false_bind] at H
          apply SimLEM.kill_by_ub (L := L) (TH := H)
      · rw [itreeS.bind_bind] at H
        normalize
        rw [take_false_bind] at H
        apply SimLEM.kill_by_ub (L := L) (TH := H)
    · rw [itreeS.bind_bind] at H
      normalize
      rw [take_false_bind] at H
      apply SimLEM.kill_by_ub (L := L) (TH := H)

@[rocq_alias step_assign_loc]
theorem step_assign_loc
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : Unit → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (ce : cp_cenv) (tce : Ctypes.composite_env) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (SFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.store) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (memory_chunk × val × val) Unit)
                    MemI.store i))))))
    (CPYFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.memcpy) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (_root_.Int × _root_.Int × List val) val)
                    MemI.memcpy i))))))
    (MCE : match_cenv ce tce) (ty : Ctypes.type) (vp v : val)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- assign_loc_c ce ty vp v ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ m' thl,
      assign_loc tce ty m vp v m' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr ()) ;;
         ktr' x) →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (PartialMap.insert pstate MemI.v_mem
              (some (((m' : mem)↑) : Any.t.{0})), res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  unfold_wrappers
  unfold assign_loc_c at THMATCH
  removeUB
  · use_lemma (step_store (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
    apply NEXT
    · apply assign_loc_value
      · assumption
      · assumption
    · exact H
  · use_lemma (step_memcpy (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res
        (tge := Genv.to_senv
          (Genv.empty_genv (F := fundef Ctypes.type)
            (V := Ctypes.type) [])))
    apply NEXT
    · rename_i _ MODE m' HEXT
      cases HEXT
      · rename_i _ bdst odst bsrc osrc bytes SZ ALIGN NONNEG
          SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED DISJOINT LOAD
          TOPTR1 TOPTR2 STORE
        rw [← match_sizeof ty ce tce MCE] at SZ
        rw [← match_sizeof ty ce tce MCE] at SRC_ALIGNED
        rw [← match_sizeof ty ce tce MCE] at DST_ALIGNED
        rw [← match_sizeof ty ce tce MCE] at DISJOINT
        rw [← match_sizeof ty ce tce MCE] at LOAD
        rw [← match_alignof_blockcopy ty ce tce MCE] at SRC_ALIGNED
        rw [← match_alignof_blockcopy ty ce tce MCE] at DST_ALIGNED
        exact assign_loc_copy bdst odst bsrc osrc bytes m' v
          TOPTR1 TOPTR2 SZ MODE SRC_ALIGNED DST_ALIGNED DISJOINT
          LOAD STORE
      · rename_i _ SZ
        rw [← match_sizeof ty ce tce MCE] at SZ
        exact assing_loc_copy_zero v SZ MODE
    · exact H

end PROOF

end

end ClightPlus
