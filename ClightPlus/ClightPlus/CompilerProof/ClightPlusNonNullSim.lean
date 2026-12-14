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

/-! # Simulation of ClightPlus non-null and derived expression operations

Lean port of `compiler_proof/ClightPlusNonNullSim.v`.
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

@[rocq_alias step_non_null_ptr]
theorem step_non_null_ptr
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : Bool → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.non_null) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp val Bool) MemI.non_null i))))))
    (blk : block) (ofs : ptrofs)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ») MemName.non_null
              (Vptr blk ofs) ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ thl,
      Mem.weak_valid_pointer m blk (Ptrofs.unsigned ofs) = true →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr true) ;;
         ktr' x) →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (pstate, res) ;;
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
  get_fun MemI.non_null
  rw [itreeS.bind_bind] at H
  rw [SBRed.tau, Red.tau, itreeS.bind_tau] at H
  get_tau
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
  · rename_i HVALID
    rw [itreeS.bind_ret_l] at H
    get_ret
    get_tau
    rw [Any.upcast_downcast] at H
    normalize
    apply NEXT
    · exact HVALID
    · exact H
  · unfold CRIS.triggerUB CRIS.unwrapU at H
    unfold CRIS.impossibleU at H
    rw [itreeS.bind_bind] at H
    rw [take_false_bind] at H
    apply SimLEM.kill_by_ub (L := L) (TH := H)

@[rocq_alias step_bool_val]
theorem step_bool_val
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : Bool → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.non_null) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp val Bool) MemI.non_null i))))))
    (v : val) (ty : Ctypes.type)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- bool_val_c v ty ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b' b0 thl,
      Cop.bool_val v ty m = some b0 →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr b0) ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (pstate, res) ;;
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
  unfold bool_val_c bool_val_c_body at THMATCH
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
  cases HCLS : Cop.classify_bool ty with
  | bool_case_i =>
      rw [HCLS] at THMATCH
      cases v with
      | Vundef =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vint n =>
          normalize
          apply NEXT
          · unfold Cop.bool_val
            rw [HCLS]
          · exact THMATCH
      | Vlong n =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vfloat f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vsingle f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vptr blk ofs =>
          normalize
          simp only [Archi.ptr64, if_true] at THMATCH
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
  | bool_case_l =>
      rw [HCLS] at THMATCH
      cases v with
      | Vundef =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vint n =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vlong n =>
          normalize
          apply NEXT
          · unfold Cop.bool_val
            rw [HCLS]
          · exact THMATCH
      | Vfloat f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vsingle f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vptr blk ofs =>
          normalize
          simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
            if_false] at THMATCH
          use_lemma (step_non_null_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          apply NEXT (b0 := true)
          · unfold Cop.bool_val
            rw [HCLS]
            simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
              if_false]
            rw [show Mem.weak_valid_pointer m blk
              (Ptrofs.unsigned ofs) = true by assumption]
            rfl
          · exact H
  | bool_case_f =>
      rw [HCLS] at THMATCH
      cases v with
      | Vundef =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vint n =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vlong n =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vfloat f =>
          normalize
          apply NEXT
          · unfold Cop.bool_val
            rw [HCLS]
          · exact THMATCH
      | Vsingle f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vptr blk ofs =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
  | bool_case_s =>
      rw [HCLS] at THMATCH
      cases v with
      | Vundef =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vint n =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vlong n =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vfloat f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vsingle f =>
          normalize
          apply NEXT
          · unfold Cop.bool_val
            rw [HCLS]
          · exact THMATCH
      | Vptr blk ofs =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
  | bool_default =>
      rw [HCLS] at THMATCH
      normalize
      unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
      unfold CRIS.impossibleU at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      rw [take_false_bind] at THMATCH
      apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)

@[rocq_alias step_sem_cast]
theorem step_sem_cast
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.non_null) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp val Bool) MemI.non_null i))))))
    (v : val) (ty1 ty2 : Ctypes.type)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- sem_cast_c v ty1 ty2 ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b' v' thl,
      Cop.sem_cast v ty1 ty2 m = some v' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr v') ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (pstate, res) ;;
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
  unfold sem_cast_c sem_cast_c_body cast_to_ptr at THMATCH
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
  cases HCLS : Cop.classify_cast ty1 ty2 with
  | cast_case_pointer2int =>
      rw [HCLS] at THMATCH
      cases v with
      | Vundef =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vint i =>
          normalize
          simp only [Archi.ptr64, if_true] at THMATCH
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vlong i =>
          normalize
          simp only [Archi.ptr64, if_true] at THMATCH
          normalize
          apply NEXT (v' := Vlong i)
          · unfold Cop.sem_cast
            rw [HCLS]
            simp only [Archi.ptr64, if_true]
          · exact THMATCH
      | Vfloat f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vsingle f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vptr blk ofs =>
          normalize
          apply NEXT (v' := Vptr blk ofs)
          · unfold Cop.sem_cast
            rw [HCLS]
          · exact THMATCH
  | cast_case_pointer =>
      rw [HCLS] at THMATCH
      cases v with
      | Vundef =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vint i =>
          normalize
          simp only [Archi.ptr64, if_true] at THMATCH
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vlong i =>
          normalize
          simp only [Archi.ptr64, if_true] at THMATCH
          normalize
          apply NEXT (v' := Vlong i)
          · unfold Cop.sem_cast
            rw [HCLS]
            simp only [Archi.ptr64, if_true]
          · exact THMATCH
      | Vfloat f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vsingle f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vptr blk ofs =>
          normalize
          apply NEXT (v' := Vptr blk ofs)
          · unfold Cop.sem_cast
            rw [HCLS]
          · exact THMATCH
  | cast_case_i2i sz2 si2 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_f2f =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_s2s =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_f2s =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_s2f =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_i2f si1 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_i2s si1 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_f2i sz2 si2 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      rename_i _ f _ i HCAST
      apply NEXT (v' := Vint (Cop.cast_int_int sz2 si2 i))
      · unfold Cop.sem_cast
        rw [HCLS]
        simp only [HCAST]
      · exact THMATCH
  | cast_case_s2i sz2 si2 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      rename_i _ f _ i HCAST
      apply NEXT (v' := Vint (Cop.cast_int_int sz2 si2 i))
      · unfold Cop.sem_cast
        rw [HCLS]
        simp only [HCAST]
      · exact THMATCH
  | cast_case_l2l =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_i2l si1 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_l2i sz2 si2 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_l2f si1 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_l2s si1 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_f2l si2 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      rename_i _ f _ i HCAST
      apply NEXT (v' := Vlong i)
      · unfold Cop.sem_cast
        rw [HCLS]
        simp only [HCAST]
      · exact THMATCH
  | cast_case_s2l si2 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      rename_i _ f _ i HCAST
      apply NEXT (v' := Vlong i)
      · unfold Cop.sem_cast
        rw [HCLS]
        simp only [HCAST]
      · exact THMATCH
  | cast_case_i2bool =>
      rw [HCLS] at THMATCH
      normalize
      simp only [Archi.ptr64, if_true] at THMATCH
      removeUB
      next heq =>
        apply NEXT (v' := Vint Int.zero)
        · unfold Cop.sem_cast
          rw [HCLS]
          simp only [heq, if_true]
        · exact THMATCH
      next heq =>
        apply NEXT (v' := Vint Int.one)
        · unfold Cop.sem_cast
          rw [HCLS]
          simp only [heq, Bool.false_eq_true, if_false]
        · exact THMATCH
  | cast_case_l2bool =>
      rw [HCLS] at THMATCH
      cases v with
      | Vundef =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vint i =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vlong i =>
          normalize
          split at THMATCH
          · rename_i HEQ
            normalize
            apply NEXT (v' := Vint Int.zero)
            · unfold Cop.sem_cast
              rw [HCLS]
              simp only [HEQ, if_true]
            · exact THMATCH
          · rename_i HEQ
            normalize
            apply NEXT (v' := Vint Int.one)
            · unfold Cop.sem_cast
              rw [HCLS]
              simp only [HEQ, Bool.false_eq_true, if_false]
            · exact THMATCH
      | Vfloat f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vsingle f =>
          normalize
          unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
          unfold CRIS.impossibleU at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          rw [take_false_bind] at THMATCH
          apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)
      | Vptr blk ofs =>
          normalize
          simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
            if_false] at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          use_lemma (step_non_null_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          simp only [if_true] at H
          normalize
          apply NEXT (v' := Vone)
          · unfold Cop.sem_cast
            rw [HCLS]
            simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
              if_false]
            rw [show Mem.weak_valid_pointer m blk
              (Ptrofs.unsigned ofs) = true by assumption]
            rfl
          · exact H
  | cast_case_f2bool =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      next hcmp =>
        apply NEXT (v' := Vint Int.zero)
        · unfold Cop.sem_cast
          rw [HCLS]
          simp only [hcmp, if_true]
        · exact THMATCH
      next hcmp =>
        apply NEXT (v' := Vint Int.one)
        · unfold Cop.sem_cast
          rw [HCLS]
          simp only [hcmp, Bool.false_eq_true, if_false]
        · exact THMATCH
  | cast_case_s2bool =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      next hcmp =>
        apply NEXT (v' := Vint Int.zero)
        · unfold Cop.sem_cast
          rw [HCLS]
          simp only [hcmp, if_true]
        · exact THMATCH
      next hcmp =>
        apply NEXT (v' := Vint Int.one)
        · unfold Cop.sem_cast
          rw [HCLS]
          simp only [hcmp, Bool.false_eq_true, if_false]
        · exact THMATCH
  | cast_case_struct id1 id2 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      rename_i _ blk ofs HEQ
      apply NEXT (v' := Vptr blk ofs)
      · unfold Cop.sem_cast
        rw [HCLS]
        simp only [HEQ, if_true]
      · exact THMATCH
  | cast_case_union id1 id2 =>
      rw [HCLS] at THMATCH
      normalize
      removeUB
      rename_i _ blk ofs HEQ
      apply NEXT (v' := Vptr blk ofs)
      · unfold Cop.sem_cast
        rw [HCLS]
        simp only [HEQ, if_true]
      · exact THMATCH
  | cast_case_void =>
      rw [HCLS] at THMATCH
      normalize
      apply NEXT (v' := v)
      · unfold Cop.sem_cast
        rw [HCLS]
      · exact THMATCH
  | cast_case_default =>
      rw [HCLS] at THMATCH
      normalize
      unfold CRIS.triggerUB CRIS.unwrapU at THMATCH
      unfold CRIS.impossibleU at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      rw [take_false_bind] at THMATCH
      apply SimLEM.kill_by_ub (L := L) (TH := THMATCH)

@[rocq_alias step_unary_op]
theorem step_unary_op
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.non_null) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp val Bool) MemI.non_null i))))))
    (uop : Cop.unary_operation) (v : val) (ty : Ctypes.type)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- unary_op_c uop v ty ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b' v' thl,
      Cop.sem_unary_operation uop v ty m = some v' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr v') ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (pstate, res) ;;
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
  unfold unary_op_c at THMATCH
  cases uop with
  | Onotbool =>
      normalize
      use_lemma (step_bool_val (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i _ b0 HBOOL
      rw [itreeS.bind_ret_l] at H
      apply NEXT (v' := Val.of_bool (!b0))
      · unfold Cop.sem_unary_operation Cop.sem_notbool
        rw [HBOOL]
        rfl
      · exact H
  | Onotint =>
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_unary_operation
        assumption
      · exact THMATCH
  | Oneg =>
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_unary_operation
        assumption
      · exact THMATCH
  | Oabsfloat =>
      normalize
      removeUB
      apply NEXT
      · unfold Cop.sem_unary_operation
        assumption
      · exact THMATCH

end PROOF

end

end ClightPlus
