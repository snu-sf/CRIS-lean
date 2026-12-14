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

/-! # Simulation of ClightPlus pointer operations

Lean port of `compiler_proof/ClightPlusPtrOpSim.v`.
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

@[rocq_alias step_sub_ptr]
theorem step_sub_ptr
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
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.sub_ptr) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (_root_.Int × val × val) val)
                    MemI.sub_ptr i))))))
    (sz : _root_.Int) (v1 v2 : val)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ») MemName.sub_ptr
              (sz, v1, v2) ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ ofs thl,
      Cop._sem_ptr_sub_join_common v1 v2 m = some ofs →
      0 < sz ∧ sz ≤ Ptrofs.max_signed →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ)
            (ktr (Vptrofs (Ptrofs.divs ofs (Ptrofs.repr sz)))) ;;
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
  get_fun MemI.sub_ptr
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
  · rw [itreeS.bind_ret_l] at H
    rename_i _ ofs HOFS
    split at H
    · rename_i _ HBOUND
      have BOUNDS : 0 < sz ∧ sz ≤ Ptrofs.max_signed := by
        cases HLT : Coqlib.zlt 0 sz with
        | isFalse hlt =>
            simp [Coqlib.proj_sumbool, HLT] at HBOUND
        | isTrue hlt =>
            cases HLE : Coqlib.zle sz Ptrofs.max_signed with
            | isFalse hle =>
                simp [Coqlib.proj_sumbool, HLT, HLE] at HBOUND
            | isTrue hle =>
                exact ⟨hlt, hle⟩
      rw [itreeS.bind_ret_l] at H
      get_ret
      get_tau
      rw [Any.upcast_downcast] at H
      normalize
      apply NEXT
      · exact HOFS
      · exact BOUNDS
      · exact H
    · unfold CRIS.triggerUB CRIS.unwrapU at H
      unfold CRIS.impossibleU at H
      rw [itreeS.bind_bind] at H
      rw [take_false_bind] at H
      apply SimLEM.kill_by_ub (L := L) (TH := H)
  · unfold CRIS.impossibleU at H
    rw [itreeS.bind_bind] at H
    rw [itreeS.bind_bind] at H
    rw [take_false_bind] at H
    apply SimLEM.kill_by_ub (L := L) (TH := H)

@[rocq_alias step_cmp_ptr]
theorem step_cmp_ptr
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
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.cmp_ptr) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (comparison × val × val) Bool)
                    MemI.cmp_ptr i))))))
    (c : comparison) (v1 v2 : val)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ») MemName.cmp_ptr
              (c, v1, v2) ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b0 thl,
      cmplu_join_common m c v1 v2 = some b0 →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr b0) ;;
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
  get_fun MemI.cmp_ptr
  normalize
  rw [SBRed.tau, Red.tau, itreeS.bind_tau] at H
  get_tau
  unfold CRIS.cgetU at H
  rw [itreeS.bind_bind] at H
  get_get
  simp only [Archi.ptr64, if_true] at H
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
  · rename_i _ b0 HB0
    rw [itreeS.bind_ret_l] at H
    get_ret
    get_tau
    rw [Any.upcast_downcast] at H
    normalize
    apply NEXT
    · exact HB0
    · exact H
  · rw [CRIS.impossibleU_bind] at H
    apply SimLEM.kill_by_ub (L := L) (TH := H)

end PROOF

end

end ClightPlus
