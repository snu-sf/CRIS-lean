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
public import ClightPlus.CompilerProof.ClightPlusLoadSim
public import ClightPlus.CompilerProof.ClightPlusStoreSim
public import ClightPlus.CompilerProof.ClightPlusPtrOpSim
public import ClightPlus.CompilerProof.ClightPlusNonNullSim
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Simulation of ClightPlus expressions

Lean port of `compiler_proof/ClightPlusExprSim.v`.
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

/- The Coq proof handles all six comparison operators through one
   `Cop.classify_cmp` branch.  Keeping that shared branch in a private lemma
   gives Lean an independent elaboration boundary while the public theorem
   still discriminates every `Cop.binary_operation` constructor explicitly. -/
private theorem step_cmp_op
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (tce : Ctypes.composite_env) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (CFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.cmp_ptr) =
      some (ModTr.trans_fnsem
        (SB.sandbox_body
          (msk_real (msk_scp MemI.scopes msk_true),
            fun i : Any.t.{0} =>
              Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                (cfunU (fntyp (comparison × val × val) Bool)
                  MemI.cmp_ptr i))))))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.non_null) =
      some (ModTr.trans_fnsem
        (SB.sandbox_body
          (msk_real (msk_scp MemI.scopes msk_true),
            fun i : Any.t.{0} =>
              Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                (cfunU (fntyp val Bool) MemI.non_null i))))))
    (c : comparison) (v1 : val) (ty1 : Ctypes.type)
    (v2 : val) (ty2 : Ctypes.type)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- sem_cmp_c c v1 ty1 v2 ty2 ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b' v' thl,
      Cop.sem_cmp c v1 ty1 v2 ty2 m = some v' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr v') ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (pstate, res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  unfold_wrappers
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
  unfold sem_cmp_c sem_cmp_c_body at THMATCH
  cases HCMP : Cop.classify_cmp ty1 ty2 with
  | cmp_case_pp =>
      rw [HCMP] at THMATCH
      simp only at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      use_lemma (step_cmp_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i b0 HB0
      rw [itreeS.bind_ret_l] at H
      apply NEXT
      swap
      · exact H
      · unfold Cop.sem_cmp Cop.cmp_ptr
        rw [HCMP]
        simp only [Archi.ptr64, if_true, HB0, Option.map]
  | cmp_case_pi si =>
      rw [HCMP] at THMATCH
      simp only [Archi.ptr64, if_true] at THMATCH
      removeUB
      case h_1 =>
        use_lemma (step_cmp_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        rename_i b0 HB0
        rw [itreeS.bind_ret_l] at H
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.cmp_ptr
          rw [HCMP]
          simp only [Archi.ptr64, if_true, HB0, Option.map]
  | cmp_case_ip si =>
      rw [HCMP] at THMATCH
      simp only [Archi.ptr64, if_true] at THMATCH
      removeUB
      case h_1 =>
        use_lemma (step_cmp_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        rename_i b0 HB0
        rw [itreeS.bind_ret_l] at H
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.cmp_ptr
          rw [HCMP]
          simp only [Archi.ptr64, if_true, HB0, Option.map]
  | cmp_case_pl =>
      rw [HCMP] at THMATCH
      simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
        if_false] at THMATCH
      removeUB
      case h_1 =>
        use_lemma (step_cmp_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        rename_i b0 HB0
        rw [itreeS.bind_ret_l] at H
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.cmp_ptr
          rw [HCMP]
          simp only [Archi.ptr64, if_true, HB0, Option.map]
      case h_2 =>
        use_lemma (step_cmp_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        rename_i b0 HB0
        rw [itreeS.bind_ret_l] at H
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.cmp_ptr
          rw [HCMP]
          simp only [Archi.ptr64, if_true, HB0, Option.map]
  | cmp_case_lp =>
      rw [HCMP] at THMATCH
      simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
        if_false] at THMATCH
      removeUB
      case h_1 =>
        use_lemma (step_cmp_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        rename_i b0 HB0
        rw [itreeS.bind_ret_l] at H
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.cmp_ptr
          rw [HCMP]
          simp only [Archi.ptr64, if_true, HB0, Option.map]
      case h_2 =>
        use_lemma (step_cmp_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        rename_i b0 HB0
        rw [itreeS.bind_ret_l] at H
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.cmp_ptr
          rw [HCMP]
          simp only [Archi.ptr64, if_true, HB0, Option.map]
  | cmp_default =>
      rw [HCMP] at THMATCH
      simp only at THMATCH
      unfold sem_binarith_c at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb1 v1' HCAST1
      rw [itreeS.bind_bind] at H
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb2 v2' HCAST2
      unfold sem_binarith_c_body at H
      removeUB
      case h_1 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS ov x HRES
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.sem_binarith
          rw [HCMP]
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
          exact HRES
      case h_2 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.sem_binarith
          rw [HCMP]
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
          rfl
      case h_3 =>
        rename_i cls rv1 rv2 n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.sem_binarith
          rw [HCMP]
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
      case h_4 =>
        rename_i cls rv1 rv2 n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_cmp Cop.sem_binarith
          rw [HCMP]
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]

@[rocq_alias step_binary_op]
theorem step_binary_op
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (ce : cp_cenv) (tce : Ctypes.composite_env) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (CFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.cmp_ptr) =
      some (ModTr.trans_fnsem
        (SB.sandbox_body
          (msk_real (msk_scp MemI.scopes msk_true),
            fun i : Any.t.{0} =>
              Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                (cfunU (fntyp (comparison × val × val) Bool)
                  MemI.cmp_ptr i))))))
    (SFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.sub_ptr) =
      some (ModTr.trans_fnsem
        (SB.sandbox_body
          (msk_real (msk_scp MemI.scopes msk_true),
            fun i : Any.t.{0} =>
              Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                (cfunU (fntyp (_root_.Int × val × val) val)
                  MemI.sub_ptr i))))))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.non_null) =
      some (ModTr.trans_fnsem
        (SB.sandbox_body
          (msk_real (msk_scp MemI.scopes msk_true),
            fun i : Any.t.{0} =>
              Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                (cfunU (fntyp val Bool) MemI.non_null i))))))
    (MCE : match_cenv ce tce)
    (biop : Cop.binary_operation) (v1 : val) (ty1 : Ctypes.type)
    (v2 : val) (ty2 : Ctypes.type)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- binary_op_c ce biop v1 ty1 v2 ty2 ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b' v' thl,
      Cop.sem_binary_operation tce biop v1 ty1 v2 ty2 m = some v' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr v') ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (pstate, res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  unfold_wrappers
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
  cases biop with
  | Oadd =>
      simp only [binary_op_c] at THMATCH
      unfold sem_add_c sem_add_c_body at THMATCH
      cases HADD : Cop.classify_add ty1 ty2 with
      | add_case_pi ty si =>
          rw [HADD] at THMATCH
          unfold sem_add_ptr_int_c at THMATCH
          simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
            if_true, if_false] at THMATCH
          removeUB
          all_goals
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_add
              rw [HADD]
              unfold Cop.sem_add_ptr_int
              simp only [Archi.ptr64, if_true,
                match_sizeof ty ce tce MCE]
              rfl
            · exact THMATCH
      | add_case_pl ty =>
          rw [HADD] at THMATCH
          unfold sem_add_ptr_long_c at THMATCH
          simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
            if_true, if_false] at THMATCH
          removeUB
          all_goals
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_add
              rw [HADD]
              unfold Cop.sem_add_ptr_long
              simp only [Archi.ptr64, if_true,
                match_sizeof ty ce tce MCE]
              rfl
            · exact THMATCH
      | add_case_ip si ty =>
          rw [HADD] at THMATCH
          unfold sem_add_ptr_int_c at THMATCH
          simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
            if_true, if_false] at THMATCH
          removeUB
          all_goals
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_add
              rw [HADD]
              unfold Cop.sem_add_ptr_int
              simp only [Archi.ptr64, if_true,
                match_sizeof ty ce tce MCE]
              rfl
            · exact THMATCH
      | add_case_lp ty =>
          rw [HADD] at THMATCH
          unfold sem_add_ptr_long_c at THMATCH
          simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
            if_true, if_false] at THMATCH
          removeUB
          all_goals
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_add
              rw [HADD]
              unfold Cop.sem_add_ptr_long
              simp only [Archi.ptr64, if_true,
                match_sizeof ty ce tce MCE]
              rfl
            · exact THMATCH
      | add_default =>
          rw [HADD] at THMATCH
          unfold sem_binarith_c at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i bb1 v1' HCAST1
          rw [itreeS.bind_bind] at H
          use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i bb2 v2' HCAST2
          unfold sem_binarith_c_body at H
          removeUB
          case h_1 =>
            rename_i cls rv1 rv2 sg n1 n2 HCLASS ov x HRES
            change some (Vint (Int.add n1 n2)) = some x at HRES
            have HX : x = Vint (Int.add n1 n2) := (Option.some.inj HRES).symm
            subst x
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_add Cop.sem_binarith
              rw [HADD]
              simp only
              rw [HCAST1, HCAST2]
              simp only [HCLASS]
              rfl
            · exact H
          case h_2 =>
            rename_i cls rv1 rv2 sg n1 n2 HCLASS
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_add Cop.sem_binarith
              rw [HADD]
              simp only
              rw [HCAST1, HCAST2]
              simp only [HCLASS]
              rfl
            · exact H
          case h_3 =>
            rename_i cls rv1 rv2 n1 n2 HCLASS
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_add Cop.sem_binarith
              rw [HADD]
              simp only
              rw [HCAST1, HCAST2]
              simp only [HCLASS]
              rfl
            · exact H
          case h_4 =>
            rename_i cls rv1 rv2 n1 n2 HCLASS
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_add Cop.sem_binarith
              rw [HADD]
              simp only
              rw [HCAST1, HCAST2]
              simp only [HCLASS]
              rfl
            · exact H
  | Osub =>
      simp only [binary_op_c] at THMATCH
      unfold sem_sub_c sem_sub_c_body at THMATCH
      cases HSUB : Cop.classify_sub ty1 ty2 with
      | sub_case_pi ty si =>
          rw [HSUB] at THMATCH
          simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
            if_true, if_false] at THMATCH
          removeUB
          all_goals
            apply NEXT
            swap
            · exact THMATCH
            · unfold Cop.sem_binary_operation Cop.sem_sub
              rw [HSUB]
              simp only [Archi.ptr64, if_true,
                match_sizeof ty ce tce MCE]
      | sub_case_pp ty =>
          rw [HSUB] at THMATCH
          use_lemma (step_sub_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i ofs HOFS HBOUNDS
          apply NEXT
          swap
          · exact H
          · unfold Cop.sem_binary_operation Cop.sem_sub
            rw [HSUB]
            simp only [HOFS, match_sizeof ty ce tce MCE,
              if_pos HBOUNDS]
      | sub_case_pl ty =>
          rw [HSUB] at THMATCH
          simp only [Archi.ptr64, Bool.not_true, Bool.false_eq_true,
            if_true, if_false] at THMATCH
          removeUB
          all_goals
            apply NEXT
            swap
            · exact THMATCH
            · unfold Cop.sem_binary_operation Cop.sem_sub
              rw [HSUB]
              simp only [Archi.ptr64, if_true,
                match_sizeof ty ce tce MCE]
      | sub_default =>
          rw [HSUB] at THMATCH
          unfold sem_binarith_c at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i bb1 v1' HCAST1
          rw [itreeS.bind_bind] at H
          use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i bb2 v2' HCAST2
          unfold sem_binarith_c_body at H
          removeUB
          case h_1 =>
            rename_i cls rv1 rv2 sg n1 n2 HCLASS ov x HRES
            change some (Vint (Int.sub n1 n2)) = some x at HRES
            have HX : x = Vint (Int.sub n1 n2) := (Option.some.inj HRES).symm
            subst x
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_sub Cop.sem_binarith
              rw [HSUB]
              simp only
              rw [HCAST1, HCAST2]
              simp only [HCLASS]
              rfl
            · exact H
          case h_2 =>
            rename_i cls rv1 rv2 sg n1 n2 HCLASS
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_sub Cop.sem_binarith
              rw [HSUB]
              simp only
              rw [HCAST1, HCAST2]
              simp only [HCLASS]
              rfl
            · exact H
          case h_3 =>
            rename_i cls rv1 rv2 n1 n2 HCLASS
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_sub Cop.sem_binarith
              rw [HSUB]
              simp only
              rw [HCAST1, HCAST2]
              simp only [HCLASS]
              rfl
            · exact H
          case h_4 =>
            rename_i cls rv1 rv2 n1 n2 HCLASS
            apply NEXT
            · unfold Cop.sem_binary_operation Cop.sem_sub Cop.sem_binarith
              rw [HSUB]
              simp only
              rw [HCAST1, HCAST2]
              simp only [HCLASS]
              rfl
            · exact H
  | Omul =>
      simp only [binary_op_c] at THMATCH
      unfold sem_mul_c sem_binarith_c at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb1 v1' HCAST1
      rw [itreeS.bind_bind] at H
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb2 v2' HCAST2
      unfold sem_binarith_c_body sem_mul_c_int sem_mul_c_long
        sem_mul_c_float sem_mul_c_float32 at H
      removeUB
      case h_1 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS ov x HRES
        change some (Vint (Int.mul n1 n2)) = some x at HRES
        have HX : x = Vint (Int.mul n1 n2) := (Option.some.inj HRES).symm
        subst x
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_mul Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
      case h_2 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_mul Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
      case h_3 =>
        rename_i cls rv1 rv2 n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_mul Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
      case h_4 =>
        rename_i cls rv1 rv2 n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_mul Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
  | Odiv =>
      simp only [binary_op_c] at THMATCH
      unfold sem_div_c sem_binarith_c at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb1 v1' HCAST1
      rw [itreeS.bind_bind] at H
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb2 v2' HCAST2
      unfold sem_binarith_c_body sem_div_c_int sem_div_c_long
        sem_div_c_float sem_div_c_float32 at H
      removeUB
      case h_1 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS ov x HRES
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_div Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
          exact HRES
      case h_2 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS
        cases sg with
        | Signed =>
            simp only at H
            split at H
            · rename_i ov x HRES
              rw [itreeS.bind_ret_l] at H
              apply NEXT
              swap
              · exact H
              · unfold Cop.sem_binary_operation Cop.sem_div Cop.sem_binarith
                simp only
                rw [HCAST1, HCAST2]
                simp only [HCLASS]
                exact HRES
            · rw [itreeS.bind_bind] at H
              rw [take_false_bind] at H
              apply SimLEM.kill_by_ub (L := L) (TH := H)
        | Unsigned =>
            simp only at H
            split at H
            · rename_i ov x HRES
              rw [itreeS.bind_ret_l] at H
              apply NEXT
              swap
              · exact H
              · unfold Cop.sem_binary_operation Cop.sem_div Cop.sem_binarith
                simp only
                rw [HCAST1, HCAST2]
                simp only [HCLASS]
                exact HRES
            · rw [itreeS.bind_bind] at H
              rw [take_false_bind] at H
              apply SimLEM.kill_by_ub (L := L) (TH := H)
      case h_3 =>
        rename_i cls rv1 rv2 n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_div Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
      case h_4 =>
        rename_i cls rv1 rv2 n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_div Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
  | Omod =>
      simp only [binary_op_c] at THMATCH
      unfold sem_mod_c sem_binarith_c at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb1 v1' HCAST1
      rw [itreeS.bind_bind] at H
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb2 v2' HCAST2
      unfold sem_binarith_c_body sem_mod_c_int sem_mod_c_long
        sem_mod_c_float sem_mod_c_float32 at H
      removeUB
      case h_1 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS ov x HRES
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_mod Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
          exact HRES
      case h_2 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS
        cases sg with
        | Signed =>
            simp only at H
            split at H
            · rename_i ov x HRES
              rw [itreeS.bind_ret_l] at H
              apply NEXT
              swap
              · exact H
              · unfold Cop.sem_binary_operation Cop.sem_mod Cop.sem_binarith
                simp only
                rw [HCAST1, HCAST2]
                simp only [HCLASS]
                exact HRES
            · rw [itreeS.bind_bind] at H
              rw [take_false_bind] at H
              apply SimLEM.kill_by_ub (L := L) (TH := H)
        | Unsigned =>
            simp only at H
            split at H
            · rename_i ov x HRES
              rw [itreeS.bind_ret_l] at H
              apply NEXT
              swap
              · exact H
              · unfold Cop.sem_binary_operation Cop.sem_mod Cop.sem_binarith
                simp only
                rw [HCAST1, HCAST2]
                simp only [HCLASS]
                exact HRES
            · rw [itreeS.bind_bind] at H
              rw [take_false_bind] at H
              apply SimLEM.kill_by_ub (L := L) (TH := H)
  | Oand =>
      simp only [binary_op_c] at THMATCH
      unfold sem_and_c sem_binarith_c at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb1 v1' HCAST1
      rw [itreeS.bind_bind] at H
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb2 v2' HCAST2
      unfold sem_binarith_c_body sem_and_c_int sem_and_c_long
        sem_and_c_float sem_and_c_float32 at H
      removeUB
      case h_1 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS ov x HRES
        change some (Vint (Int.and n1 n2)) = some x at HRES
        have HX : x = Vint (Int.and n1 n2) := (Option.some.inj HRES).symm
        subst x
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_and Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
      case h_2 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_and Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
  | Oor =>
      simp only [binary_op_c] at THMATCH
      unfold sem_or_c sem_binarith_c at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb1 v1' HCAST1
      rw [itreeS.bind_bind] at H
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb2 v2' HCAST2
      unfold sem_binarith_c_body sem_or_c_int sem_or_c_long
        sem_or_c_float sem_or_c_float32 at H
      removeUB
      case h_1 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS ov x HRES
        change some (Vint (Int.or n1 n2)) = some x at HRES
        have HX : x = Vint (Int.or n1 n2) := (Option.some.inj HRES).symm
        subst x
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_or Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
      case h_2 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_or Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
  | Oxor =>
      simp only [binary_op_c] at THMATCH
      unfold sem_xor_c sem_binarith_c at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb1 v1' HCAST1
      rw [itreeS.bind_bind] at H
      use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i bb2 v2' HCAST2
      unfold sem_binarith_c_body sem_xor_c_int sem_xor_c_long
        sem_xor_c_float sem_xor_c_float32 at H
      removeUB
      case h_1 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS ov x HRES
        change some (Vint (Int.xor n1 n2)) = some x at HRES
        have HX : x = Vint (Int.xor n1 n2) := (Option.some.inj HRES).symm
        subst x
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_xor Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
      case h_2 =>
        rename_i cls rv1 rv2 sg n1 n2 HCLASS
        apply NEXT
        swap
        · exact H
        · unfold Cop.sem_binary_operation Cop.sem_xor Cop.sem_binarith
          simp only
          rw [HCAST1, HCAST2]
          simp only [HCLASS]
  | Oshl =>
      simp only [binary_op_c] at THMATCH
      removeUB
      case h_1 =>
        rename_i ov v' HSHIFT
        apply NEXT
        · unfold Cop.sem_binary_operation
          exact HSHIFT
        · exact THMATCH
  | Oshr =>
      simp only [binary_op_c] at THMATCH
      removeUB
      case h_1 =>
        rename_i ov v' HSHIFT
        apply NEXT
        · unfold Cop.sem_binary_operation
          exact HSHIFT
        · exact THMATCH
  | Oeq =>
      simp only [binary_op_c] at THMATCH
      apply step_cmp_op (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res (tce := tce) (m := m)
        (WF := WF) (PSTATE := PSTATE) (CFIND := CFIND) (FFIND := FFIND)
        (c := Ceq) (THMATCH := THMATCH)
      intro b0 v' thl' HSEM HTH
      apply NEXT
      · unfold Cop.sem_binary_operation
        exact HSEM
      · exact HTH
  | One =>
      simp only [binary_op_c] at THMATCH
      apply step_cmp_op (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res (tce := tce) (m := m)
        (WF := WF) (PSTATE := PSTATE) (CFIND := CFIND) (FFIND := FFIND)
        (c := Cne) (THMATCH := THMATCH)
      intro b0 v' thl' HSEM HTH
      apply NEXT
      · unfold Cop.sem_binary_operation
        exact HSEM
      · exact HTH
  | Olt =>
      simp only [binary_op_c] at THMATCH
      apply step_cmp_op (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res (tce := tce) (m := m)
        (WF := WF) (PSTATE := PSTATE) (CFIND := CFIND) (FFIND := FFIND)
        (c := Clt) (THMATCH := THMATCH)
      intro b0 v' thl' HSEM HTH
      apply NEXT
      · unfold Cop.sem_binary_operation
        exact HSEM
      · exact HTH
  | Ogt =>
      simp only [binary_op_c] at THMATCH
      apply step_cmp_op (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res (tce := tce) (m := m)
        (WF := WF) (PSTATE := PSTATE) (CFIND := CFIND) (FFIND := FFIND)
        (c := Cgt) (THMATCH := THMATCH)
      intro b0 v' thl' HSEM HTH
      apply NEXT
      · unfold Cop.sem_binary_operation
        exact HSEM
      · exact HTH
  | Ole =>
      simp only [binary_op_c] at THMATCH
      apply step_cmp_op (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res (tce := tce) (m := m)
        (WF := WF) (PSTATE := PSTATE) (CFIND := CFIND) (FFIND := FFIND)
        (c := Cle) (THMATCH := THMATCH)
      intro b0 v' thl' HSEM HTH
      apply NEXT
      · unfold Cop.sem_binary_operation
        exact HSEM
      · exact HTH
  | Oge =>
      simp only [binary_op_c] at THMATCH
      apply step_cmp_op (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res (tce := tce) (m := m)
        (WF := WF) (PSTATE := PSTATE) (CFIND := CFIND) (FFIND := FFIND)
        (c := Cge) (THMATCH := THMATCH)
      intro b0 v' thl' HSEM HTH
      apply NEXT
      · unfold Cop.sem_binary_operation
        exact HSEM
      · exact HTH

private theorem eval_expr_c_unfold {eff : CRIS.iEvent.{0}}
    [callE.{0} -< eff] [coreE.{0} -< eff]
    (genv : CRIS.GEnv.t.{0}) (ce : cp_cenv) (e : cp_env) (le : cp_tenv)
    (a : Clight.expr) :
    eval_expr_c (eff := eff) genv ce e le a =
      match a with
      | Clight.Econst_int i _ => Ret (Vint i)
      | Clight.Econst_float f _ => Ret (Vfloat f)
      | Clight.Econst_single f _ => Ret (Vsingle f)
      | Clight.Econst_long i _ => Ret (Vlong i)
      | Clight.Etempvar id _ => ((alist_find id le)?)
      | Clight.Eaddrof a _ => eval_lvalue_c genv ce e le a
      | Clight.Eunop op a _ =>
          v <- eval_expr_c genv ce e le a ;;
          unary_op_c op v (Clight.typeof a)
      | Clight.Ebinop op a1 a2 _ =>
          v1 <- eval_expr_c genv ce e le a1 ;;
          v2 <- eval_expr_c genv ce e le a2 ;;
          binary_op_c ce op v1 (Clight.typeof a1) v2 (Clight.typeof a2)
      | Clight.Ecast a ty =>
          v <- eval_expr_c genv ce e le a ;;
          sem_cast_c v (Clight.typeof a) ty
      | Clight.Esizeof ty1 _ => Ret (Vptrofs (Ptrofs.repr (sizeof ce ty1)))
      | Clight.Ealignof ty1 _ => Ret (Vptrofs (Ptrofs.repr (alignof ce ty1)))
      | a =>
          vp <- eval_lvalue_c genv ce e le a ;;
          v <- deref_loc_c (Clight.typeof a) vp ;;
          Ret v := by
  exact eval_expr_c_unfold_syntax genv ce e le a

@[rocq_alias _step_eval]
theorem _step_eval
    (L : Smallstep.semantics) (b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (prog_ge : Clight.genv) (sk : GEnv.t.{0})
    (tge : Genv.t Clight.fundef Ctypes.type)
    (ce : cp_cenv) (tce : Ctypes.composite_env) (m : mem)
    (e : cp_env) (te : Clight.env) (le : cp_tenv) (tle : Clight.temp_env)
    (pstate : GMap key (Option Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : has_mem_funs (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ms)
    (EQ1 : tce = prog_ge.genv_cenv)
    (EQ2 : tge = prog_ge.genv_genv)
    (MGE : match_genv sk tge)
    (MCE : match_cenv ce tce)
    (ME : match_env e te)
    (MLE : match_tenv le tle)
    (a : Clight.expr) :
    (∀ (b' : Bool)
        (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
        (ktr' : Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
        (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})),
      (∀ (b' : Bool) (vp : val)
          (thl' : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})),
        Clight.eval_lvalue prog_ge te tle m a vp →
        thl'[0]? = some
          (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (ktr vp) ;;
           ktr' x) →
        paco4 (_sim L) r b' b
          (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
              (iterV (LModTr.handle_callE (LMod.prog ms))
                ((0, thl') : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
              (pstate, res) ;;
           Ret x.2)
          tstate) →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ)
            (r0 <- eval_lvalue_c sk ce e le a ;;
             ktr r0) ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (pstate, res) ;;
         Ret x.2)
        tstate) ∧
    (∀ (b' : Bool)
        (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
        (ktr' : Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
        (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})),
      (∀ (b' : Bool) (v : val)
          (thl' : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})),
        Clight.eval_expr prog_ge te tle m a v →
        thl'[0]? = some
          (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (ktr v) ;;
           ktr' x) →
        paco4 (_sim L) r b' b
          (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
              (iterV (LModTr.handle_callE (LMod.prog ms))
                ((0, thl') : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
              (pstate, res) ;;
           Ret x.2)
          tstate) →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ)
            (r0 <- eval_expr_c sk ce e le a ;;
             ktr r0) ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (pstate, res) ;;
         Ret x.2)
      tstate) := by
  rcases FFIND with
    ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR, NONNULL,
      MALLOC, FREE, CAPTURE, GETPTR⟩
  induction a with
  | Econst_int i ty =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        rw [eval_expr_c_unfold] at THMATCH
        rw [itreeS.bind_ret_l] at THMATCH
        apply NEXT b' (Vint i) thl
        · exact Clight.eval_expr.eval_Econst_int i ty
        · exact THMATCH
  | Econst_float f ty =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        rw [eval_expr_c_unfold] at THMATCH
        rw [itreeS.bind_ret_l] at THMATCH
        apply NEXT b' (Vfloat f) thl
        · exact Clight.eval_expr.eval_Econst_float f ty
        · exact THMATCH
  | Econst_single f ty =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        rw [eval_expr_c_unfold] at THMATCH
        rw [itreeS.bind_ret_l] at THMATCH
        apply NEXT b' (Vsingle f) thl
        · exact Clight.eval_expr.eval_Econst_single f ty
        · exact THMATCH
  | Econst_long i ty =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        rw [eval_expr_c_unfold] at THMATCH
        rw [itreeS.bind_ret_l] at THMATCH
        apply NEXT b' (Vlong i) thl
        · exact Clight.eval_expr.eval_Econst_long i ty
        · exact THMATCH
  | Evar id ty =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        by_cases HBAD : (!valid_ident id) = true
        · simp only [HBAD, if_true] at THMATCH
          removeUB
        · simp only [HBAD, Bool.false_eq_true, if_false] at THMATCH
          cases HE : alist_find id e with
          | none =>
              rw [HE] at THMATCH
              simp only at THMATCH
              cases HG : (CEnv.load_genvenv sk).id2blk
                  (Clightdefs.string_of_ident id) with
              | none =>
                  rw [HG] at THMATCH
                  simp only at THMATCH
                  removeUB
              | some idx =>
                  rw [HG] at THMATCH
                  simp only at THMATCH
                  rw [itreeS.bind_ret_l] at THMATCH
                  have HVALID : valid_ident id = true := by
                    cases HV : valid_ident id with
                    | false =>
                        exfalso
                        apply HBAD
                        rw [HV]
                        rfl
                    | true => rfl
                  have HID : id = Clightdefs.ident_of_string
                      (Clightdefs.string_of_ident id) := by
                    unfold valid_ident at HVALID
                    exact of_decide_eq_true HVALID
                  have HFIND : Genv.find_symbol prog_ge.genv_genv id =
                      some (Pos.of_succ_nat idx) := by
                    rcases MGE with ⟨WFSK, HMGE, ELEM, MGE_REV⟩
                    have HF := HMGE (Clightdefs.string_of_ident id) idx HG
                    rw [← HID] at HF
                    rw [EQ2] at HF
                    exact HF
                  apply NEXT b' (Vptr (Pos.of_succ_nat idx) Ptrofs.zero) thl
                  · apply Clight.eval_lvalue.eval_Evar_global
                    · exact env_match_none e te id ME HE
                    · exact HFIND
                  · exact THMATCH
          | some binding =>
              rcases binding with ⟨l, ty'⟩
              rw [HE] at THMATCH
              simp only at THMATCH
              by_cases HTY : ty = ty'
              · simp only [HTY, if_true] at THMATCH
                rw [itreeS.bind_ret_l] at THMATCH
                subst ty'
                apply NEXT b' (Vptr l Ptrofs.zero) thl
                · apply Clight.eval_lvalue.eval_Evar_local
                  exact env_match_some e te l ty id ME HE
                · exact THMATCH
              · simp only [HTY, if_false] at THMATCH
                removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        rw [eval_expr_c_unfold] at THMATCH
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        by_cases HBAD : (!valid_ident id) = true
        · simp only [HBAD, if_true] at THMATCH
          removeUB
        · simp only [HBAD, Bool.false_eq_true, if_false] at THMATCH
          cases HE : alist_find id e with
          | none =>
              rw [HE] at THMATCH
              simp only at THMATCH
              cases HG : (CEnv.load_genvenv sk).id2blk
                  (Clightdefs.string_of_ident id) with
              | none =>
                  rw [HG] at THMATCH
                  simp only at THMATCH
                  removeUB
              | some idx =>
                  rw [HG] at THMATCH
                  simp only at THMATCH
                  rw [itreeS.bind_ret_l] at THMATCH
                  rw [itreeS.bind_ret_r] at THMATCH
                  use_lemma (step_deref_loc (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) res)
                  apply NEXT
                  · apply Clight.eval_expr.eval_Elvalue
                    · apply Clight.eval_lvalue.eval_Evar_global
                      · exact env_match_none e te id ME HE
                      · have HVALID : valid_ident id = true := by
                          cases HV : valid_ident id with
                          | false =>
                              exfalso
                              apply HBAD
                              rw [HV]
                              rfl
                          | true => rfl
                        have HID : id = Clightdefs.ident_of_string
                            (Clightdefs.string_of_ident id) := by
                          unfold valid_ident at HVALID
                          exact of_decide_eq_true HVALID
                        rcases MGE with ⟨WFSK, HMGE, ELEM, MGE_REV⟩
                        have HF := HMGE (Clightdefs.string_of_ident id) idx HG
                        rw [← HID] at HF
                        rw [EQ2] at HF
                        exact HF
                    · assumption
                  · assumption
          | some binding =>
              rcases binding with ⟨l, ty'⟩
              rw [HE] at THMATCH
              simp only at THMATCH
              by_cases HTY : ty = ty'
              · simp only [HTY, if_true] at THMATCH
                subst ty'
                rw [itreeS.bind_ret_l] at THMATCH
                rw [itreeS.bind_ret_r] at THMATCH
                use_lemma (step_deref_loc (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) res)
                apply NEXT
                · apply Clight.eval_expr.eval_Elvalue
                  · apply Clight.eval_lvalue.eval_Evar_local
                    exact env_match_some e te l ty id ME HE
                  · assumption
                · assumption
              · simp only [HTY, if_false] at THMATCH
                removeUB
  | Etempvar id ty =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        rw [eval_expr_c_unfold] at THMATCH
        simp only at THMATCH
        removeUB
        rename_i ov v HV
        have HTEMP : PTree.get id tle = some v := by
          rcases MLE with ⟨ML⟩
          exact ML id v HV
        apply NEXT b' v thl
        · exact Clight.eval_expr.eval_Etempvar id ty v HTEMP
        · exact THMATCH
  | Ederef a ty IH =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        rw [itreeS.bind_bind] at THMATCH
        use_next IH.2
        removeUB
        apply NEXT
        · apply Clight.eval_lvalue.eval_Ederef
          · assumption
          · assumption
        · assumption
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        rw [eval_expr_c_unfold] at THMATCH
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        rw [itreeS.bind_bind] at THMATCH
        rw [itreeS.bind_bind] at THMATCH
        use_next IH.2
        removeUB
        use_lemma (step_deref_loc (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        rw [itreeS.bind_ret_l] at H
        apply NEXT
        · apply Clight.eval_expr.eval_Elvalue
          · apply Clight.eval_lvalue.eval_Ederef
            · assumption
            · assumption
          · assumption
        · assumption
  | Eaddrof a ty IH =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        rw [eval_expr_c_unfold] at THMATCH
        simp only at THMATCH
        apply IH.1 b' ktr ktr' thl
        · intro b0 vp thl' HEVAL HTH
          apply NEXT b0 vp thl'
          · exact Clight.eval_expr.eval_Eaddrof a ty vp HEVAL
          · exact HTH
        · exact THMATCH
  | Eunop op a ty IH =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        rw [eval_expr_c_unfold] at THMATCH
        simp only at THMATCH
        rw [itreeS.bind_bind] at THMATCH
        use_next IH.2
        use_lemma (step_unary_op (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        apply NEXT
        · apply Clight.eval_expr.eval_Eunop
          · assumption
          · assumption
        · assumption
  | Ebinop op a1 a2 ty IH1 IH2 =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        rw [eval_expr_c_unfold] at THMATCH
        simp only at THMATCH
        rw [itreeS.bind_bind] at THMATCH
        use_next IH1.2
        rw [itreeS.bind_bind] at H
        use_next IH2.2
        use_lemma (step_binary_op (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        apply NEXT
        · apply Clight.eval_expr.eval_Ebinop
          · assumption
          · assumption
          · rw [← EQ1]
            assumption
        · assumption
  | Ecast a ty IH =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        rw [eval_expr_c_unfold] at THMATCH
        simp only at THMATCH
        rw [itreeS.bind_bind] at THMATCH
        use_next IH.2
        use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) res)
        apply NEXT
        · apply Clight.eval_expr.eval_Ecast
          · assumption
          · assumption
        · assumption
  | Efield a id ty IH =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        rw [itreeS.bind_bind] at THMATCH
        use_next IH.2
        rename_i b0 v HEVAL
        by_cases HBAD : (!is_ptr_val v) = true
        · simp only [HBAD, if_true] at H
          removeUB
        · simp only [HBAD, Bool.false_eq_true, if_false] at H
          have HPTR : is_ptr_val v = true := by
            cases HV : is_ptr_val v with
            | false =>
                exfalso
                apply HBAD
                rw [HV]
                rfl
            | true => rfl
          cases HTYPE : Clight.typeof a with
          | Tvoid =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tint sz si attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tlong si attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tfloat sz attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tpointer elt attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tarray elt sz attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tfunction args ret cc =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tstruct sid attr =>
              rw [HTYPE] at H
              simp only at H
              cases HC : alist_find sid ce with
              | none =>
                  rw [HC] at H
                  removeUB
              | some co =>
                  rw [HC] at H
                  simp only [CRIS.unwrapU] at H
                  rw [itreeS.bind_ret_l] at H
                  cases HFIELD : field_offset ce id co.co_members with
                  | Error msg =>
                      rw [HFIELD] at H
                      removeUB
                  | OK delta =>
                      rw [HFIELD] at H
                      cases HARCH : Archi.ptr64 with
                      | false =>
                          simp only [HARCH, Bool.false_eq_true, if_false] at H
                          rw [itreeS.bind_ret_l] at H
                          apply NEXT b0
                            (Val.add v (Vptrofs (Ptrofs.repr delta))) th
                          · apply Clight.eval_lvalue.eval_Efield_struct
                            · exact HEVAL
                            · exact HPTR
                            · exact HTYPE
                            · rw [← EQ1]
                              exact cenv_match_some ce tce co sid MCE HC
                            · rw [match_field_offset prog_ge tce ce id
                                co.co_members EQ1.symm MCE]
                              exact HFIELD
                            · simp only [HARCH, Bool.false_eq_true, if_false]
                          · exact H
                      | true =>
                          simp only [HARCH, if_true] at H
                          rw [itreeS.bind_ret_l] at H
                          apply NEXT b0
                            (Val.addl v (Vptrofs (Ptrofs.repr delta))) th
                          · apply Clight.eval_lvalue.eval_Efield_struct
                            · exact HEVAL
                            · exact HPTR
                            · exact HTYPE
                            · rw [← EQ1]
                              exact cenv_match_some ce tce co sid MCE HC
                            · rw [match_field_offset prog_ge tce ce id
                                co.co_members EQ1.symm MCE]
                              exact HFIELD
                            · simp only [HARCH, if_true]
                          · exact H
          | Tunion sid attr =>
              rw [HTYPE] at H
              simp only at H
              cases HC : alist_find sid ce with
              | none =>
                  rw [HC] at H
                  removeUB
              | some co =>
                  rw [HC] at H
                  simp only [CRIS.unwrapU] at H
                  rw [itreeS.bind_ret_l] at H
                  rw [itreeS.bind_ret_l] at H
                  apply NEXT b0 v th
                  · apply Clight.eval_lvalue.eval_Efield_union
                    · exact HEVAL
                    · exact HPTR
                    · exact HTYPE
                    · rw [← EQ1]
                      exact cenv_match_some ce tce co sid MCE HC
                  · exact H
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        rw [eval_expr_c_unfold] at THMATCH
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        rw [itreeS.bind_bind] at THMATCH
        rw [itreeS.bind_bind] at THMATCH
        use_next IH.2
        rename_i b0 v HEVAL
        by_cases HBAD : (!is_ptr_val v) = true
        · simp only [HBAD, if_true] at H
          removeUB
        · simp only [HBAD, Bool.false_eq_true, if_false] at H
          have HPTR : is_ptr_val v = true := by
            cases HV : is_ptr_val v with
            | false =>
                exfalso
                apply HBAD
                rw [HV]
                rfl
            | true => rfl
          cases HTYPE : Clight.typeof a with
          | Tvoid =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tint sz si attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tlong si attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tfloat sz attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tpointer elt attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tarray elt sz attr =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tfunction args ret cc =>
              rw [HTYPE] at H
              simp only at H
              removeUB
          | Tstruct sid attr =>
              rw [HTYPE] at H
              simp only at H
              cases HC : alist_find sid ce with
              | none =>
                  rw [HC] at H
                  removeUB
              | some co =>
                  rw [HC] at H
                  simp only [CRIS.unwrapU] at H
                  rw [itreeS.bind_ret_l] at H
                  cases HFIELD : field_offset ce id co.co_members with
                  | Error msg =>
                      rw [HFIELD] at H
                      removeUB
                  | OK delta =>
                      rw [HFIELD] at H
                      cases HARCH : Archi.ptr64 with
                      | false =>
                          simp only [HARCH, Bool.false_eq_true, if_false] at H
                          rw [itreeS.bind_ret_l] at H
                          rw [itreeS.bind_ret_r] at H
                          use_lemma (step_deref_loc (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) res)
                          apply NEXT
                          · apply Clight.eval_expr.eval_Elvalue
                              (lv := Val.add v
                                (Vptrofs (Ptrofs.repr delta)))
                            · apply Clight.eval_lvalue.eval_Efield_struct
                              · exact HEVAL
                              · exact HPTR
                              · exact HTYPE
                              · rw [← EQ1]
                                exact cenv_match_some ce tce co sid MCE HC
                              · rw [match_field_offset prog_ge tce ce id
                                  co.co_members EQ1.symm MCE]
                                exact HFIELD
                              · simp only [HARCH, Bool.false_eq_true, if_false]
                            · assumption
                          · assumption
                      | true =>
                          simp only [HARCH, if_true] at H
                          rw [itreeS.bind_ret_l] at H
                          rw [itreeS.bind_ret_r] at H
                          use_lemma (step_deref_loc (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) res)
                          apply NEXT
                          · apply Clight.eval_expr.eval_Elvalue
                              (lv := Val.addl v
                                (Vptrofs (Ptrofs.repr delta)))
                            · apply Clight.eval_lvalue.eval_Efield_struct
                              · exact HEVAL
                              · exact HPTR
                              · exact HTYPE
                              · rw [← EQ1]
                                exact cenv_match_some ce tce co sid MCE HC
                              · rw [match_field_offset prog_ge tce ce id
                                  co.co_members EQ1.symm MCE]
                                exact HFIELD
                              · simp only [HARCH, if_true]
                            · assumption
                          · assumption
          | Tunion sid attr =>
              rw [HTYPE] at H
              simp only at H
              cases HC : alist_find sid ce with
              | none =>
                  rw [HC] at H
                  removeUB
              | some co =>
                  rw [HC] at H
                  simp only [CRIS.unwrapU] at H
                  rw [itreeS.bind_ret_l] at H
                  rw [itreeS.bind_ret_l] at H
                  rw [itreeS.bind_ret_r] at H
                  use_lemma (step_deref_loc (Γ := Γ) («Σ» := «Σ»)
                    (α := α) (β := β) (τ := τ) res)
                  apply NEXT
                  · apply Clight.eval_expr.eval_Elvalue (lv := v)
                    · apply Clight.eval_lvalue.eval_Efield_union
                      · exact HEVAL
                      · exact HPTR
                      · exact HTYPE
                      · rw [← EQ1]
                        exact cenv_match_some ce tce co sid MCE HC
                    · assumption
                  · assumption
  | Esizeof ty1 ty =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        rw [eval_expr_c_unfold] at THMATCH
        rw [itreeS.bind_ret_l] at THMATCH
        have HSIZE :
            ClightPlus.sizeof ce ty1 =
              Ctypes.sizeof prog_ge.genv_cenv ty1 := by
          rw [← EQ1]
          exact (match_sizeof ty1 ce tce MCE).symm
        rw [HSIZE] at THMATCH
        apply NEXT b'
          (Vptrofs (Ptrofs.repr
            (Ctypes.sizeof prog_ge.genv_cenv ty1))) thl
        · exact Clight.eval_expr.eval_Esizeof ty1 ty
        · exact THMATCH
  | Ealignof ty1 ty =>
      constructor
      · intro b' ktr ktr' thl NEXT THMATCH
        unfold_wrappers
        simp only [eval_lvalue_c, _eval_lvalue_c] at THMATCH
        removeUB
      · intro b' ktr ktr' thl NEXT THMATCH
        rw [eval_expr_c_unfold] at THMATCH
        rw [itreeS.bind_ret_l] at THMATCH
        have HALIGN :
            ClightPlus.alignof ce ty1 =
              Ctypes.alignof prog_ge.genv_cenv ty1 := by
          rw [← EQ1]
          exact (match_alignof ty1 ce tce MCE).symm
        rw [HALIGN] at THMATCH
        apply NEXT b'
          (Vptrofs (Ptrofs.repr
            (Ctypes.alignof prog_ge.genv_cenv ty1))) thl
        · exact Clight.eval_expr.eval_Ealignof ty1 ty
        · exact THMATCH

@[rocq_alias step_eval_lvalue]
theorem step_eval_lvalue
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (prog_ge : Clight.genv) (sk : GEnv.t.{0})
    (tge : Genv.t Clight.fundef Ctypes.type)
    (ce : cp_cenv) (tce : Ctypes.composite_env) (m : mem)
    (e : cp_env) (te : Clight.env) (le : cp_tenv) (tle : Clight.temp_env)
    (pstate : GMap key (Option Any.t.{0}))
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : has_mem_funs (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ms)
    (EQ1 : tce = prog_ge.genv_cenv)
    (EQ2 : tge = prog_ge.genv_genv)
    (MGE : match_genv sk tge)
    (MCE : match_cenv ce tce)
    (ME : match_env e te)
    (MLE : match_tenv le tle)
    (a : Clight.expr)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- eval_lvalue_c sk ce e le a ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ (b' : Bool) (vp : val)
        (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})),
      Clight.eval_lvalue prog_ge te tle m a vp →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr vp) ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (pstate, res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  have STEP := _step_eval (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) res L b r tstate ms prog_ge sk tge ce tce m
    e te le tle pstate WF PSTATE FFIND EQ1 EQ2 MGE MCE ME MLE a
  exact STEP.1 b' ktr ktr' thl NEXT THMATCH

@[rocq_alias step_eval_expr]
theorem step_eval_expr
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (prog_ge : Clight.genv) (sk : GEnv.t.{0})
    (tge : Genv.t Clight.fundef Ctypes.type)
    (ce : cp_cenv) (tce : Ctypes.composite_env) (m : mem)
    (e : cp_env) (te : Clight.env) (le : cp_tenv) (tle : Clight.temp_env)
    (pstate : GMap key (Option Any.t.{0}))
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : has_mem_funs (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ms)
    (EQ1 : tce = prog_ge.genv_cenv)
    (EQ2 : tge = prog_ge.genv_genv)
    (MGE : match_genv sk tge)
    (MCE : match_cenv ce tce)
    (ME : match_env e te)
    (MLE : match_tenv le tle)
    (a : Clight.expr)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- eval_expr_c sk ce e le a ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ (b' : Bool) (v : val)
        (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})),
      Clight.eval_expr prog_ge te tle m a v →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr v) ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (pstate, res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  have STEP := _step_eval (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) res L b r tstate ms prog_ge sk tge ce tce m
    e te le tle pstate WF PSTATE FFIND EQ1 EQ2 MGE MCE ME MLE a
  exact STEP.2 b' ktr ktr' thl NEXT THMATCH

@[rocq_alias step_eval_exprlist]
theorem step_eval_exprlist
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (prog_ge : Clight.genv) (sk : GEnv.t.{0})
    (tge : Genv.t Clight.fundef Ctypes.type)
    (ce : cp_cenv) (tce : Ctypes.composite_env) (m : mem)
    (e : cp_env) (te : Clight.env) (le : cp_tenv) (tle : Clight.temp_env)
    (pstate : GMap key (Option Any.t.{0}))
    (ktr : List val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : has_mem_funs (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) ms)
    (EQ1 : tce = prog_ge.genv_cenv)
    (EQ2 : tge = prog_ge.genv_genv)
    (MGE : match_genv sk tge)
    (MCE : match_cenv ce tce)
    (ME : match_env e te)
    (MLE : match_tenv le tle)
    (al : List Clight.expr) (tyl : Ctypes.typelist)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- eval_exprlist_c sk ce e le al tyl ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ (b' : Bool) (vl : List val)
        (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})),
      Clight.eval_exprlist prog_ge te tle m al tyl vl →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr vl) ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (pstate, res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  induction al generalizing tyl b' ktr thl with
  | nil =>
      cases tyl with
      | Tnil =>
          unfold_wrappers
          simp only [eval_exprlist_c] at THMATCH
          rw [itreeS.bind_ret_l] at THMATCH
          apply NEXT b' [] thl
          · exact Clight.eval_exprlist.eval_Enil
          · exact THMATCH
      | Tcons ty tyl =>
          unfold_wrappers
          simp only [eval_exprlist_c] at THMATCH
          removeUB
  | cons a al IH =>
      cases tyl with
      | Tnil =>
          unfold_wrappers
          simp only [eval_exprlist_c] at THMATCH
          removeUB
      | Tcons ty tyl =>
          unfold_wrappers
          simp only [eval_exprlist_c] at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          use_lemma (step_eval_expr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_head v1 EVAL
          rw [itreeS.bind_bind] at H
          use_next IH
          rename_i b_tail vl TAIL
          rw [itreeS.bind_bind] at H
          rcases FFIND with
            ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
              NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
          use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_cast v2 CAST
          rw [itreeS.bind_ret_l] at H
          apply NEXT
          · apply Clight.eval_exprlist.eval_Econs
            · exact EVAL
            · exact CAST
            · exact TAIL
          · exact H

end PROOF

end


end ClightPlus
