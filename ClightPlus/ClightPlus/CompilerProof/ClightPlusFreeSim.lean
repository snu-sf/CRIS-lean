/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusExprgen
public import ClightPlus.Compiler.ClightPlusFungen
public import ClightPlus.CompilerProof.STS2SmallStep
public import ClightPlus.Mem.ClightPlusMemI
public import ClightPlus.CompilerProof.ClightPlusMatchEnv
public import ClightPlus.CompilerProof.ClightPlusLenvSim
public import ClightPlus.CompilerProof.ClightPlusSimLib
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Simulation of ClightPlus deallocation

Lean port of `compiler_proof/ClightPlusFreeSim.v`.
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

@[rocq_alias step_free]
theorem step_free
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (tge : Genv.t Clight.fundef Ctypes.type) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.free) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (List val) val) MemI.free i))))))
    (vl : List val)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ») MemName.free vl ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ v m' thl,
      extcall_free_sem (Genv.to_senv tge) vl m E0 v m' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr v) ;;
         ktr' x) →
      paco4 (_sim L) r true b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (PartialMap.insert pstate MemI.v_mem
              (some (((m' : mem)↑) : Any.t.{0})), res) ;;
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
  get_call
  get_fun MemI.free
  rw [SBRed.tau, Red.tau, itreeS.bind_tau] at H
  get_tau
  unfold CRIS.cgetU at H
  rw [itreeS.bind_bind] at H
  rw [itreeS.bind_bind] at H
  get_get
  rw [itreeS.bind_bind] at H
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
  case h_1 =>
    rename_i _ _ i HARCH
    normalize
    split at H
    case isTrue =>
      rename_i HNULL
      normalize
      get_ret
      get_tau
      rw [Any.upcast_downcast] at H
      normalize
      have HI : i = Int64.zero :=
        Int64.same_if_eq i Int64.zero HNULL
      subst i
      have HINSERT :
          PartialMap.insert pstate MemI.v_mem
            (some (((m : mem)↑) : Any.t.{0})) = pstate :=
        ExtensionalPartialMap.equiv_iff_eq.mp
          (Iris.Std.insert_id PSTATE)
      rw [← HINSERT]
      apply NEXT Vundef m th
      · simpa only [Vnullptr, HARCH, if_true] using
          (extcall_free_sem_null (ge := Genv.to_senv tge) m)
      · exact H
    case isFalse =>
      split at H
      case h_1 =>
        rename_i _ b0 ofs HPTR
        split at H
        case h_1 =>
          rename_i _ vsz HLOAD
          normalize
          have HNEG :
              Coqlib.proj_sumbool (Coqlib.zlt 0 (-1)) = false := by
            rfl
          cases vsz with
          | Vundef =>
              rw [HARCH] at H
              rw [HNEG] at H
              rw [if_neg (by decide : ¬ (false = true))] at H
              removeUB
          | Vint i32 =>
              rw [HARCH] at H
              rw [HNEG] at H
              rw [if_neg (by decide : ¬ (false = true))] at H
              removeUB
          | Vlong i1 =>
              rw [HARCH] at H
              dsimp only at H
              split at H
              case isTrue =>
                rename_i HPOSBOOL
                split at H
                case h_1 =>
                  rename_i _ m' HFREE
                  normalize
                  unfold CRIS.cput at H
                  rw [itreeS.bind_bind] at H
                  rw [itreeS.bind_ret_l] at H
                  get_put
                  get_tau
                  rw [Any.upcast_downcast] at H
                  normalize
                  have HVPTROFS :
                      Vptrofs (Ptrofs.of_int64 i1) = Vlong i1 := by
                    unfold Vptrofs
                    rw [HARCH]
                    exact congrArg Vlong
                      (Ptrofs.to_int64_of_int64 i1 HARCH)
                  have HRANGE :
                      0 ≤ Int64.unsigned i1 ∧
                        Int64.unsigned i1 ≤ Ptrofs.max_unsigned := by
                    have HRANGE64 := Int64.unsigned_range_2 i1
                    unfold Ptrofs.max_unsigned Ptrofs.wordsize
                    rw [HARCH]
                    exact HRANGE64
                  have HPOS : 0 < Int64.unsigned i1 := by
                    cases HZLT : Coqlib.zlt 0 (Int64.unsigned i1) with
                    | isTrue hzlt =>
                        exact hzlt
                    | isFalse hzlt =>
                        simp only [Coqlib.proj_sumbool, HZLT,
                          Bool.false_eq_true] at HPOSBOOL
                  apply NEXT Vundef m' th
                  · apply extcall_free_sem_ptr
                      (ge := Genv.to_senv tge) (b := b0) (lo := ofs)
                      (sz := Ptrofs.of_int64 i1)
                    · exact HPTR
                    · rw [HVPTROFS]
                      exact HLOAD
                    · unfold Ptrofs.of_int64
                      rw [Ptrofs.unsigned_repr _ HRANGE]
                      exact HPOS
                    · unfold Ptrofs.of_int64
                      rw [Ptrofs.unsigned_repr _ HRANGE]
                      exact HFREE
                  · exact H
                case h_2 =>
                  rw [itreeS.bind_bind] at H
                  rw [itreeS.bind_bind] at H
                  rw [take_false_bind] at H
                  apply SimLEM.kill_by_ub (L := L) (TH := H)
              case isFalse =>
                removeUB
          | Vfloat f =>
              rw [HARCH] at H
              rw [HNEG] at H
              rw [if_neg (by decide : ¬ (false = true))] at H
              removeUB
          | Vsingle f =>
              rw [HARCH] at H
              rw [HNEG] at H
              rw [if_neg (by decide : ¬ (false = true))] at H
              removeUB
          | Vptr b1 ofs1 =>
              rw [HARCH] at H
              rw [HNEG] at H
              rw [if_neg (by decide : ¬ (false = true))] at H
              removeUB
        case h_2 =>
          rw [itreeS.bind_bind] at H
          rw [itreeS.bind_bind] at H
          rw [take_false_bind] at H
          apply SimLEM.kill_by_ub (L := L) (TH := H)
      case h_2 =>
        removeUB
  case h_2 =>
    rename_i _ _ _ HARCH
    simp only [Archi.ptr64, Bool.true_eq_false] at HARCH
  case h_3 =>
    rename_i _ _ addr HNOTLONG HNOTINT
    normalize
    rw [if_neg (by decide : ¬ (false = true))] at H
    have HARCH : Archi.ptr64 = true := by
      simp only [Archi.ptr64]
    split at H
    case h_1 =>
      rename_i _ b0 ofs HPTR
      split at H
      case h_1 =>
        rename_i _ vsz HLOAD
        normalize
        have HNEG :
            Coqlib.proj_sumbool (Coqlib.zlt 0 (-1)) = false := by
          rfl
        cases vsz with
        | Vundef =>
            rw [HARCH] at H
            rw [HNEG] at H
            rw [if_neg (by decide : ¬ (false = true))] at H
            removeUB
        | Vint i32 =>
            rw [HARCH] at H
            rw [HNEG] at H
            rw [if_neg (by decide : ¬ (false = true))] at H
            removeUB
        | Vlong i1 =>
            rw [HARCH] at H
            dsimp only at H
            split at H
            case isTrue =>
              rename_i HPOSBOOL
              split at H
              case h_1 =>
                rename_i _ m' HFREE
                normalize
                unfold CRIS.cput at H
                rw [itreeS.bind_bind] at H
                rw [itreeS.bind_ret_l] at H
                get_put
                get_tau
                rw [Any.upcast_downcast] at H
                normalize
                have HVPTROFS :
                    Vptrofs (Ptrofs.of_int64 i1) = Vlong i1 := by
                  unfold Vptrofs
                  rw [HARCH]
                  exact congrArg Vlong
                    (Ptrofs.to_int64_of_int64 i1 HARCH)
                have HRANGE :
                    0 ≤ Int64.unsigned i1 ∧
                      Int64.unsigned i1 ≤ Ptrofs.max_unsigned := by
                  have HRANGE64 := Int64.unsigned_range_2 i1
                  unfold Ptrofs.max_unsigned Ptrofs.wordsize
                  rw [HARCH]
                  exact HRANGE64
                have HPOS : 0 < Int64.unsigned i1 := by
                  cases HZLT : Coqlib.zlt 0 (Int64.unsigned i1) with
                  | isTrue hzlt =>
                      exact hzlt
                  | isFalse hzlt =>
                      simp only [Coqlib.proj_sumbool, HZLT,
                        Bool.false_eq_true] at HPOSBOOL
                apply NEXT Vundef m' th
                · apply extcall_free_sem_ptr
                    (ge := Genv.to_senv tge) (b := b0) (lo := ofs)
                    (sz := Ptrofs.of_int64 i1)
                  · exact HPTR
                  · rw [HVPTROFS]
                    exact HLOAD
                  · unfold Ptrofs.of_int64
                    rw [Ptrofs.unsigned_repr _ HRANGE]
                    exact HPOS
                  · unfold Ptrofs.of_int64
                    rw [Ptrofs.unsigned_repr _ HRANGE]
                    exact HFREE
                · exact H
              case h_2 =>
                rw [itreeS.bind_bind] at H
                rw [itreeS.bind_bind] at H
                rw [take_false_bind] at H
                apply SimLEM.kill_by_ub (L := L) (TH := H)
            case isFalse =>
              removeUB
        | Vfloat f =>
            rw [HARCH] at H
            rw [HNEG] at H
            rw [if_neg (by decide : ¬ (false = true))] at H
            removeUB
        | Vsingle f =>
            rw [HARCH] at H
            rw [HNEG] at H
            rw [if_neg (by decide : ¬ (false = true))] at H
            removeUB
        | Vptr b1 ofs1 =>
            rw [HARCH] at H
            rw [HNEG] at H
            rw [if_neg (by decide : ¬ (false = true))] at H
            removeUB
      case h_2 =>
        rw [itreeS.bind_bind] at H
        rw [itreeS.bind_bind] at H
        rw [take_false_bind] at H
        apply SimLEM.kill_by_ub (L := L) (TH := H)
    case h_2 =>
      removeUB
  case h_4 =>
    removeUB

@[rocq_alias _step_freeing_stack]
theorem _step_freeing_stack
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : Unit → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (ce : cp_cenv) (m : mem) (e : cp_env)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.sfree) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (Option block × _root_.Int) Unit)
                    MemI.sfree i))))))
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- free_list_aux (eff := crisE.{0} «Σ»)
              (ClightPlus.blocks_of_env ce e) ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b' m' thl,
      Mem.free_list m
          ((ClightPlus.blocks_of_env ce e).map
            (map_fst (fun b : block => (b, (0 : _root_.Int))))) = some m' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr ()) ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (PartialMap.insert pstate MemI.v_mem
              (some (((m' : mem)↑) : Any.t.{0})), res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  generalize HL : ClightPlus.blocks_of_env ce e = l at THMATCH NEXT
  clear HL
  induction l generalizing b' thl m pstate with
  | nil =>
      simp only [free_list_aux, itreeS.bind_ret_l] at THMATCH
      have HINSERT :
          PartialMap.insert pstate MemI.v_mem
              (some (((m : mem)↑) : Any.t.{0})) = pstate :=
        ExtensionalPartialMap.equiv_iff_eq.mp
          (Iris.Std.insert_id PSTATE)
      rw [← HINSERT]
      apply NEXT b' m thl
      · rfl
      · exact THMATCH
  | cons a l IH =>
      rcases a with ⟨blk, sz⟩
      simp only [free_list_aux] at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      unfold_wrappers
      get_call
      get_fun MemI.sfree
      rw [SBRed.tau, Red.tau, itreeS.bind_tau] at H
      get_tau
      unfold CRIS.cgetU at H
      rw [itreeS.bind_bind] at H
      rw [itreeS.bind_bind] at H
      get_get
      cases HFREE : Mem.free m blk 0 sz with
      | none =>
          rw [HFREE] at H
          simp only at H
          removeUB
      | some m' =>
          rw [HFREE] at H
          simp only at H
          rw [itreeS.bind_ret_l] at H
          unfold CRIS.cput at H
          rw [itreeS.bind_bind] at H
          rw [itreeS.bind_ret_l] at H
          get_put
          get_tau
          rw [Any.upcast_downcast] at H
          normalize
          apply IH (b' := true) (m := m')
            (pstate := PartialMap.insert pstate MemI.v_mem
              (some (((m' : mem)↑) : Any.t.{0})))
            (thl := th)
          · apply Iris.Std.LawfulPartialMap.all_insert
            · exact ⟨_, rfl⟩
            · exact WF
          · exact Iris.Std.lookup_insert
          · exact H
          · intro b'' m'' thl' HREST HTH
            have HINSERT :
                PartialMap.insert
                    (PartialMap.insert pstate MemI.v_mem
                      (some (((m' : mem)↑) : Any.t.{0})))
                    MemI.v_mem (some (((m'' : mem)↑) : Any.t.{0})) =
                  PartialMap.insert pstate MemI.v_mem
                    (some (((m'' : mem)↑) : Any.t.{0})) :=
              ExtensionalPartialMap.equiv_iff_eq.mp
                Iris.Std.insert_insert
            rw [HINSERT]
            apply NEXT b'' m'' thl'
            · simpa only [List.map, map_fst, Mem.free_list, HFREE]
                using! HREST
            · exact HTH

@[rocq_alias step_freeing_stack]
theorem step_freeing_stack
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : Unit → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (prog_ge : Clight.genv) (ce : cp_cenv)
    (tce : Ctypes.composite_env) (m : mem) (e : cp_env)
    (te : Clight.env) (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.sfree) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (Option block × _root_.Int) Unit)
                    MemI.sfree i))))))
    (EQ1 : tce = prog_ge.genv_cenv)
    (MCE : match_cenv ce tce)
    (ME : match_env e te)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- free_list_aux (eff := crisE.{0} «Σ»)
              (ClightPlus.blocks_of_env ce
                (PTree.elements (PTree_Properties.of_list e))) ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b' m' thl,
      Mem.free_list m (Clight.blocks_of_env prog_ge te) = some m' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr ()) ;;
         ktr' x) →
      paco4 (_sim L) r b' b
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (PartialMap.insert pstate MemI.v_mem
              (some (((m' : mem)↑) : Any.t.{0})), res) ;;
         Ret x.2)
        tstate) :
    paco4 (_sim L) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  apply _step_freeing_stack (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (τ := τ) res
    (L := L) (b' := b') (b := b) (r := r)
    (ktr := ktr) (ktr' := ktr') (tstate := tstate) (ms := ms)
    (ce := ce) (m := m)
    (e := PTree.elements (PTree_Properties.of_list e))
    (pstate := pstate) (thl := thl)
    (WF := WF) (PSTATE := PSTATE) (FFIND := FFIND)
    (THMATCH := THMATCH)
  intro b'' m' thl' HFREE HTH
  apply NEXT b'' m' thl'
  · have HBLOCKS :
        List.map (map_fst (fun b : block =>
            (b, (0 : _root_.Int))))
            (ClightPlus.blocks_of_env ce
              (PTree.elements (PTree_Properties.of_list e))) =
          Clight.blocks_of_env prog_ge te := by
      unfold Clight.blocks_of_env ClightPlus.blocks_of_env
      have HELEMS :
          PTree.elements (PTree_Properties.of_list e) =
            PTree.elements te := by
        apply PTree.elements_extensional
        intro k
        cases ME with
        | match_env_intro _ HME => exact (HME k).symm
      rw [HELEMS]
      rw [List.map_map]
      rw [← match_block_of_binding tce ce prog_ge EQ1 MCE]
    rw [← HBLOCKS]
    exact HFREE
  · exact HTH

end PROOF

end

end ClightPlus
