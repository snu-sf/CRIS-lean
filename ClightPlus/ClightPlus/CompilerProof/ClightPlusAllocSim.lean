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

/-! # Simulation of ClightPlus allocation

Lean port of `compiler_proof/ClightPlusAllocSim.v`.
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

@[rocq_alias norepet]
theorem norepet (l : List ident) :
    id_list_norepet_c l = true → l.Nodup := by
  intro H
  exact of_decide_eq_true H

namespace ClightPlusAllocSim

@[rocq_alias ClightPlusAllocSim.disjoint]
theorem disjoint (l l' : List ident) :
    id_list_disjoint_c l l' = true → l.Disjoint l' := by
  intro H
  unfold id_list_disjoint_c at H
  rw [List.all_eq_true] at H
  intro id HID HID'
  have HNOT := H id HID
  rw [Bool.not_eq_true'] at HNOT
  have HCONTAINS : l'.contains id = true :=
    List.elem_eq_true_of_mem HID'
  rw [HCONTAINS] at HNOT
  exact Bool.noConfusion HNOT

end ClightPlusAllocSim

@[rocq_alias step_malloc]
theorem step_malloc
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
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.malloc) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (List val) val) MemI.malloc i))))))
    (vl : List val)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ») MemName.malloc vl ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ m' blk thl,
      extcall_malloc_sem (Genv.to_senv tge) vl m E0
        (Vptr blk Ptrofs.zero) m' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr (Vptr blk Ptrofs.zero)) ;;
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
  get_fun MemI.malloc
  rw [SBRed.tau, Red.tau, itreeS.bind_tau] at H
  get_tau
  unfold CRIS.cgetU at H
  rw [itreeS.bind_bind] at H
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
  removeUB
  case h_1 =>
    removeUB
    case h_1 =>
      rename_i _ _ i HPTR64 _ v HVHEAD _ m' HSTORE
      cases HVHEAD
      unfold CRIS.cput at H
      rw [itreeS.bind_bind] at H
      rw [itreeS.bind_ret_l] at H
      get_put
      get_tau
      rw [Any.upcast_downcast] at H
      normalize
      have HVPTROFS :
          Vptrofs (Ptrofs.of_int64 i) = Vlong i := by
        unfold Vptrofs
        rw [HPTR64]
        exact congrArg Vlong (Ptrofs.to_int64_of_int64 i HPTR64)
      have HRANGE :
          0 ≤ Int64.unsigned i ∧
            Int64.unsigned i ≤ Ptrofs.max_unsigned := by
        have HRANGE64 := Int64.unsigned_range_2 i
        unfold Ptrofs.max_unsigned Ptrofs.wordsize
        rw [HPTR64]
        exact HRANGE64
      apply NEXT m' (Mem.alloc m (-size_chunk Mptr) (Int64.unsigned i)).2 th
      · rw [← HVPTROFS]
        apply extcall_malloc_sem_intro
        · unfold Ptrofs.of_int64
          rw [Ptrofs.unsigned_repr _ HRANGE]
        · rw [HVPTROFS]
          exact HSTORE
      · exact H
    case h_2 =>
      normalize
      rw [take_false_bind] at H
      apply SimLEM.kill_by_ub (L := L) (TH := H)
  case h_2 =>
    removeUB
    rename_i _ _ i HPTR64 _ v HVHEAD
    cases HVHEAD
    split at H
    case h_1 =>
      rename_i _ _ _ _ m' HSTORE
      rw [itreeS.bind_ret_l] at H
      unfold CRIS.cput at H
      rw [itreeS.bind_bind] at H
      rw [itreeS.bind_ret_l] at H
      rw [itreeS.bind_bind] at H
      rw [itreeS.bind_ret_l] at H
      get_put
      get_tau
      rw [Any.upcast_downcast] at H
      normalize
      have HVPTROFS :
          Vptrofs (Ptrofs.of_int i) = Vint i := by
        unfold Vptrofs
        rw [HPTR64]
        exact congrArg Vint (Ptrofs.to_int_of_int i HPTR64)
      have HRANGE :
          0 ≤ Int.unsigned i ∧
            Int.unsigned i ≤ Ptrofs.max_unsigned := by
        have HRANGE32 := Int.unsigned_range_2 i
        unfold Ptrofs.max_unsigned Ptrofs.wordsize
        rw [HPTR64]
        exact HRANGE32
      apply NEXT m' (Mem.alloc m (-size_chunk Mptr) (Int.unsigned i)).2 th
      · rw [← HVPTROFS]
        apply extcall_malloc_sem_intro
        · unfold Ptrofs.of_int
          rw [Ptrofs.unsigned_repr _ HRANGE]
        · rw [HVPTROFS]
          exact HSTORE
      · exact H
    case h_2 =>
      normalize
      rw [take_false_bind] at H
      apply SimLEM.kill_by_ub (L := L) (TH := H)

@[rocq_alias step_alloc]
theorem step_alloc
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : block → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.salloc) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp _root_.Int block) MemI.salloc i))))))
    (sz : _root_.Int)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ») MemName.salloc sz ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ m' blk thl,
      Mem.alloc m 0 sz = (m', blk) →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr blk) ;;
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
  get_fun MemI.salloc
  rw [SBRed.tau, Red.tau, itreeS.bind_tau] at H
  get_tau
  unfold CRIS.cgetU at H
  rw [itreeS.bind_bind] at H
  rw [itreeS.bind_bind] at H
  get_get
  unfold CRIS.cput at H
  rw [itreeS.bind_bind] at H
  rw [itreeS.bind_ret_l] at H
  rw [itreeS.bind_bind] at H
  rw [itreeS.bind_ret_l] at H
  get_put
  get_tau
  rw [Any.upcast_downcast] at H
  normalize
  apply NEXT (Mem.alloc m 0 sz).1 (Mem.alloc m 0 sz).2 th
  · exact (Prod.eta (Mem.alloc m 0 sz)).symm
  · exact H

@[rocq_alias step_alloc_variables]
theorem step_alloc_variables
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : cp_env → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (prog_ge : Clight.genv) (ce : cp_cenv) (tce : Ctypes.composite_env)
    (m : mem) (e : cp_env) (te : Clight.env)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.salloc) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp _root_.Int block) MemI.salloc i))))))
    (EQ1 : tce = prog_ge.genv_cenv)
    (MCE : match_cenv ce tce) (ME : match_env e te)
    (l : List (ident × Ctypes.type))
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- alloc_variables_c ce e l ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b'' e' te' m' thl,
      (b' = true → b'' = true) →
      Clight.alloc_variables prog_ge te m l te' m' →
      match_env e' te' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr e') ;;
         ktr' x) →
      paco4 (_sim L) r b'' b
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
  induction l generalizing b' thl m pstate te e with
  | nil =>
      simp only [alloc_variables_c, itreeS.bind_ret_l] at THMATCH
      have HINSERT :
          PartialMap.insert pstate MemI.v_mem
            (some (((m : mem)↑) : Any.t.{0})) = pstate :=
        ExtensionalPartialMap.equiv_iff_eq.mp
          (Iris.Std.insert_id PSTATE)
      rw [← HINSERT]
      apply NEXT b' e te m thl
      · intro HB'
        exact HB'
      · exact alloc_variables_nil te m
      · exact ME
      · exact THMATCH
  | cons a l IH =>
      rcases a with ⟨id, ty⟩
      simp only [alloc_variables_c] at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      use_lemma (step_alloc (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) res)
      rename_i m' blk HALLOC
      apply IH (b' := true) (m := m')
        (e := alist_add id (blk, ty) e)
        (te := PTree.set id (blk, ty) te)
        (pstate := PartialMap.insert pstate MemI.v_mem
          (some (((m' : mem)↑) : Any.t.{0})))
        (thl := th)
      · apply Iris.Std.LawfulPartialMap.all_insert
        · exact ⟨_, rfl⟩
        · exact WF
      · exact Iris.Std.lookup_insert
      · exact match_update_e e te id blk ty ME
      · exact H
      · intro b'' e' te' m'' thl' HB' HREST HME HTH
        have HBTRUE : b'' = true := HB' rfl
        subst b''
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
        apply NEXT true e' te' m'' thl'
        · intro _
          rfl
        · apply alloc_variables_cons te m id ty l m' blk m'' te'
          · rw [← EQ1, match_sizeof ty ce tce MCE]
            exact HALLOC
          · exact HREST
        · exact HME
        · exact HTH

@[rocq_alias step_function_entry2]
theorem step_function_entry2
    (L : Smallstep.semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : cp_env × cp_tenv → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»))
    (prog_ge : Clight.genv) (ce : cp_cenv) (tce : Ctypes.composite_env)
    (m : mem) (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.salloc) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp _root_.Int block) MemI.salloc i))))))
    (EQ1 : tce = prog_ge.genv_cenv) (MCE : match_cenv ce tce)
    (f : Clight.function) (vl : List val)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- function_entry_c ce f vl ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ b'' e' le' te' tle' m' thl,
      (b' = true → b'' = true) →
      Clight.function_entry2 prog_ge f vl m te' tle' m' →
      match_env e' te' → match_tenv le' tle' →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr (e', le')) ;;
         ktr' x) →
      paco4 (_sim L) r b'' b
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
  unfold function_entry_c at THMATCH
  have MEEMPTY : match_env ([] : cp_env) Clight.empty_env := by
    apply match_env.match_env_intro
    · exact List.nodup_nil
    · intro k
      rfl
  removeUB
  case h_1 =>
    use_lemma (step_alloc_variables (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) res)
    rename_i HGUARD _ le HLE b'' e' te' m' HB' HALLOC HME
    rw [itreeS.bind_ret_l] at H
    rw [itreeS.bind_ret_l] at H
    have HBIND := match_bind_parameter_temps
      f.fn_params le vl (create_undef_temps f.fn_temps)
      (Clight.create_undef_temps f.fn_temps) HLE
      (match_create_undef_temps f.fn_temps)
    rcases HBIND with ⟨tle, HTLE, HMT⟩
    simp only [Bool.and_eq_true] at HGUARD
    rcases HGUARD with ⟨⟨HNV, HNP⟩, HDISJ⟩
    apply NEXT b'' e' le te' tle m' th
    · exact HB'
    · apply function_entry2_intro
      · exact norepet (Clight.var_names f.fn_vars) HNV
      · exact norepet (Clight.var_names f.fn_params) HNP
      · exact ClightPlusAllocSim.disjoint (Clight.var_names f.fn_params)
          (Clight.var_names f.fn_temps) HDISJ
      · exact HALLOC
      · exact HTLE
    · exact HME
    · exact HMT
    · exact H
  case h_2 =>
    use_lemma (step_alloc_variables (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) res)
    rename_i HGUARD _ HNONE b'' e' te' m' HB' HALLOC HME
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
    rw [itreeS.bind_bind] at H
    normalize
    rw [take_false_bind] at H
    apply SimLEM.kill_by_ub (L := L) (TH := H)

end PROOF

end

end ClightPlus
