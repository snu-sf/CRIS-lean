/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusFungen
public import ClightPlus.CompilerProof.ClightPlusFunSimLib
public import ClightPlus.CompilerProof.ClightPlusLoadSim
public import ClightPlus.CompilerProof.ClightPlusStoreSim
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Simulation of volatile loads and stores

Lean port of `compiler_proof/ClightPlusGetValidPtrSim.v`.
-/

namespace ClightPlus

open CRIS itreeS Paco
open Iris BI Iris.Std
open Ctypes Clight Smallstep
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

section PROOF

open SimAllTAC

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

variable (res : GRAUR «Σ»)

@[rocq_alias step_get_valid_ptr]
theorem step_get_valid_ptr
    (L : semantics) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → L.state → Prop)
    (ktr : block × ptrofs → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (tstate : L.state) (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms)
        (fid MemName.get_valid_ptr) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp val (block × ptrofs))
                    MemI.get_valid_ptr i))))))
    (v : val)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ»)
              MemName.get_valid_ptr v ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ blk ofs thl,
      Mem.to_ptr v m = some (Vptr blk ofs) →
      Mem.perm m blk (Ptrofs.unsigned ofs) Cur Nonempty →
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr (blk, ofs)) ;;
         ktr' x) →
      paco4 (_sim L) r true b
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
  get_call
  get_fun MemI.get_valid_ptr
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
  removeUB
  removeUB
  case h_1 =>
    rename_i ptrOption ptr blk ofs HTO
    unfold CRIS.assume at H
    rw [itreeS.bind_bind] at H
    rw [itreeS.bind_ret_l] at H
    apply SimLEM.get_take (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) (L := L)
      (P := Mem.perm m blk (Ptrofs.unsigned ofs) Cur Nonempty)
      (Y := Any.t.{0}) (r := r) (scopes := MemI.scopes) (thl := th)
      (ktr := fun _ =>
        Ret (E := crisE.{0} «Σ»)
          (((blk, ofs) : block × ptrofs)↑))
      (tstate := tstate) (prog := LMod.prog ms) (b := b) (b' := true)
      (st := (pstate, res)) (TH := H)
    intro th p H
    get_ret
    get_tau
    rw [Any.upcast_downcast] at H
    normalize
    normalize
    exact NEXT blk ofs th HTO p H
  case h_2 =>
    normalize
    rw [take_false_bind] at H
    apply SimLEM.kill_by_ub (L := L) (TH := H)

@[rocq_alias step_vload]
theorem step_vload
    (prog : Clight.program) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → Clight.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem) (tstate : Clight.state)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (k : Clight.cont)
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms)
        (fid MemName.get_valid_ptr) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp val (block × ptrofs))
                    MemI.get_valid_ptr i))))))
    (LFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.load) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (memory_chunk × val) val)
                    MemI.load i))))))
    (sgenv : GEnv.t.{0}) (publics : List String)
    (tf : Clight.function) (te : Clight.env) (tle : Clight.temp_env)
    (oid : Option ident) (chunk : memory_chunk) (vl : List val)
    (MGE : match_genv sgenv (Clight.globalenv prog))
    (WFPUBLIC : List.map Clightdefs.ident_of_string publics =
      (Clight.globalenv prog).genv_genv.genv_public)
    (TSTATE :
      ∃ targs,
        ∃ tres cconv,
          tstate = Callstate
              (Ctypes.fundef.External (EF_vload chunk) targs tres cconv)
              vl (Kcall oid tf te tle k) m ∨
            ∃ al,
              tstate = State tf
                  (Sbuiltin oid (EF_vload chunk) targs al)
                  k te tle m ∧
                eval_exprlist (Clight.globalenv prog) te tle m al targs vl)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- _extcall_c sgenv publics (EF_vload chunk) vl ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ retv thl,
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr retv) ;;
         ktr' x) →
      paco4 (_sim (Clight.semantics2 prog)) r true true
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (pstate, res) ;;
         Ret x.2)
        (State tf Sskip k te (set_opttemp oid retv tle) m)) :
    paco4 (_sim (Clight.semantics2 prog)) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
      (pstate, res) ;;
       Ret x.2)
      tstate := by
  rename_i instSub instInv instCris
  have take_false_bind {A : Type 1}
      (ktrFalse : EventProp.{0} False → itree (crisE.{0} «Σ») A) :
      (h <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
          (EventProp.{0} False) (coreE.Take (EventProp.{0} False)) ;;
        ktrFalse h) =
        CRIS.impossibleU (E := crisE.{0} «Σ») (A := A) := by
    unfold CRIS.impossibleU
    apply congrArg
    funext h
    exact False.elim h.down.down
  unfold _extcall_c at THMATCH
  cases vl with
  | nil =>
      removeUB
  | cons addr vl =>
      cases vl with
      | nil =>
          simp only at THMATCH
          rw [itreeS.bind_bind] at THMATCH
          use_lemma (step_get_valid_ptr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i blk ofs HTO HPERM
          simp only at H
          unfold CRIS.unwrapU at H
          cases hgenv : sgenv[Nat.pred (Pos.toNat blk)]? with
          | none =>
              rw [hgenv] at H
              normalize
              rw [take_false_bind] at H
              apply SimLEM.kill_by_ub
                (L := Clight.semantics2 prog) (TH := H)
          | some pair =>
              rw [hgenv] at H
              normalize
              rcases pair with ⟨gsym, gdAny⟩
              cases hgd : Any.downcast
                  (T := globdef Clight.fundef Ctypes.type) gdAny with
              | none =>
                  rw [hgd] at H
                  normalize
                  rw [take_false_bind] at H
                  apply SimLEM.kill_by_ub
                    (L := Clight.semantics2 prog) (TH := H)
              | some gd =>
                  rw [hgd] at H
                  normalize
                  have HUP :
                      (((gd : globdef Clight.fundef Ctypes.type)↑) : Any.t.{0}) =
                        gdAny :=
                    Any.downcast_upcast gd gdAny hgd
                  have hgenv' : sgenv[Nat.pred (Pos.toNat blk)]? =
                      some (gsym,
                        (((gd : globdef Clight.fundef Ctypes.type)↑) : Any.t.{0})) := by
                    rw [HUP]
                    exact hgenv
                  rcases MGE with ⟨WFSK, MSYM, ELEM, MSYMREV⟩
                  have hfind := ELEM gsym (Nat.pred (Pos.toNat blk)) gd hgenv'
                  have HBLK :
                      Pos.of_succ_nat (Nat.pred (Pos.toNat blk)) = blk := by
                    apply Pos.Pos_toNat_inj
                    unfold Pos.of_succ_nat
                    have HTO' : ∀ n : Nat, (Pos.ofNat n).toNat = n + 1 := by
                      intro n
                      induction n with
                      | zero => rfl
                      | succ n IH =>
                          simp only [Pos.ofNat, Pos.succ_toNat, IH]
                    rw [HTO']
                    exact Nat.succ_pred_eq_of_pos (Pos.Pos_toNat_pos blk)
                  rw [HBLK] at hfind
                  cases gd with
                  | Gfun fd =>
                      have HVOL :
                          Genv.block_is_volatile
                              (Clight.globalenv prog).genv_genv blk = false := by
                        unfold Genv.block_is_volatile Genv.find_var_info
                        rw [hfind]
                      simp only [Bool.false_eq_true, ite_false] at H
                      use_lemma (stepSoad (Γ := Γ) («Σ» := «Σ») (α := α)
                        (β := β) (τ := τ) res)
                      rename_i loaded HLOAD
                      rcases TSTATE with
                        ⟨targs, tres, cconv, TSTATE | ⟨al, TSTATE, TSTATE0⟩⟩
                      · subst tstate
                        pfold
                        apply _sim._sim_intro
                        apply sim_def.sim_noevent_tgt
                        · intro tr st_tgt' TGTSTEP
                          cases TGTSTEP
                          rename_i vres' m' EXTCALL
                          simp only [external_call] at EXTCALL
                          cases EXTCALL
                          rename_i b0 ofs0 TOPTR LOAD
                          have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                            Option.some.inj (TOPTR.symm.trans HTO)
                          injection HPTR with HB HOFS
                          subst b0
                          subst ofs0
                          cases LOAD with
                          | volatile_load_vol id ev v =>
                              have VOLATILE :
                                  (Genv.to_senv
                                    (Clight.semantics2 prog).globalenv.genv_genv).block_is_volatile
                                      blk = true := by
                                assumption
                              change Genv.block_is_volatile
                                (Clight.globalenv prog).genv_genv blk = true at VOLATILE
                              rw [HVOL] at VOLATILE
                              contradiction
                          | volatile_load_nonvol =>
                              rfl
                        · refine ⟨E0,
                            Returnstate loaded (Kcall oid tf te tle k) m, ?_⟩
                          apply Clight.step_external_function
                          simp only [external_call]
                          apply volatile_load_sem_intro
                              (b := blk) (ofs := ofs) (addr := addr)
                          · exact HTO
                          · apply volatile_load_nonvol
                            · change Genv.block_is_volatile
                                (Clight.globalenv prog).genv_genv blk = false
                              exact HVOL
                            · unfold Mem.loadv at HLOAD
                              simpa only [Mem.to_ptr] using HLOAD
                        · intro st_tgt' TGTSTEP
                          cases TGTSTEP
                          rename_i vres' m' EXTCALL
                          simp only [external_call] at EXTCALL
                          cases EXTCALL
                          rename_i b0 ofs0 TOPTR LOAD
                          have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                            Option.some.inj (TOPTR.symm.trans HTO)
                          injection HPTR with HB HOFS
                          subst b0
                          subst ofs0
                          cases LOAD
                          rename_i NONVOL HLOAD'
                          have HMEM :
                              Mem.load chunk m blk (Ptrofs.unsigned ofs) =
                                some loaded := by
                            unfold Mem.loadv at HLOAD
                            simpa only [Mem.to_ptr] using HLOAD
                          have HRES : vres' = loaded :=
                            Option.some.inj (HLOAD'.symm.trans HMEM)
                          subst vres'
                          tgtstep
                          apply paco4_unfold (_sim (Clight.semantics2 prog))
                            (sim_mon (Clight.semantics2 prog)) r
                          exact NEXT loaded th H
                      · subst tstate
                        pfold
                        apply _sim._sim_intro
                        apply sim_def.sim_noevent_tgt
                        · intro tr st_tgt' TGTSTEP
                          cases TGTSTEP <;> try rfl
                          rename_i vargs vres' m' EVAL_ARGS EXTCALL
                          have HVARGS : vargs = [addr] :=
                            Clight_eval_exprlist_determ al vargs [addr]
                              (Clight.globalenv prog) te tle m targs
                              EVAL_ARGS TSTATE0
                          subst vargs
                          simp only [external_call] at EXTCALL
                          cases EXTCALL
                          rename_i b0 ofs0 TOPTR LOAD
                          have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                            Option.some.inj (TOPTR.symm.trans HTO)
                          injection HPTR with HB HOFS
                          subst b0
                          subst ofs0
                          cases LOAD with
                          | volatile_load_vol id ev v =>
                              have VOLATILE :
                                  (Genv.to_senv
                                    (Clight.semantics2 prog).globalenv.genv_genv).block_is_volatile
                                      blk = true := by
                                assumption
                              change Genv.block_is_volatile
                                (Clight.globalenv prog).genv_genv blk = true at VOLATILE
                              rw [HVOL] at VOLATILE
                              contradiction
                          | volatile_load_nonvol =>
                              rfl
                        · refine ⟨E0,
                            State tf Sskip k te
                              (set_opttemp oid loaded tle) m, ?_⟩
                          apply Clight.step_builtin
                          · exact TSTATE0
                          · simp only [external_call]
                            apply volatile_load_sem_intro
                                (b := blk) (ofs := ofs) (addr := addr)
                            · exact HTO
                            · apply volatile_load_nonvol
                              · change Genv.block_is_volatile
                                  (Clight.globalenv prog).genv_genv blk = false
                                exact HVOL
                              · unfold Mem.loadv at HLOAD
                                simpa only [Mem.to_ptr] using HLOAD
                        · intro st_tgt' TGTSTEP
                          cases TGTSTEP
                          case step_builtin =>
                            rename_i vargs vres' m' EVAL_ARGS EXTCALL
                            have HVARGS : vargs = [addr] :=
                              Clight_eval_exprlist_determ al vargs [addr]
                                (Clight.globalenv prog) te tle m targs
                                EVAL_ARGS TSTATE0
                            subst vargs
                            simp only [external_call] at EXTCALL
                            cases EXTCALL
                            rename_i b0 ofs0 TOPTR LOAD
                            have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                              Option.some.inj (TOPTR.symm.trans HTO)
                            injection HPTR with HB HOFS
                            subst b0
                            subst ofs0
                            cases LOAD
                            rename_i NONVOL HLOAD'
                            have HMEM :
                                Mem.load chunk m blk (Ptrofs.unsigned ofs) =
                                  some loaded := by
                              unfold Mem.loadv at HLOAD
                              simpa only [Mem.to_ptr] using HLOAD
                            have HRES : vres' = loaded :=
                              Option.some.inj (HLOAD'.symm.trans HMEM)
                            subst vres'
                            apply paco4_unfold (_sim (Clight.semantics2 prog))
                              (sim_mon (Clight.semantics2 prog)) r
                            exact NEXT loaded th H
                          case step_skip_or_continue_loop1 =>
                            rename_i s1 s2 k' HSKIP
                            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
                          case step_skip_break_switch =>
                            rename_i k' HSKIP
                            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
                  | Gvar gv =>
                      cases hvol : gv.gvar_volatile with
                      | false =>
                          have HVOL :
                              Genv.block_is_volatile
                                  (Clight.globalenv prog).genv_genv blk = false := by
                            unfold Genv.block_is_volatile Genv.find_var_info
                            rw [hfind]
                            exact hvol
                          simp only [hvol, Bool.false_eq_true, ite_false] at H
                          use_lemma (stepSoad (Γ := Γ) («Σ» := «Σ») (α := α)
                            (β := β) (τ := τ) res)
                          rename_i loaded HLOAD
                          rcases TSTATE with
                            ⟨targs, tres, cconv,
                              TSTATE | ⟨al, TSTATE, TSTATE0⟩⟩
                          · subst tstate
                            pfold
                            apply _sim._sim_intro
                            apply sim_def.sim_noevent_tgt
                            · intro tr st_tgt' TGTSTEP
                              cases TGTSTEP
                              rename_i vres' m' EXTCALL
                              simp only [external_call] at EXTCALL
                              cases EXTCALL
                              rename_i b0 ofs0 TOPTR LOAD
                              have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                Option.some.inj (TOPTR.symm.trans HTO)
                              injection HPTR with HB HOFS
                              subst b0
                              subst ofs0
                              cases LOAD with
                              | volatile_load_vol id ev v =>
                                  have VOLATILE :
                                      (Genv.to_senv
                                        (Clight.semantics2 prog).globalenv.genv_genv).block_is_volatile
                                          blk = true := by
                                    assumption
                                  change Genv.block_is_volatile
                                    (Clight.globalenv prog).genv_genv blk = true at VOLATILE
                                  rw [HVOL] at VOLATILE
                                  contradiction
                              | volatile_load_nonvol =>
                                  rfl
                            · refine ⟨E0,
                                Returnstate loaded (Kcall oid tf te tle k) m, ?_⟩
                              apply Clight.step_external_function
                              simp only [external_call]
                              apply volatile_load_sem_intro
                                  (b := blk) (ofs := ofs) (addr := addr)
                              · exact HTO
                              · apply volatile_load_nonvol
                                · change Genv.block_is_volatile
                                    (Clight.globalenv prog).genv_genv blk = false
                                  exact HVOL
                                · unfold Mem.loadv at HLOAD
                                  simpa only [Mem.to_ptr] using HLOAD
                            · intro st_tgt' TGTSTEP
                              cases TGTSTEP
                              rename_i vres' m' EXTCALL
                              simp only [external_call] at EXTCALL
                              cases EXTCALL
                              rename_i b0 ofs0 TOPTR LOAD
                              have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                Option.some.inj (TOPTR.symm.trans HTO)
                              injection HPTR with HB HOFS
                              subst b0
                              subst ofs0
                              cases LOAD
                              rename_i NONVOL HLOAD'
                              have HMEM :
                                  Mem.load chunk m blk (Ptrofs.unsigned ofs) =
                                    some loaded := by
                                unfold Mem.loadv at HLOAD
                                simpa only [Mem.to_ptr] using HLOAD
                              have HRES : vres' = loaded :=
                                Option.some.inj (HLOAD'.symm.trans HMEM)
                              subst vres'
                              tgtstep
                              apply paco4_unfold
                                (_sim (Clight.semantics2 prog))
                                (sim_mon (Clight.semantics2 prog)) r
                              exact NEXT loaded th H
                          · subst tstate
                            pfold
                            apply _sim._sim_intro
                            apply sim_def.sim_noevent_tgt
                            · intro tr st_tgt' TGTSTEP
                              cases TGTSTEP <;> try rfl
                              rename_i vargs vres' m' EVAL_ARGS EXTCALL
                              have HVARGS : vargs = [addr] :=
                                Clight_eval_exprlist_determ al vargs [addr]
                                  (Clight.globalenv prog) te tle m targs
                                  EVAL_ARGS TSTATE0
                              subst vargs
                              simp only [external_call] at EXTCALL
                              cases EXTCALL
                              rename_i b0 ofs0 TOPTR LOAD
                              have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                Option.some.inj (TOPTR.symm.trans HTO)
                              injection HPTR with HB HOFS
                              subst b0
                              subst ofs0
                              cases LOAD with
                              | volatile_load_vol id ev v =>
                                  have VOLATILE :
                                      (Genv.to_senv
                                        (Clight.semantics2 prog).globalenv.genv_genv).block_is_volatile
                                          blk = true := by
                                    assumption
                                  change Genv.block_is_volatile
                                    (Clight.globalenv prog).genv_genv blk = true at VOLATILE
                                  rw [HVOL] at VOLATILE
                                  contradiction
                              | volatile_load_nonvol =>
                                  rfl
                            · refine ⟨E0,
                                State tf Sskip k te
                                  (set_opttemp oid loaded tle) m, ?_⟩
                              apply Clight.step_builtin
                              · exact TSTATE0
                              · simp only [external_call]
                                apply volatile_load_sem_intro
                                    (b := blk) (ofs := ofs) (addr := addr)
                                · exact HTO
                                · apply volatile_load_nonvol
                                  · change Genv.block_is_volatile
                                      (Clight.globalenv prog).genv_genv blk = false
                                    exact HVOL
                                  · unfold Mem.loadv at HLOAD
                                    simpa only [Mem.to_ptr] using HLOAD
                            · intro st_tgt' TGTSTEP
                              cases TGTSTEP
                              case step_builtin =>
                                rename_i vargs vres' m' EVAL_ARGS EXTCALL
                                have HVARGS : vargs = [addr] :=
                                  Clight_eval_exprlist_determ al vargs [addr]
                                    (Clight.globalenv prog) te tle m targs
                                    EVAL_ARGS TSTATE0
                                subst vargs
                                simp only [external_call] at EXTCALL
                                cases EXTCALL
                                rename_i b0 ofs0 TOPTR LOAD
                                have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                  Option.some.inj (TOPTR.symm.trans HTO)
                                injection HPTR with HB HOFS
                                subst b0
                                subst ofs0
                                cases LOAD
                                rename_i NONVOL HLOAD'
                                have HMEM :
                                    Mem.load chunk m blk (Ptrofs.unsigned ofs) =
                                      some loaded := by
                                  unfold Mem.loadv at HLOAD
                                  simpa only [Mem.to_ptr] using HLOAD
                                have HRES : vres' = loaded :=
                                  Option.some.inj (HLOAD'.symm.trans HMEM)
                                subst vres'
                                apply paco4_unfold
                                  (_sim (Clight.semantics2 prog))
                                  (sim_mon (Clight.semantics2 prog)) r
                                exact NEXT loaded th H
                              case step_skip_or_continue_loop1 =>
                                rename_i s1 s2 k' HSKIP
                                rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
                              case step_skip_break_switch =>
                                rename_i k' HSKIP
                                rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
                      | true =>
                          have HVOL :
                              Genv.block_is_volatile
                                  (Clight.globalenv prog).genv_genv blk = true := by
                            unfold Genv.block_is_volatile Genv.find_var_info
                            rw [hfind]
                            exact hvol
                          simp only [hvol, ite_true] at H
                          cases hid : (CEnv.load_genvenv sgenv).blk2id
                              (Nat.pred (Pos.toNat blk)) with
                          | none =>
                              rw [hid] at H
                              normalize
                              rw [take_false_bind] at H
                              apply SimLEM.kill_by_ub
                                (L := Clight.semantics2 prog) (TH := H)
                          | some id =>
                              rw [hid] at H
                              normalize
                              removeUB
                              unfold ChooseORStuck at H
                              unfold CRIS.assume at H
                              unfold_wrappers
                              normalize
                              apply SimLEM.get_take
                                (Γ := Γ) («Σ» := «Σ») (α := α)
                                (β := β) (τ := τ)
                                (L := Clight.semantics2 prog)
                                (P := ∃ evv : eventval × val,
                                  eventval_match_plus sgenv publics evv.1
                                    (type_of_chunk chunk) evv.2)
                                (Y := Any.t.{0}) (r := r) (scopes := [])
                                (thl := th) (tstate := tstate)
                                (prog := LMod.prog ms) (b := b) (b' := true)
                                (st := (pstate, res))
                                (ktr := fun _ =>
                                  chosen <- trigger (E := coreE.{0})
                                    (F := crisE.{0} «Σ»)
                                    (ULift.{1,0}
                                      {evv : eventval × val //
                                        eventval_match_plus sgenv publics
                                          evv.1 (type_of_chunk chunk) evv.2})
                                    (coreE.Choose
                                      (ULift.{1,0}
                                        {evv : eventval × val //
                                          eventval_match_plus sgenv publics
                                            evv.1 (type_of_chunk chunk) evv.2})) ;;
                                  evv <- Ret (E := crisE.{0} «Σ»)
                                    chosen.down.val ;;
                                  r0 <-
                                    (_triggerIO_c (eff := crisE.{0} «Σ»)
                                        "compcert::vload"
                                        (chunk, Clightdefs.ident_of_string id,
                                          ofs, evv.1) ;;;
                                      Ret (Val.load_result chunk evv.2)) ;;
                                  ktr r0)
                                (ktr' := ktr') (TH := H)
                              intro th' HEX H
                              have HCENV :=
                                CEnv.load_genvenv_wf sgenv WFSK
                              have HID :
                                  (CEnv.load_genvenv sgenv).id2blk id =
                                    some (Nat.pred (Pos.toNat blk)) :=
                                (HCENV id (Nat.pred (Pos.toNat blk))).mpr hid
                              have HSYMB :=
                                MSYM id (Nat.pred (Pos.toNat blk)) HID
                              rw [HBLK] at HSYMB
                              rcases HEX with ⟨⟨ev0, v0⟩, HMATCH0⟩
                              have MGE' :
                                  match_genv sgenv
                                    (Clight.globalenv prog).genv_genv :=
                                ⟨WFSK, MSYM, ELEM, MSYMREV⟩
                              have HMATCHT :
                                  eventval_match
                                    (Genv.to_senv
                                      (Clight.globalenv prog).genv_genv)
                                    ev0 (type_of_chunk chunk) v0 :=
                                match_envventval_match sgenv
                                  (Clight.globalenv prog).genv_genv publics
                                  ev0 (type_of_chunk chunk) v0
                                  MGE' WFPUBLIC HMATCH0
                              pfold
                              apply _sim._sim_intro
                              apply sim_def.sim_vis
                              · rcases TSTATE with
                                  ⟨targs, tres, cconv,
                                    TSTATE | ⟨al, TSTATE, TSTATE0⟩⟩
                                · subst tstate
                                  refine ⟨[Event_vload chunk
                                      (Clightdefs.ident_of_string id) ofs ev0],
                                    Returnstate (Val.load_result chunk v0)
                                      (Kcall oid tf te tle k) m, ?_⟩
                                  apply Clight.step_external_function
                                  simp only [external_call]
                                  apply volatile_load_sem_intro
                                      (b := blk) (ofs := ofs) (addr := addr)
                                  · exact HTO
                                  · apply volatile_load_vol
                                        (id := Clightdefs.ident_of_string id)
                                        (ev := ev0) (v := v0)
                                    · exact HPERM
                                    · change Genv.block_is_volatile
                                        (Clight.globalenv prog).genv_genv blk = true
                                      exact HVOL
                                    · change Genv.find_symbol
                                        (Clight.globalenv prog).genv_genv
                                          (Clightdefs.ident_of_string id) = some blk
                                      exact HSYMB
                                    · exact HMATCHT
                                · subst tstate
                                  refine ⟨[Event_vload chunk
                                      (Clightdefs.ident_of_string id) ofs ev0],
                                    State tf Sskip k te
                                      (set_opttemp oid
                                        (Val.load_result chunk v0) tle) m, ?_⟩
                                  apply Clight.step_builtin
                                  · exact TSTATE0
                                  · simp only [external_call]
                                    apply volatile_load_sem_intro
                                        (b := blk) (ofs := ofs) (addr := addr)
                                    · exact HTO
                                    · apply volatile_load_vol
                                          (id := Clightdefs.ident_of_string id)
                                          (ev := ev0) (v := v0)
                                      · exact HPERM
                                      · change Genv.block_is_volatile
                                          (Clight.globalenv prog).genv_genv blk = true
                                        exact HVOL
                                      · change Genv.find_symbol
                                          (Clight.globalenv prog).genv_genv
                                            (Clightdefs.ident_of_string id) = some blk
                                        exact HSYMB
                                      · exact HMATCHT
                              · intro tr_tgt st_tgt' TGTSTEP
                                left
                                have TARGET :
                                    ∃ vres ev tid,
                                      (st_tgt' =
                                          Returnstate
                                            (Val.load_result chunk vres)
                                            (Kcall oid tf te tle k) m ∨
                                        st_tgt' =
                                          State tf Sskip k te
                                            (set_opttemp oid
                                              (Val.load_result chunk vres) tle) m) ∧
                                      (Genv.to_senv
                                          (Clight.globalenv prog).genv_genv).find_symbol
                                            tid = some blk ∧
                                      tr_tgt =
                                        [Event_vload chunk tid ofs ev] ∧
                                      eventval_match
                                        (Genv.to_senv
                                          (Clight.globalenv prog).genv_genv)
                                        ev (type_of_chunk chunk) vres := by
                                  rcases TSTATE with
                                    ⟨targs, tres, cconv,
                                      TSTATE | ⟨al, TSTATE, TSTATE0⟩⟩
                                  · subst tstate
                                    cases TGTSTEP
                                    rename_i vres' m' EXTCALL
                                    simp only [external_call] at EXTCALL
                                    cases EXTCALL
                                    rename_i b0 ofs0 TOPTR LOAD
                                    have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                      Option.some.inj (TOPTR.symm.trans HTO)
                                    injection HPTR with HB HOFS
                                    subst b0
                                    subst ofs0
                                    cases LOAD with
                                    | volatile_load_vol tid ev vres =>
                                        have TSYMB :
                                            (Genv.to_senv
                                              (Clight.globalenv prog).genv_genv).find_symbol
                                                tid = some blk := by
                                          assumption
                                        have TMATCH :
                                            eventval_match
                                              (Genv.to_senv
                                                (Clight.globalenv prog).genv_genv)
                                              ev (type_of_chunk chunk) vres := by
                                          assumption
                                        exact ⟨vres, ev, tid, Or.inl rfl,
                                          TSYMB, rfl, TMATCH⟩
                                    | volatile_load_nonvol =>
                                        have NONVOL :
                                            (Genv.to_senv
                                              (Clight.globalenv prog).genv_genv).block_is_volatile
                                                blk = false := by
                                          assumption
                                        change Genv.block_is_volatile
                                          (Clight.globalenv prog).genv_genv blk = false at NONVOL
                                        rw [HVOL] at NONVOL
                                        contradiction
                                  · subst tstate
                                    cases TGTSTEP
                                    case step_builtin =>
                                      rename_i vargs vres' m' EVAL_ARGS EXTCALL
                                      have HVARGS : vargs = [addr] :=
                                        Clight_eval_exprlist_determ al vargs [addr]
                                          (Clight.globalenv prog) te tle m targs
                                          EVAL_ARGS TSTATE0
                                      subst vargs
                                      simp only [external_call] at EXTCALL
                                      cases EXTCALL
                                      rename_i b0 ofs0 TOPTR LOAD
                                      have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                        Option.some.inj (TOPTR.symm.trans HTO)
                                      injection HPTR with HB HOFS
                                      subst b0
                                      subst ofs0
                                      cases LOAD with
                                      | volatile_load_vol tid ev vres =>
                                          have TSYMB :
                                              (Genv.to_senv
                                                (Clight.globalenv prog).genv_genv).find_symbol
                                                  tid = some blk := by
                                            assumption
                                          have TMATCH :
                                              eventval_match
                                                (Genv.to_senv
                                                  (Clight.globalenv prog).genv_genv)
                                                ev (type_of_chunk chunk) vres := by
                                            assumption
                                          exact ⟨vres, ev, tid, Or.inr rfl,
                                            TSYMB, rfl, TMATCH⟩
                                      | volatile_load_nonvol =>
                                          have NONVOL :
                                              (Genv.to_senv
                                                (Clight.globalenv prog).genv_genv).block_is_volatile
                                                  blk = false := by
                                            assumption
                                          change Genv.block_is_volatile
                                            (Clight.globalenv prog).genv_genv blk = false at NONVOL
                                          rw [HVOL] at NONVOL
                                          contradiction
                                    case step_skip_or_continue_loop1 =>
                                      rename_i s1 s2 k' HSKIP
                                      rcases HSKIP with HSKIP | HSKIP <;>
                                        cases HSKIP
                                    case step_skip_break_switch =>
                                      rename_i k' HSKIP
                                      rcases HSKIP with HSKIP | HSKIP <;>
                                        cases HSKIP
                                rcases TARGET with
                                  ⟨vres, ev, tid, TSTATE', TSYMB, TTR, TMATCH⟩
                                have HSYMB' :
                                    (Genv.to_senv
                                      (Clight.globalenv prog).genv_genv).find_symbol
                                        (Clightdefs.ident_of_string id) = some blk := by
                                  exact HSYMB
                                have HTID : tid = Clightdefs.ident_of_string id :=
                                  (Genv.to_senv
                                    (Clight.globalenv prog).genv_genv).find_symbol_injective
                                      tid (Clightdefs.ident_of_string id) blk
                                      TSYMB HSYMB'
                                subst tid
                                subst tr_tgt
                                have TMATCHPLUS :
                                    eventval_match_plus sgenv publics ev
                                      (type_of_chunk chunk) vres :=
                                  match_envventval_match_rev sgenv
                                    (Clight.globalenv prog).genv_genv publics
                                    ev (type_of_chunk chunk) vres
                                    MGE' WFPUBLIC TMATCH
                                let currentThreads :=
                                  th' ⟨(ev0, v0), HMATCH0⟩
                                change currentThreads[0]? = _ at H
                                let nextThread :
                                    Citree.{0} (lmodE.{0} (GRAUR «Σ»))
                                      Any.t.{0} :=
                                  x <- compile_funbody
                                      (Γ := Γ) («Σ» := «Σ») (α := α)
                                      (β := β) (τ := τ)
                                      (ktr (Val.load_result chunk vres)) ;;
                                  ktr' x
                                let nextThreads :=
                                  currentThreads.set 0 nextThread
                                have HLOOK : nextThreads[0]? = some nextThread := by
                                  unfold nextThreads
                                  exact List.getElem?_set_self
                                    (Iris.Std.List.lookup_lt_Some H)
                                let st_src' : Beh.L.{0} :=
                                  x <- LModTr.interp_stateE
                                      (E := coreE.{0}) Any.t.{0}
                                      (iterV
                                        (LModTr.handle_callE (LMod.prog ms))
                                        ((0, nextThreads) :
                                          LModTr.ths_state.{0}
                                            («Σ» := GRAUR «Σ»)))
                                      (pstate, res) ;;
                                  Ret x.2
                                have HCONT :
                                    upaco4 (_sim (Clight.semantics2 prog)) r
                                      true true st_src' st_tgt' := by
                                  left
                                  rcases TSTATE' with TSTATE' | TSTATE'
                                  · rw [TSTATE']
                                    tgtstep
                                    apply paco4_unfold
                                      (_sim (Clight.semantics2 prog))
                                      (sim_mon (Clight.semantics2 prog)) r
                                    apply NEXT (Val.load_result chunk vres)
                                      nextThreads
                                    exact HLOOK
                                  · rw [TSTATE']
                                    apply NEXT (Val.load_result chunk vres)
                                      nextThreads
                                    exact HLOOK
                                let srcEvent : outinE.{0} :=
                                  outinE.obs_io "compcert::vload"
                                    (ULift.{1,0}
                                      (memory_chunk × ident × ptrofs × eventval))
                                    EventUnit.{0}
                                    (ULift.up
                                      (chunk, Clightdefs.ident_of_string id,
                                        ofs, ev))
                                    PUnit.unit
                                refine ⟨[srcEvent], st_src', ?_, ?_, HCONT⟩
                                · change steps false
                                    (x <- LModTr.interp_stateE
                                        (E := coreE.{0}) Any.t.{0}
                                        (iterV
                                          (LModTr.handle_callE (LMod.prog ms))
                                          ((0, currentThreads) :
                                            LModTr.ths_state.{0}
                                              («Σ» := GRAUR «Σ»)))
                                        (pstate, res) ;;
                                     Ret x.2)
                                    [srcEvent] st_src'
                                  rw [unfold_iterV]
                                  unfold LModTr.handle_callE
                                  dsimp only
                                  rw [H]
                                  rw [SRed.bind]
                                  rw [SRed.core]
                                  rw [SBRed.bind]
                                  rw [trigger_vis]
                                  rw [SBRed.vis]
                                  simp only [SB.sandbox, interpV_ret]
                                  rw [Red.bind]
                                  simp only [msk_real, msk_scp, msk_true,
                                    SB.msk_default, subevent_core_cris_eq, Bool.true_or, Bool.cond_true]
                                  rw [itreeS.bind_bind]
                                  have HCHOOSE_VIS :
                                      (Vis
                                        (subevent (E := coreE.{0})
                                          (F := crisE.{0} «Σ»)
                                          (ULift.{1,0}
                                            {evv : eventval × val //
                                              eventval_match_plus sgenv publics
                                                evv.1 (type_of_chunk chunk)
                                                evv.2})
                                          (coreE.Choose
                                            (ULift.{1,0}
                                              {evv : eventval × val //
                                                eventval_match_plus sgenv
                                                  publics evv.1
                                                  (type_of_chunk chunk)
                                                  evv.2})))
                                        (fun x =>
                                          Ret (E := crisE.{0} «Σ») x)) =
                                        trigger (E := coreE.{0})
                                          (F := crisE.{0} «Σ»)
                                          (ULift.{1,0}
                                            {evv : eventval × val //
                                              eventval_match_plus sgenv publics
                                                evv.1 (type_of_chunk chunk)
                                                evv.2})
                                          (coreE.Choose
                                            (ULift.{1,0}
                                              {evv : eventval × val //
                                                eventval_match_plus sgenv
                                                  publics evv.1
                                                  (type_of_chunk chunk)
                                                  evv.2})) := by
                                    rfl
                                  simp only [subevent_core_cris_eq] at HCHOOSE_VIS
                                  rw [HCHOOSE_VIS]
                                  rw [Red.core]
                                  rw [itreeS.bind_trigger]
                                  have HOBSERVE_VIS
                                      {E : itreeS.iEvent.{1,2}}
                                      {R X : Type 1}
                                      (e : E X) (k : X → itree E R) :
                                      observe (Vis e k) =
                                        itreeF.VisF e k := by
                                    unfold Vis
                                    rw [observe_go]
                                  rw [HOBSERVE_VIS]
                                  simp only [itreeV_itree]
                                  simp only [itreeS.subevent,
                                    itreeS.Subevent.subevent]
                                  unfold itreeS.inr1
                                  dsimp only
                                  unfold LModTr.interp_stateE
                                  rw [itreeS.interp_state_bind]
                                  rw [itreeS.interp_state_bind]
                                  rw [itreeS.interp_state_trigger]
                                  unfold itreeS.case_sum1
                                  dsimp only
                                  unfold LModTr.pure_state
                                  rw [itreeS.bind_bind]
                                  rw [itreeS.bind_bind]
                                  rw [itreeS.bind_bind]
                                  rw [itreeS.bind_bind]
                                  apply stepsCore.case_choose
                                    (x := ULift.up
                                      ⟨(ev, vres), TMATCHPLUS⟩)
                                  rw [itreeS.bind_ret_l]
                                  rw [itreeS.bind_tau]
                                  apply stepsCore.case_tau
                                  rw [itreeS.bind_ret_l]
                                  dsimp only
                                  rw [itreeS.interp_state_ret]
                                  rw [itreeS.bind_ret_l]
                                  dsimp only
                                  rw [itreeS.bind_ret_l]
                                  dsimp only
                                  unfold _triggerIO_c
                                  rw [itreeS.bind_bind]
                                  rw [itreeS.bind_bind]
                                  rw [itreeS.bind_ret_l]
                                  rw [itreeS.bind_ret_l]
                                  rw [SRed.bind]
                                  rw [SRed.core]
                                  rw [interpV_bind]
                                  rw [interpV_trigger]
                                  simp only [SB.handle, msk_real, msk_scp,
                                    msk_true, SB.msk_default, subevent_core_cris_eq, Bool.true_or,
                                    Bool.cond_true]
                                  simp only [itreeV_itree]
                                  rw [itreeS.bind_bind]
                                  simp only [itreeS.bind_ret_l]
                                  rw [Red.bind]
                                  unfold ModTr.trans
                                  rw [interpV_trigger]
                                  unfold ModTr.handle_crisE
                                  dsimp only
                                  simp only [itreeV_itree]
                                  rw [itreeS.bind_bind]
                                  rw [itreeS.bind_ret_r]
                                  rw [unfold_iterV]
                                  dsimp only
                                  rw [List.getElem?_set_self
                                    (Iris.Std.List.lookup_lt_Some H)]
                                  dsimp only
                                  rw [itreeS.bind_trigger]
                                  rw [HOBSERVE_VIS]
                                  have HCORE_LMOD :
                                      subevent (E := coreE.{0})
                                        (F := lmodE.{0} (GRAUR «Σ»))
                                        EventUnit.{0}
                                        (coreE.IO
                                          (O := ULift.{1,0}
                                            (memory_chunk × ident × ptrofs ×
                                              eventval))
                                          (I := EventUnit.{0})
                                          "compcert::vload"
                                          (ULift.up
                                            (chunk,
                                              Clightdefs.ident_of_string id,
                                              ofs, ev))) =
                                      (sum1.inr1
                                        (sum1.inr1
                                          (coreE.IO
                                            (O := ULift.{1,0}
                                              (memory_chunk × ident × ptrofs ×
                                                eventval))
                                            (I := EventUnit.{0})
                                            "compcert::vload"
                                            (ULift.up
                                              (chunk,
                                                Clightdefs.ident_of_string id,
                                                ofs, ev)))) :
                                        lmodE.{0} (GRAUR «Σ»)
                                          EventUnit.{0}) := by
                                    rfl
                                  rw [HCORE_LMOD]
                                  dsimp only
                                  simp only [itreeV_itree]
                                  rw [itreeS.bind_bind]
                                  simp only [itreeS.bind_ret_l]
                                  rw [itreeS.interp_state_bind]
                                  rw [itreeS.interp_state_trigger]
                                  dsimp only
                                  rw [itreeS.bind_bind]
                                  rw [itreeS.bind_bind]
                                  rw [itreeS.bind_bind]
                                  apply stepsCore.case_io
                                  rw [itreeS.bind_ret_l]
                                  rw [itreeS.bind_tau]
                                  apply stepsCore.case_tau
                                  rw [itreeS.bind_ret_l]
                                  dsimp only
                                  rw [List.set_set]
                                  unfold st_src' nextThreads nextThread
                                    compile_funbody
                                  unfold LModTr.interp_stateE
                                  unfold LModTr.handle_callE
                                  unfold ModTr.trans
                                  unfold SB.sandbox
                                  unfold ModTr.handle_crisE
                                  unfold itreeS.case_sum1
                                  unfold LModTr.pure_state
                                  dsimp only
                                  exact stepsCore.case_nil _
                                · apply List.Forall₂.cons
                                  · apply match_envvent.match_vload
                                    exact Simulation.evval_rel_refl null_map ev
                                  · exact List.Forall₂.nil
      | cons vrest vl =>
          removeUB
          all_goals
            rename_i hargs
            simp only [List.cons.injEq, reduceCtorEq, _root_.and_false] at hargs

@[rocq_alias step_vstore]
theorem step_vstore
    (prog : Clight.program) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → Clight.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem) (tstate : Clight.state)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (k : Clight.cont)
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms)
        (fid MemName.get_valid_ptr) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp val (block × ptrofs))
                    MemI.get_valid_ptr i))))))
    (SFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.store) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (memory_chunk × val × val) Unit)
                    MemI.store i))))))
    (sgenv : GEnv.t.{0}) (publics : List String)
    (tf : Clight.function) (te : Clight.env) (tle : Clight.temp_env)
    (oid : Option ident) (chunk : memory_chunk) (vl : List val)
    (MGE : match_genv sgenv (Clight.globalenv prog))
    (WFPUBLIC : List.map Clightdefs.ident_of_string publics =
      (Clight.globalenv prog).genv_genv.genv_public)
    (TSTATE :
      ∃ targs,
        ∃ tres cconv,
          tstate = Callstate
              (Ctypes.fundef.External (EF_vstore chunk) targs tres cconv)
              vl (Kcall oid tf te tle k) m ∨
            ∃ al,
              tstate = State tf
                  (Sbuiltin oid (EF_vstore chunk) targs al)
                  k te tle m ∧
                eval_exprlist (Clight.globalenv prog) te tle m al targs vl)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ)
          (r0 <- _extcall_c sgenv publics (EF_vstore chunk) vl ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ retv m' thl,
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (ktr retv) ;;
         ktr' x) →
      paco4 (_sim (Clight.semantics2 prog)) r true true
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (PartialMap.insert pstate MemI.v_mem
              (some (((m' : mem)↑) : Any.t.{0})), res) ;;
         Ret x.2)
        (State tf Sskip k te (set_opttemp oid retv tle) m')) :
    paco4 (_sim (Clight.semantics2 prog)) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  rename_i instSub instInv instCris
  have take_false_bind {A : Type 1}
      (ktrFalse : EventProp.{0} False → itree (crisE.{0} «Σ») A) :
      (h <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
          (EventProp.{0} False) (coreE.Take (EventProp.{0} False)) ;;
        ktrFalse h) =
        CRIS.impossibleU (E := crisE.{0} «Σ») (A := A) := by
    unfold CRIS.impossibleU
    apply congrArg
    funext h
    exact False.elim h.down.down
  unfold _extcall_c at THMATCH
  cases vl with
  | nil =>
      removeUB
  | cons addr vl =>
      cases vl with
      | nil =>
          removeUB
          all_goals
            rename_i hargs
            simp only [List.cons.injEq, reduceCtorEq, _root_.and_false] at hargs
      | cons v vl =>
          cases vl with
          | nil =>
              simp only at THMATCH
              rw [itreeS.bind_bind] at THMATCH
              use_lemma (step_get_valid_ptr (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) res)
              rename_i blk ofs HTO HPERM
              simp only at H
              unfold CRIS.unwrapU at H
              cases hgenv : sgenv[Nat.pred (Pos.toNat blk)]? with
              | none =>
                  rw [hgenv] at H
                  normalize
                  rw [take_false_bind] at H
                  apply SimLEM.kill_by_ub
                    (L := Clight.semantics2 prog) (TH := H)
              | some pair =>
                  rw [hgenv] at H
                  normalize
                  rcases pair with ⟨gsym, gdAny⟩
                  cases hgd : Any.downcast
                      (T := globdef Clight.fundef Ctypes.type) gdAny with
                  | none =>
                      rw [hgd] at H
                      normalize
                      rw [take_false_bind] at H
                      apply SimLEM.kill_by_ub
                        (L := Clight.semantics2 prog) (TH := H)
                  | some gd =>
                      rw [hgd] at H
                      normalize
                      have HUP :
                          (((gd : globdef Clight.fundef Ctypes.type)↑) :
                              Any.t.{0}) = gdAny :=
                        Any.downcast_upcast gd gdAny hgd
                      have hgenv' : sgenv[Nat.pred (Pos.toNat blk)]? =
                          some (gsym,
                            (((gd : globdef Clight.fundef Ctypes.type)↑) :
                              Any.t.{0})) := by
                        rw [HUP]
                        exact hgenv
                      rcases MGE with ⟨WFSK, MSYM, ELEM, MSYMREV⟩
                      have hfind :=
                        ELEM gsym (Nat.pred (Pos.toNat blk)) gd hgenv'
                      have HBLK :
                          Pos.of_succ_nat (Nat.pred (Pos.toNat blk)) = blk := by
                        apply Pos.Pos_toNat_inj
                        unfold Pos.of_succ_nat
                        have HTO' :
                            ∀ n : Nat, (Pos.ofNat n).toNat = n + 1 := by
                          intro n
                          induction n with
                          | zero => rfl
                          | succ n IH =>
                              simp only [Pos.ofNat, Pos.succ_toNat, IH]
                        rw [HTO']
                        exact Nat.succ_pred_eq_of_pos
                          (Pos.Pos_toNat_pos blk)
                      rw [HBLK] at hfind
                      cases gd with
                      | Gfun fd =>
                          have HVOL :
                              Genv.block_is_volatile
                                  (Clight.globalenv prog).genv_genv blk =
                                false := by
                            unfold Genv.block_is_volatile Genv.find_var_info
                            rw [hfind]
                          simp only [Bool.false_eq_true, ite_false] at H
                          rw [itreeS.bind_bind] at H
                          use_lemma (step_store (Γ := Γ) («Σ» := «Σ»)
                            (α := α) (β := β) (τ := τ) res)
                          rename_i m' HSTORE
                          rw [itreeS.bind_ret_l] at H
                          rcases TSTATE with
                            ⟨targs, tres, cconv,
                              TSTATE | ⟨al, TSTATE, TSTATE0⟩⟩
                          · subst tstate
                            pfold
                            apply _sim._sim_intro
                            apply sim_def.sim_noevent_tgt
                            · intro tr st_tgt' TGTSTEP
                              cases TGTSTEP
                              rename_i vres' m'' EXTCALL
                              simp only [external_call] at EXTCALL
                              cases EXTCALL
                              rename_i b0 ofs0 TOPTR STORE
                              have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                Option.some.inj (TOPTR.symm.trans HTO)
                              injection HPTR with HB HOFS
                              subst b0
                              subst ofs0
                              cases STORE with
                              | volatile_store_vol id ev value =>
                                  have VOLATILE :
                                      (Genv.to_senv
                                        (Clight.semantics2 prog).globalenv.genv_genv).block_is_volatile
                                          blk = true := by
                                    assumption
                                  change Genv.block_is_volatile
                                    (Clight.globalenv prog).genv_genv blk =
                                      true at VOLATILE
                                  rw [HVOL] at VOLATILE
                                  contradiction
                              | volatile_store_nonvol =>
                                  rfl
                            · refine ⟨E0,
                                Returnstate Vundef (Kcall oid tf te tle k)
                                  m', ?_⟩
                              apply Clight.step_external_function
                              simp only [external_call]
                              apply volatile_store_sem_intro
                                  (b := blk) (ofs := ofs) (addr := addr)
                                  (v := v)
                              · exact HTO
                              · apply volatile_store_nonvol
                                · change Genv.block_is_volatile
                                    (Clight.globalenv prog).genv_genv blk =
                                      false
                                  exact HVOL
                                · unfold Mem.storev at HSTORE
                                  simpa only [Mem.to_ptr] using HSTORE
                            · intro st_tgt' TGTSTEP
                              cases TGTSTEP
                              rename_i vres' m'' EXTCALL
                              simp only [external_call] at EXTCALL
                              cases EXTCALL
                              rename_i b0 ofs0 TOPTR STORE
                              have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                Option.some.inj (TOPTR.symm.trans HTO)
                              injection HPTR with HB HOFS
                              subst b0
                              subst ofs0
                              cases STORE
                              rename_i NONVOL HSTORE'
                              have HMEM :
                                  Mem.store chunk m blk
                                      (Ptrofs.unsigned ofs) v = some m' := by
                                unfold Mem.storev at HSTORE
                                simpa only [Mem.to_ptr] using HSTORE
                              have HM : m'' = m' :=
                                Option.some.inj (HSTORE'.symm.trans HMEM)
                              subst m''
                              tgtstep
                              apply paco4_unfold
                                (_sim (Clight.semantics2 prog))
                                (sim_mon (Clight.semantics2 prog)) r
                              exact NEXT Vundef m' th H
                          · subst tstate
                            pfold
                            apply _sim._sim_intro
                            apply sim_def.sim_noevent_tgt
                            · intro tr st_tgt' TGTSTEP
                              cases TGTSTEP <;> try rfl
                              rename_i vargs vres' m'' EVAL_ARGS EXTCALL
                              have HVARGS : vargs = [addr, v] :=
                                Clight_eval_exprlist_determ al vargs
                                  [addr, v] (Clight.globalenv prog) te tle m
                                  targs EVAL_ARGS TSTATE0
                              subst vargs
                              simp only [external_call] at EXTCALL
                              cases EXTCALL
                              rename_i b0 ofs0 TOPTR STORE
                              have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                Option.some.inj (TOPTR.symm.trans HTO)
                              injection HPTR with HB HOFS
                              subst b0
                              subst ofs0
                              cases STORE with
                              | volatile_store_vol id ev value =>
                                  have VOLATILE :
                                      (Genv.to_senv
                                        (Clight.semantics2 prog).globalenv.genv_genv).block_is_volatile
                                          blk = true := by
                                    assumption
                                  change Genv.block_is_volatile
                                    (Clight.globalenv prog).genv_genv blk =
                                      true at VOLATILE
                                  rw [HVOL] at VOLATILE
                                  contradiction
                              | volatile_store_nonvol =>
                                  rfl
                            · refine ⟨E0,
                                State tf Sskip k te
                                  (set_opttemp oid Vundef tle) m', ?_⟩
                              apply Clight.step_builtin
                              · exact TSTATE0
                              · simp only [external_call]
                                apply volatile_store_sem_intro
                                    (b := blk) (ofs := ofs) (addr := addr)
                                    (v := v)
                                · exact HTO
                                · apply volatile_store_nonvol
                                  · change Genv.block_is_volatile
                                      (Clight.globalenv prog).genv_genv blk =
                                        false
                                    exact HVOL
                                  · unfold Mem.storev at HSTORE
                                    simpa only [Mem.to_ptr] using HSTORE
                            · intro st_tgt' TGTSTEP
                              cases TGTSTEP
                              case step_builtin =>
                                rename_i vargs vres' m'' EVAL_ARGS EXTCALL
                                have HVARGS : vargs = [addr, v] :=
                                  Clight_eval_exprlist_determ al vargs
                                    [addr, v] (Clight.globalenv prog) te tle m
                                    targs EVAL_ARGS TSTATE0
                                subst vargs
                                simp only [external_call] at EXTCALL
                                cases EXTCALL
                                rename_i b0 ofs0 TOPTR STORE
                                have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                  Option.some.inj (TOPTR.symm.trans HTO)
                                injection HPTR with HB HOFS
                                subst b0
                                subst ofs0
                                cases STORE
                                rename_i NONVOL HSTORE'
                                have HMEM :
                                    Mem.store chunk m blk
                                        (Ptrofs.unsigned ofs) v = some m' := by
                                  unfold Mem.storev at HSTORE
                                  simpa only [Mem.to_ptr] using HSTORE
                                have HM : m'' = m' :=
                                  Option.some.inj
                                    (HSTORE'.symm.trans HMEM)
                                subst m''
                                apply paco4_unfold
                                  (_sim (Clight.semantics2 prog))
                                  (sim_mon (Clight.semantics2 prog)) r
                                exact NEXT Vundef m' th H
                              case step_skip_or_continue_loop1 =>
                                rename_i s1 s2 k' HSKIP
                                rcases HSKIP with HSKIP | HSKIP <;>
                                  cases HSKIP
                              case step_skip_break_switch =>
                                rename_i k' HSKIP
                                rcases HSKIP with HSKIP | HSKIP <;>
                                  cases HSKIP
                      | Gvar gv =>
                          cases hvol : gv.gvar_volatile with
                          | false =>
                              have HVOL :
                                  Genv.block_is_volatile
                                      (Clight.globalenv prog).genv_genv blk =
                                    false := by
                                unfold Genv.block_is_volatile
                                  Genv.find_var_info
                                rw [hfind]
                                exact hvol
                              simp only [hvol, Bool.false_eq_true, ite_false]
                                at H
                              rw [itreeS.bind_bind] at H
                              use_lemma (step_store (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ) res)
                              rename_i m' HSTORE
                              rw [itreeS.bind_ret_l] at H
                              rcases TSTATE with
                                ⟨targs, tres, cconv,
                                  TSTATE | ⟨al, TSTATE, TSTATE0⟩⟩
                              · subst tstate
                                pfold
                                apply _sim._sim_intro
                                apply sim_def.sim_noevent_tgt
                                · intro tr st_tgt' TGTSTEP
                                  cases TGTSTEP
                                  rename_i vres' m'' EXTCALL
                                  simp only [external_call] at EXTCALL
                                  cases EXTCALL
                                  rename_i b0 ofs0 TOPTR STORE
                                  have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                    Option.some.inj (TOPTR.symm.trans HTO)
                                  injection HPTR with HB HOFS
                                  subst b0
                                  subst ofs0
                                  cases STORE with
                                  | volatile_store_vol id ev value =>
                                      have VOLATILE :
                                          (Genv.to_senv
                                            (Clight.semantics2 prog).globalenv.genv_genv).block_is_volatile
                                              blk = true := by
                                        assumption
                                      change Genv.block_is_volatile
                                        (Clight.globalenv prog).genv_genv blk =
                                          true at VOLATILE
                                      rw [HVOL] at VOLATILE
                                      contradiction
                                  | volatile_store_nonvol =>
                                      rfl
                                · refine ⟨E0,
                                    Returnstate Vundef
                                      (Kcall oid tf te tle k) m', ?_⟩
                                  apply Clight.step_external_function
                                  simp only [external_call]
                                  apply volatile_store_sem_intro
                                      (b := blk) (ofs := ofs) (addr := addr)
                                      (v := v)
                                  · exact HTO
                                  · apply volatile_store_nonvol
                                    · change Genv.block_is_volatile
                                        (Clight.globalenv prog).genv_genv blk =
                                          false
                                      exact HVOL
                                    · unfold Mem.storev at HSTORE
                                      simpa only [Mem.to_ptr] using HSTORE
                                · intro st_tgt' TGTSTEP
                                  cases TGTSTEP
                                  rename_i vres' m'' EXTCALL
                                  simp only [external_call] at EXTCALL
                                  cases EXTCALL
                                  rename_i b0 ofs0 TOPTR STORE
                                  have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                    Option.some.inj (TOPTR.symm.trans HTO)
                                  injection HPTR with HB HOFS
                                  subst b0
                                  subst ofs0
                                  cases STORE
                                  rename_i NONVOL HSTORE'
                                  have HMEM :
                                      Mem.store chunk m blk
                                          (Ptrofs.unsigned ofs) v =
                                        some m' := by
                                    unfold Mem.storev at HSTORE
                                    simpa only [Mem.to_ptr] using HSTORE
                                  have HM : m'' = m' :=
                                    Option.some.inj
                                      (HSTORE'.symm.trans HMEM)
                                  subst m''
                                  tgtstep
                                  apply paco4_unfold
                                    (_sim (Clight.semantics2 prog))
                                    (sim_mon (Clight.semantics2 prog)) r
                                  exact NEXT Vundef m' th H
                              · subst tstate
                                pfold
                                apply _sim._sim_intro
                                apply sim_def.sim_noevent_tgt
                                · intro tr st_tgt' TGTSTEP
                                  cases TGTSTEP <;> try rfl
                                  rename_i vargs vres' m'' EVAL_ARGS EXTCALL
                                  have HVARGS : vargs = [addr, v] :=
                                    Clight_eval_exprlist_determ al vargs
                                      [addr, v] (Clight.globalenv prog) te
                                      tle m targs EVAL_ARGS TSTATE0
                                  subst vargs
                                  simp only [external_call] at EXTCALL
                                  cases EXTCALL
                                  rename_i b0 ofs0 TOPTR STORE
                                  have HPTR : Vptr b0 ofs0 = Vptr blk ofs :=
                                    Option.some.inj (TOPTR.symm.trans HTO)
                                  injection HPTR with HB HOFS
                                  subst b0
                                  subst ofs0
                                  cases STORE with
                                  | volatile_store_vol id ev value =>
                                      have VOLATILE :
                                          (Genv.to_senv
                                            (Clight.semantics2 prog).globalenv.genv_genv).block_is_volatile
                                              blk = true := by
                                        assumption
                                      change Genv.block_is_volatile
                                        (Clight.globalenv prog).genv_genv blk =
                                          true at VOLATILE
                                      rw [HVOL] at VOLATILE
                                      contradiction
                                  | volatile_store_nonvol =>
                                      rfl
                                · refine ⟨E0,
                                    State tf Sskip k te
                                      (set_opttemp oid Vundef tle) m', ?_⟩
                                  apply Clight.step_builtin
                                  · exact TSTATE0
                                  · simp only [external_call]
                                    apply volatile_store_sem_intro
                                        (b := blk) (ofs := ofs)
                                        (addr := addr) (v := v)
                                    · exact HTO
                                    · apply volatile_store_nonvol
                                      · change Genv.block_is_volatile
                                          (Clight.globalenv prog).genv_genv
                                            blk = false
                                        exact HVOL
                                      · unfold Mem.storev at HSTORE
                                        simpa only [Mem.to_ptr] using HSTORE
                                · intro st_tgt' TGTSTEP
                                  cases TGTSTEP
                                  case step_builtin =>
                                    rename_i vargs vres' m'' EVAL_ARGS
                                      EXTCALL
                                    have HVARGS : vargs = [addr, v] :=
                                      Clight_eval_exprlist_determ al vargs
                                        [addr, v] (Clight.globalenv prog) te
                                        tle m targs EVAL_ARGS TSTATE0
                                    subst vargs
                                    simp only [external_call] at EXTCALL
                                    cases EXTCALL
                                    rename_i b0 ofs0 TOPTR STORE
                                    have HPTR :
                                        Vptr b0 ofs0 = Vptr blk ofs :=
                                      Option.some.inj (TOPTR.symm.trans HTO)
                                    injection HPTR with HB HOFS
                                    subst b0
                                    subst ofs0
                                    cases STORE
                                    rename_i NONVOL HSTORE'
                                    have HMEM :
                                        Mem.store chunk m blk
                                            (Ptrofs.unsigned ofs) v =
                                          some m' := by
                                      unfold Mem.storev at HSTORE
                                      simpa only [Mem.to_ptr] using HSTORE
                                    have HM : m'' = m' :=
                                      Option.some.inj
                                        (HSTORE'.symm.trans HMEM)
                                    subst m''
                                    apply paco4_unfold
                                      (_sim (Clight.semantics2 prog))
                                      (sim_mon (Clight.semantics2 prog)) r
                                    exact NEXT Vundef m' th H
                                  case step_skip_or_continue_loop1 =>
                                    rename_i s1 s2 k' HSKIP
                                    rcases HSKIP with HSKIP | HSKIP <;>
                                      cases HSKIP
                                  case step_skip_break_switch =>
                                    rename_i k' HSKIP
                                    rcases HSKIP with HSKIP | HSKIP <;>
                                      cases HSKIP
                          | true =>
                              have HVOL :
                                  Genv.block_is_volatile
                                      (Clight.globalenv prog).genv_genv blk =
                                    true := by
                                unfold Genv.block_is_volatile
                                  Genv.find_var_info
                                rw [hfind]
                                exact hvol
                              simp only [hvol, ite_true] at H
                              cases hid : (CEnv.load_genvenv sgenv).blk2id
                                  (Nat.pred (Pos.toNat blk)) with
                              | none =>
                                  rw [hid] at H
                                  normalize
                                  rw [take_false_bind] at H
                                  apply SimLEM.kill_by_ub
                                    (L := Clight.semantics2 prog) (TH := H)
                              | some id =>
                                  rw [hid] at H
                                  normalize
                                  removeUB
                                  unfold ChooseORStuck at H
                                  unfold CRIS.assume at H
                                  unfold_wrappers
                                  normalize
                                  apply SimLEM.get_take
                                    (Γ := Γ) («Σ» := «Σ») (α := α)
                                    (β := β) (τ := τ)
                                    (L := Clight.semantics2 prog)
                                    (P := ∃ ev : eventval,
                                      eventval_match_plus sgenv publics ev
                                        (type_of_chunk chunk)
                                        (Val.load_result chunk v))
                                    (Y := Any.t.{0}) (r := r) (scopes := [])
                                    (thl := th) (tstate := tstate)
                                    (prog := LMod.prog ms) (b := b)
                                    (b' := true) (st := (pstate, res))
                                    (ktr := fun _ =>
                                      chosen <- trigger (E := coreE.{0})
                                        (F := crisE.{0} «Σ»)
                                        (ULift.{1,0}
                                          {ev : eventval //
                                            eventval_match_plus sgenv
                                              publics ev
                                              (type_of_chunk chunk)
                                              (Val.load_result chunk v)})
                                        (coreE.Choose
                                          (ULift.{1,0}
                                            {ev : eventval //
                                              eventval_match_plus sgenv
                                                publics ev
                                                (type_of_chunk chunk)
                                                (Val.load_result chunk v)})) ;;
                                      ev <- Ret (E := crisE.{0} «Σ»)
                                        chosen.down.val ;;
                                      r0 <-
                                        (_triggerIO_c (eff := crisE.{0} «Σ»)
                                            "compcert::vstore"
                                            (chunk,
                                              Clightdefs.ident_of_string id,
                                              ofs, ev) ;;;
                                          Ret Vundef) ;;
                                      ktr r0)
                                    (ktr' := ktr') (TH := H)
                                  intro th' HEX H
                                  have HCENV :=
                                    CEnv.load_genvenv_wf sgenv WFSK
                                  have HID :
                                      (CEnv.load_genvenv sgenv).id2blk id =
                                        some (Nat.pred (Pos.toNat blk)) :=
                                    (HCENV id
                                      (Nat.pred (Pos.toNat blk))).mpr hid
                                  have HSYMB :=
                                    MSYM id (Nat.pred (Pos.toNat blk)) HID
                                  rw [HBLK] at HSYMB
                                  rcases HEX with ⟨ev0, HMATCH0⟩
                                  have MGE' :
                                      match_genv sgenv
                                        (Clight.globalenv prog).genv_genv :=
                                    ⟨WFSK, MSYM, ELEM, MSYMREV⟩
                                  have HMATCHT :
                                      eventval_match
                                        (Genv.to_senv
                                          (Clight.globalenv prog).genv_genv)
                                        ev0 (type_of_chunk chunk)
                                        (Val.load_result chunk v) :=
                                    match_envventval_match sgenv
                                      (Clight.globalenv prog).genv_genv
                                      publics ev0 (type_of_chunk chunk)
                                      (Val.load_result chunk v) MGE'
                                      WFPUBLIC HMATCH0
                                  pfold
                                  apply _sim._sim_intro
                                  apply sim_def.sim_vis
                                  · rcases TSTATE with
                                      ⟨targs, tres, cconv,
                                        TSTATE |
                                          ⟨al, TSTATE, TSTATE0⟩⟩
                                    · subst tstate
                                      refine ⟨[Event_vstore chunk
                                          (Clightdefs.ident_of_string id)
                                          ofs ev0],
                                        Returnstate Vundef
                                          (Kcall oid tf te tle k) m, ?_⟩
                                      apply Clight.step_external_function
                                      simp only [external_call]
                                      apply volatile_store_sem_intro
                                          (b := blk) (ofs := ofs)
                                          (addr := addr) (v := v)
                                      · exact HTO
                                      · apply volatile_store_vol
                                            (id :=
                                              Clightdefs.ident_of_string id)
                                            (ev := ev0)
                                        · exact HPERM
                                        · change Genv.block_is_volatile
                                            (Clight.globalenv prog).genv_genv
                                              blk = true
                                          exact HVOL
                                        · change Genv.find_symbol
                                            (Clight.globalenv prog).genv_genv
                                              (Clightdefs.ident_of_string id) =
                                                some blk
                                          exact HSYMB
                                        · exact HMATCHT
                                    · subst tstate
                                      refine ⟨[Event_vstore chunk
                                          (Clightdefs.ident_of_string id)
                                          ofs ev0],
                                        State tf Sskip k te
                                          (set_opttemp oid Vundef tle) m, ?_⟩
                                      apply Clight.step_builtin
                                      · exact TSTATE0
                                      · simp only [external_call]
                                        apply volatile_store_sem_intro
                                            (b := blk) (ofs := ofs)
                                            (addr := addr) (v := v)
                                        · exact HTO
                                        · apply volatile_store_vol
                                              (id :=
                                                Clightdefs.ident_of_string id)
                                              (ev := ev0)
                                          · exact HPERM
                                          · change
                                              Genv.block_is_volatile
                                                (Clight.globalenv prog).genv_genv
                                                  blk = true
                                            exact HVOL
                                          · change Genv.find_symbol
                                              (Clight.globalenv prog).genv_genv
                                                (Clightdefs.ident_of_string id) =
                                                  some blk
                                            exact HSYMB
                                          · exact HMATCHT
                                  · intro tr_tgt st_tgt' TGTSTEP
                                    left
                                    have TARGET :
                                        ∃ ev tid,
                                          (st_tgt' =
                                              Returnstate Vundef
                                                (Kcall oid tf te tle k) m ∨
                                            st_tgt' =
                                              State tf Sskip k te
                                                (set_opttemp oid Vundef tle)
                                                m) ∧
                                          (Genv.to_senv
                                              (Clight.globalenv prog).genv_genv).find_symbol
                                                tid = some blk ∧
                                          tr_tgt =
                                            [Event_vstore chunk tid ofs ev] ∧
                                          eventval_match
                                            (Genv.to_senv
                                              (Clight.globalenv prog).genv_genv)
                                            ev (type_of_chunk chunk)
                                              (Val.load_result chunk v) := by
                                      rcases TSTATE with
                                        ⟨targs, tres, cconv,
                                          TSTATE |
                                            ⟨al, TSTATE, TSTATE0⟩⟩
                                      · subst tstate
                                        cases TGTSTEP
                                        rename_i vres' m' EXTCALL
                                        simp only [external_call] at EXTCALL
                                        cases EXTCALL
                                        rename_i b0 ofs0 TOPTR STORE
                                        have HPTR :
                                            Vptr b0 ofs0 = Vptr blk ofs :=
                                          Option.some.inj
                                            (TOPTR.symm.trans HTO)
                                        injection HPTR with HB HOFS
                                        subst b0
                                        subst ofs0
                                        cases STORE with
                                        | volatile_store_vol tid ev value =>
                                            have TSYMB :
                                                (Genv.to_senv
                                                  (Clight.globalenv
                                                    prog).genv_genv).find_symbol
                                                    tid = some blk := by
                                              assumption
                                            have TMATCH :
                                                eventval_match
                                                  (Genv.to_senv
                                                    (Clight.globalenv
                                                      prog).genv_genv)
                                                  ev (type_of_chunk chunk)
                                                    (Val.load_result chunk v) := by
                                              assumption
                                            exact ⟨ev, tid, Or.inl rfl,
                                              TSYMB, rfl, TMATCH⟩
                                        | volatile_store_nonvol =>
                                            have NONVOL :
                                                (Genv.to_senv
                                                  (Clight.globalenv
                                                    prog).genv_genv).block_is_volatile
                                                    blk = false := by
                                              assumption
                                            change Genv.block_is_volatile
                                              (Clight.globalenv prog).genv_genv
                                                blk = false at NONVOL
                                            rw [HVOL] at NONVOL
                                            contradiction
                                      · subst tstate
                                        cases TGTSTEP
                                        case step_builtin =>
                                          rename_i vargs vres' m'
                                            EVAL_ARGS EXTCALL
                                          have HVARGS :
                                              vargs = [addr, v] :=
                                            Clight_eval_exprlist_determ al
                                              vargs [addr, v]
                                              (Clight.globalenv prog) te tle m
                                              targs EVAL_ARGS TSTATE0
                                          subst vargs
                                          simp only [external_call] at EXTCALL
                                          cases EXTCALL
                                          rename_i b0 ofs0 TOPTR STORE
                                          have HPTR :
                                              Vptr b0 ofs0 = Vptr blk ofs :=
                                            Option.some.inj
                                              (TOPTR.symm.trans HTO)
                                          injection HPTR with HB HOFS
                                          subst b0
                                          subst ofs0
                                          cases STORE with
                                          | volatile_store_vol tid ev value =>
                                              have TSYMB :
                                                  (Genv.to_senv
                                                    (Clight.globalenv
                                                      prog).genv_genv).find_symbol
                                                      tid = some blk := by
                                                assumption
                                              have TMATCH :
                                                  eventval_match
                                                    (Genv.to_senv
                                                      (Clight.globalenv
                                                        prog).genv_genv)
                                                    ev (type_of_chunk chunk)
                                                      (Val.load_result
                                                        chunk v) := by
                                                assumption
                                              exact ⟨ev, tid, Or.inr rfl,
                                                TSYMB, rfl, TMATCH⟩
                                          | volatile_store_nonvol =>
                                              have NONVOL :
                                                  (Genv.to_senv
                                                    (Clight.globalenv
                                                      prog).genv_genv).block_is_volatile
                                                      blk = false := by
                                                assumption
                                              change Genv.block_is_volatile
                                                (Clight.globalenv
                                                  prog).genv_genv blk = false
                                                  at NONVOL
                                              rw [HVOL] at NONVOL
                                              contradiction
                                        case step_skip_or_continue_loop1 =>
                                          rename_i s1 s2 k' HSKIP
                                          rcases HSKIP with HSKIP | HSKIP <;>
                                            cases HSKIP
                                        case step_skip_break_switch =>
                                          rename_i k' HSKIP
                                          rcases HSKIP with HSKIP | HSKIP <;>
                                            cases HSKIP
                                    rcases TARGET with
                                      ⟨ev, tid, TSTATE', TSYMB, TTR,
                                        TMATCH⟩
                                    have HSYMB' :
                                        (Genv.to_senv
                                          (Clight.globalenv prog).genv_genv).find_symbol
                                            (Clightdefs.ident_of_string id) =
                                              some blk := by
                                      exact HSYMB
                                    have HTID :
                                        tid = Clightdefs.ident_of_string id :=
                                      (Genv.to_senv
                                        (Clight.globalenv prog).genv_genv).find_symbol_injective
                                          tid
                                          (Clightdefs.ident_of_string id) blk
                                          TSYMB HSYMB'
                                    subst tid
                                    subst tr_tgt
                                    have TMATCHPLUS :
                                        eventval_match_plus sgenv publics ev
                                          (type_of_chunk chunk)
                                          (Val.load_result chunk v) :=
                                      match_envventval_match_rev sgenv
                                        (Clight.globalenv prog).genv_genv
                                        publics ev (type_of_chunk chunk)
                                        (Val.load_result chunk v) MGE'
                                        WFPUBLIC TMATCH
                                    let currentThreads :=
                                      th' ⟨ev0, HMATCH0⟩
                                    change currentThreads[0]? = _ at H
                                    let nextThread :
                                        Citree.{0}
                                          (lmodE.{0} (GRAUR «Σ»))
                                          Any.t.{0} :=
                                      x <- compile_funbody
                                          (Γ := Γ) («Σ» := «Σ»)
                                          (α := α) (β := β) (τ := τ)
                                          (ktr Vundef) ;;
                                      ktr' x
                                    let nextThreads :=
                                      currentThreads.set 0 nextThread
                                    have HLOOK :
                                        nextThreads[0]? = some nextThread := by
                                      unfold nextThreads
                                      exact List.getElem?_set_self
                                        (Iris.Std.List.lookup_lt_Some H)
                                    let st_src' : Beh.L.{0} :=
                                      x <- LModTr.interp_stateE
                                          (E := coreE.{0}) Any.t.{0}
                                          (iterV
                                            (LModTr.handle_callE
                                              (LMod.prog ms))
                                            ((0, nextThreads) :
                                              LModTr.ths_state.{0}
                                                («Σ» := GRAUR «Σ»)))
                                          (PartialMap.insert pstate
                                            MemI.v_mem
                                            (some (((m : mem)↑) :
                                              Any.t.{0})), res) ;;
                                      Ret x.2
                                    have HCONT :
                                        upaco4
                                          (_sim
                                            (Clight.semantics2 prog)) r
                                          true true st_src' st_tgt' := by
                                      left
                                      rcases TSTATE' with
                                        TSTATE' | TSTATE'
                                      · rw [TSTATE']
                                        tgtstep
                                        apply paco4_unfold
                                          (_sim (Clight.semantics2 prog))
                                          (sim_mon
                                            (Clight.semantics2 prog)) r
                                        apply NEXT Vundef m nextThreads
                                        exact HLOOK
                                      · rw [TSTATE']
                                        apply NEXT Vundef m nextThreads
                                        exact HLOOK
                                    let srcEvent : outinE.{0} :=
                                      outinE.obs_io "compcert::vstore"
                                        (ULift.{1,0}
                                          (memory_chunk × ident × ptrofs ×
                                            eventval))
                                        EventUnit.{0}
                                        (ULift.up
                                          (chunk,
                                            Clightdefs.ident_of_string id,
                                            ofs, ev))
                                        PUnit.unit
                                    refine ⟨[srcEvent], st_src', ?_, ?_,
                                      HCONT⟩
                                    · change steps false
                                        (x <- LModTr.interp_stateE
                                            (E := coreE.{0}) Any.t.{0}
                                            (iterV
                                              (LModTr.handle_callE
                                                (LMod.prog ms))
                                              ((0, currentThreads) :
                                                LModTr.ths_state.{0}
                                                  («Σ» := GRAUR «Σ»)))
                                            (pstate, res) ;;
                                         Ret x.2)
                                        [srcEvent] st_src'
                                      rw [unfold_iterV]
                                      unfold LModTr.handle_callE
                                      dsimp only
                                      rw [H]
                                      rw [SRed.bind]
                                      rw [SRed.core]
                                      rw [SBRed.bind]
                                      rw [trigger_vis]
                                      rw [SBRed.vis]
                                      simp only [SB.sandbox, interpV_ret]
                                      rw [Red.bind]
                                      simp only [msk_real, msk_scp,
                                        msk_true, SB.msk_default, subevent_core_cris_eq, Bool.true_or, Bool.cond_true]
                                      rw [itreeS.bind_bind]
                                      have HCHOOSE_VIS :
                                          (Vis
                                            (subevent (E := coreE.{0})
                                              (F := crisE.{0} «Σ»)
                                              (ULift.{1,0}
                                                {ev : eventval //
                                                  eventval_match_plus sgenv
                                                    publics ev
                                                    (type_of_chunk chunk)
                                                    (Val.load_result
                                                      chunk v)})
                                              (coreE.Choose
                                                (ULift.{1,0}
                                                  {ev : eventval //
                                                    eventval_match_plus sgenv
                                                      publics ev
                                                      (type_of_chunk chunk)
                                                      (Val.load_result
                                                        chunk v)})))
                                            (fun x =>
                                              Ret (E := crisE.{0} «Σ»)
                                                x)) =
                                          trigger (E := coreE.{0})
                                            (F := crisE.{0} «Σ»)
                                            (ULift.{1,0}
                                              {ev : eventval //
                                                eventval_match_plus sgenv
                                                  publics ev
                                                  (type_of_chunk chunk)
                                                  (Val.load_result chunk v)})
                                            (coreE.Choose
                                              (ULift.{1,0}
                                                {ev : eventval //
                                                  eventval_match_plus sgenv
                                                    publics ev
                                                    (type_of_chunk chunk)
                                                    (Val.load_result
                                                      chunk v)})) := by
                                        rfl
                                      simp only [subevent_core_cris_eq] at HCHOOSE_VIS
                                      rw [HCHOOSE_VIS]
                                      rw [Red.core]
                                      rw [itreeS.bind_trigger]
                                      have HOBSERVE_VIS
                                          {E : itreeS.iEvent.{1,2}}
                                          {R X : Type 1}
                                          (e : E X)
                                          (k : X → itree E R) :
                                          observe (Vis e k) =
                                            itreeF.VisF e k := by
                                        unfold Vis
                                        rw [observe_go]
                                      rw [HOBSERVE_VIS]
                                      simp only [itreeV_itree]
                                      simp only [itreeS.subevent,
                                        itreeS.Subevent.subevent]
                                      unfold itreeS.inr1
                                      dsimp only
                                      unfold LModTr.interp_stateE
                                      rw [itreeS.interp_state_bind]
                                      rw [itreeS.interp_state_bind]
                                      rw [itreeS.interp_state_trigger]
                                      unfold itreeS.case_sum1
                                      dsimp only
                                      unfold LModTr.pure_state
                                      rw [itreeS.bind_bind]
                                      rw [itreeS.bind_bind]
                                      rw [itreeS.bind_bind]
                                      rw [itreeS.bind_bind]
                                      apply stepsCore.case_choose
                                        (x := ULift.up ⟨ev, TMATCHPLUS⟩)
                                      rw [itreeS.bind_ret_l]
                                      rw [itreeS.bind_tau]
                                      apply stepsCore.case_tau
                                      rw [itreeS.bind_ret_l]
                                      dsimp only
                                      rw [itreeS.interp_state_ret]
                                      rw [itreeS.bind_ret_l]
                                      dsimp only
                                      rw [itreeS.bind_ret_l]
                                      unfold _triggerIO_c
                                      rw [itreeS.bind_bind]
                                      rw [itreeS.bind_bind]
                                      rw [itreeS.bind_ret_l]
                                      rw [itreeS.bind_ret_l]
                                      rw [SRed.bind]
                                      rw [SRed.core]
                                      rw [interpV_bind]
                                      rw [interpV_trigger]
                                      simp only [SB.handle, msk_real,
                                        msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq,
                                        Bool.true_or, Bool.cond_true]
                                      simp only [itreeV_itree]
                                      rw [itreeS.bind_bind]
                                      simp only [itreeS.bind_ret_l]
                                      rw [Red.bind]
                                      unfold ModTr.trans
                                      rw [interpV_trigger]
                                      unfold ModTr.handle_crisE
                                      dsimp only
                                      simp only [itreeV_itree]
                                      rw [itreeS.bind_bind]
                                      rw [itreeS.bind_ret_r]
                                      rw [unfold_iterV]
                                      dsimp only
                                      rw [List.getElem?_set_self
                                        (Iris.Std.List.lookup_lt_Some H)]
                                      dsimp only
                                      rw [itreeS.bind_trigger]
                                      rw [HOBSERVE_VIS]
                                      have HCORE_LMOD :
                                          subevent (E := coreE.{0})
                                            (F := lmodE.{0} (GRAUR «Σ»))
                                            EventUnit.{0}
                                            (coreE.IO
                                              (O := ULift.{1,0}
                                                (memory_chunk × ident ×
                                                  ptrofs × eventval))
                                              (I := EventUnit.{0})
                                              "compcert::vstore"
                                              (ULift.up
                                                (chunk,
                                                  Clightdefs.ident_of_string
                                                    id,
                                                  ofs, ev))) =
                                          (sum1.inr1
                                            (sum1.inr1
                                              (coreE.IO
                                                (O := ULift.{1,0}
                                                  (memory_chunk × ident ×
                                                    ptrofs × eventval))
                                                (I := EventUnit.{0})
                                                "compcert::vstore"
                                                (ULift.up
                                                  (chunk,
                                                    Clightdefs.ident_of_string
                                                      id,
                                                    ofs, ev)))) :
                                            lmodE.{0} (GRAUR «Σ»)
                                              EventUnit.{0}) := by
                                        rfl
                                      rw [HCORE_LMOD]
                                      dsimp only
                                      simp only [itreeV_itree]
                                      rw [itreeS.bind_bind]
                                      simp only [itreeS.bind_ret_l]
                                      rw [itreeS.interp_state_bind]
                                      rw [itreeS.interp_state_trigger]
                                      dsimp only
                                      rw [itreeS.bind_bind]
                                      rw [itreeS.bind_bind]
                                      rw [itreeS.bind_bind]
                                      apply stepsCore.case_io
                                      rw [itreeS.bind_ret_l]
                                      rw [itreeS.bind_tau]
                                      apply stepsCore.case_tau
                                      rw [itreeS.bind_ret_l]
                                      dsimp only
                                      rw [List.set_set]
                                      have HINSERT :
                                          PartialMap.insert pstate MemI.v_mem
                                              (some (((m : mem)↑) :
                                                Any.t.{0})) = pstate :=
                                        ExtensionalPartialMap.equiv_iff_eq.mp
                                          (Iris.Std.insert_id PSTATE)
                                      unfold st_src' nextThreads nextThread
                                        compile_funbody
                                      unfold LModTr.interp_stateE
                                      unfold LModTr.handle_callE
                                      unfold ModTr.trans
                                      unfold SB.sandbox
                                      unfold ModTr.handle_crisE
                                      unfold itreeS.case_sum1
                                      unfold LModTr.pure_state
                                      dsimp only
                                      rw [HINSERT]
                                      exact stepsCore.case_nil _
                                    · apply List.Forall₂.cons
                                      · apply match_envvent.match_vstore
                                        exact Simulation.evval_rel_refl
                                          null_map ev
                                      · exact List.Forall₂.nil
          | cons vrest vl =>
              removeUB
              all_goals
                rename_i hargs
                simp only [List.cons.injEq, reduceCtorEq, _root_.and_false] at hargs

end PROOF

end

end ClightPlus
