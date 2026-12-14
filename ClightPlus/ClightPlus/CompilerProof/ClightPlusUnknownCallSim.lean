/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.CoqlibC
public import ClightPlus.CompilerProof.ClightPlusFunSimLib
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Simulation of unknown external calls

Lean port of `compiler_proof/ClightPlusUnknownCallSim.v`.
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

@[rocq_alias steps_split]
theorem steps_split (itr itr' itr'' : Beh.L.{0})
    (tr tr' : List outinE.{0})
    (F : steps true itr tr itr')
    (B : steps false itr' tr' itr'') :
    steps false itr (tr ++ tr') itr'' := by
  let P : Bool → Beh.L.{0} → List outinE.{0} → Beh.L.{0} → Prop :=
    fun _ itr tr itr' => ∀ itr'' tr',
      steps false itr' tr' itr'' →
        steps false itr (tr ++ tr') itr''
  have HP : steps <4= P := by
    apply steps_ind' P
    intro b itr tr itr' STEP
    cases STEP with
    | case_nil itr =>
        intro itr'' tr' B
        exact B
    | case_tau tr itr0 itr1 b NEXT =>
        intro itr'' tr' B
        apply stepsCore.case_tau
        exact steps_flag false itr0 (tr ++ tr') itr''
          (NEXT.1 itr'' tr' B)
    | case_assume Q tr ktr itr1 b NEXT =>
        intro itr'' tr' B
        apply stepsCore.case_assume Q (tr ++ tr') ktr itr'' false
        intro q
        exact steps_flag false (ktr q) (tr ++ tr') itr''
          ((NEXT q).1 itr'' tr' B)
    | case_choose X tr ktr itr1 b NEXT =>
        intro itr'' tr' B
        rcases NEXT with ⟨x, NEXT⟩
        apply stepsCore.case_choose X (tr ++ tr') ktr itr'' false x
        exact steps_flag false (ktr x) (tr ++ tr') itr''
          (NEXT.1 itr'' tr' B)
    | case_io O fn args tr ktr itr1 b NEXT =>
        intro itr'' tr' B
        apply stepsCore.case_io O fn args (tr ++ tr') ktr itr'' false
        exact steps_flag false (ktr PUnit.unit) (tr ++ tr') itr''
          (NEXT.1 itr'' tr' B)
  exact HP true itr tr itr' F itr'' tr' B

@[rocq_alias step_extcall]
theorem step_extcall
    (prog : Clight.program) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → Clight.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (tstate : Clight.state)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (k : Clight.cont)
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (tf : Clight.function) (te : Clight.env) (tle : Clight.temp_env)
    (oid : Option ident) (fn : String) (sig : signature)
    (vl : List val)
    (TSTATE :
      ∃ targs,
        (∃ tres cconv,
          tstate = Callstate
              (Ctypes.fundef.External (EF_external fn sig)
                targs tres cconv)
              vl (Kcall oid tf te tle k) m ∨
          (tstate = Callstate
              (Ctypes.fundef.External (EF_builtin fn sig)
                targs tres cconv)
              vl (Kcall oid tf te tle k) m ∧
            lookup_builtin_function fn sig = none) ∨
          (tstate = Callstate
              (Ctypes.fundef.External (EF_runtime fn sig)
                targs tres cconv)
              vl (Kcall oid tf te tle k) m ∧
            lookup_builtin_function fn sig = none)) ∨
        (∃ al,
          (tstate = State tf
              (Sbuiltin oid (EF_external fn sig) targs al)
              k te tle m ∨
            (tstate = State tf
                (Sbuiltin oid (EF_builtin fn sig) targs al)
                k te tle m ∧
              lookup_builtin_function fn sig = none) ∨
            (tstate = State tf
                (Sbuiltin oid (EF_runtime fn sig) targs al)
                k te tle m ∧
              lookup_builtin_function fn sig = none)) ∧
          eval_exprlist (Clight.globalenv prog) te tle m al targs vl))
    (COND : external_cond (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (Clight.globalenv prog).genv_genv ms
      (fn_name ExtCallName.external_call) external_functions_sem)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ»)
              ExtCallName.external_call (fn, sig, vl) ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ m' retv thl,
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (ktr retv) ;;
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
  classical
  rcases COND with ⟨itr, FFIND, COND0, COND1⟩
  unfold_wrappers
  get_call
  unfold cfunU SB.sandbox_body ModTr.trans_fnsem at H
  dsimp only at H
  rw [Any.upcast_downcast] at H
  normalize
  rw [SBRed.tau] at H
  rw [Red.tau] at H
  rw [itreeS.bind_tau] at H
  rw [unfold_iterV]
  unfold LModTr.handle_callE
  dsimp only
  rw [H]
  have HOBSERVE_TAU
      {E : itreeS.iEvent.{1,2}} {R : Type 1}
      (t : itree E R) :
      observe (Tau t) = itreeF.TauF t := by
    unfold Tau
    rw [observe_go]
  simp only [itreeV_itree]
  rw [HOBSERVE_TAU]
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rw [itreeS.bind_tau]
  apply paco4_fold
  apply _sim._sim_intro
  apply sim_def.sim_tau_src
  apply paco4_unfold (_sim (Clight.semantics2 prog))
    (sim_mon (Clight.semantics2 prog)) r
  rw [itreeS.bind_ret_l]
  rw [CRIS.unwrapU] at H ⊢
  simp only [itreeS.bind_ret_l] at H ⊢
  rw [itreeS.bind_ret_l]
  let ktr0 : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
    fun x =>
      Tau
        (y <- ModTr.trans Any.t.{0}
            (SB.sandbox
              (msk_real (msk_scp [] msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                (r0 <- CRIS.unwrapU (E := crisE.{0} «Σ»)
                    (X := val) (Any.downcast (T := val) x) ;;
                 ktr r0))) ;;
         ktr' y)
  let nextThread :
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
    x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ)
        (vret <- itr (fn, sig, vl) ;;
         Ret (((vret : val)↑) : Any.t.{0})) ;;
    ktr0 x
  let nextThreads := th.set 0 nextThread
  have HTHREAD : th[0]? = some (Tau nextThread) := by
    unfold nextThread ktr0 compile_funbody
    simpa only using H
  have HLT : 0 < th.length :=
    Iris.Std.List.lookup_lt_Some HTHREAD
  have HLOOK : nextThreads[0]? = some nextThread := by
    unfold nextThreads
    exact List.getElem?_set_self HLT
  change paco4 (_sim (Clight.semantics2 prog)) r true b
    (executor ms nextThreads pstate res) tstate
  by_cases HEX :
      ∃ t vres m',
        external_functions_sem fn sig
          (Genv.to_senv (Clight.globalenv prog).genv_genv)
          vl m t vres m'
  · rcases HEX with ⟨t, vres, m', EXT⟩
    apply paco4_fold
    apply _sim._sim_intro
    apply sim_def.sim_vis
    · rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
      · rcases TSTATE with
          ⟨tres, cconv, TSTATE | TSTATE | TSTATE⟩
        · subst tstate
          refine ⟨t,
            Returnstate vres (Kcall oid tf te tle k) m', ?_⟩
          apply Clight.step_external_function
          simp only [external_call]
          exact EXT
        · rcases TSTATE with ⟨TSTATE, HBUILTIN⟩
          subst tstate
          refine ⟨t,
            Returnstate vres (Kcall oid tf te tle k) m', ?_⟩
          apply Clight.step_external_function
          simp only [external_call, builtin_or_external_sem,
            HBUILTIN]
          exact EXT
        · rcases TSTATE with ⟨TSTATE, HBUILTIN⟩
          subst tstate
          refine ⟨t,
            Returnstate vres (Kcall oid tf te tle k) m', ?_⟩
          apply Clight.step_external_function
          simp only [external_call, builtin_or_external_sem,
            HBUILTIN]
          exact EXT
      · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
        rcases TSTATE with TSTATE | TSTATE | TSTATE
        · subst tstate
          refine ⟨t,
            State tf Sskip k te (set_opttemp oid vres tle) m', ?_⟩
          apply Clight.step_builtin
          · exact EVAL
          · simp only [external_call]
            exact EXT
        · rcases TSTATE with ⟨TSTATE, HBUILTIN⟩
          subst tstate
          refine ⟨t,
            State tf Sskip k te (set_opttemp oid vres tle) m', ?_⟩
          apply Clight.step_builtin
          · exact EVAL
          · simp only [external_call, builtin_or_external_sem,
              HBUILTIN]
            exact EXT
        · rcases TSTATE with ⟨TSTATE, HBUILTIN⟩
          subst tstate
          refine ⟨t,
            State tf Sskip k te (set_opttemp oid vres tle) m', ?_⟩
          apply Clight.step_builtin
          · exact EVAL
          · simp only [external_call, builtin_or_external_sem,
              HBUILTIN]
            exact EXT
    · intro tr_tgt st_tgt' TGTSTEP
      have TARGET :
          ∃ vres m',
            (st_tgt' =
                Returnstate vres (Kcall oid tf te tle k) m' ∨
              st_tgt' =
                State tf Sskip k te
                  (set_opttemp oid vres tle) m') ∧
            external_functions_sem fn sig
              (Genv.to_senv (Clight.globalenv prog).genv_genv)
              vl m tr_tgt vres m' := by
        rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
        · rcases TSTATE with
            ⟨tres, cconv, TSTATE | TSTATE | TSTATE⟩
          · subst tstate
            cases TGTSTEP
            rename_i vres' m'' EXTCALL
            simp only [external_call] at EXTCALL
            exact ⟨vres', m'', Or.inl rfl, EXTCALL⟩
          · rcases TSTATE with ⟨TSTATE, HBUILTIN⟩
            subst tstate
            cases TGTSTEP
            rename_i vres' m'' EXTCALL
            simp only [external_call, builtin_or_external_sem,
              HBUILTIN] at EXTCALL
            exact ⟨vres', m'', Or.inl rfl, EXTCALL⟩
          · rcases TSTATE with ⟨TSTATE, HBUILTIN⟩
            subst tstate
            cases TGTSTEP
            rename_i vres' m'' EXTCALL
            simp only [external_call, builtin_or_external_sem,
              HBUILTIN] at EXTCALL
            exact ⟨vres', m'', Or.inl rfl, EXTCALL⟩
        · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
          rcases TSTATE with TSTATE | TSTATE | TSTATE
          · subst tstate
            cases TGTSTEP
            case step_builtin =>
              rename_i vargs vres' m'' EVAL_ARGS EXTCALL
              have HVARGS : vargs = vl :=
                Clight_eval_exprlist_determ al vargs vl
                  (Clight.globalenv prog) te tle m targs
                  EVAL_ARGS EVAL
              subst vargs
              simp only [external_call] at EXTCALL
              exact ⟨vres', m'', Or.inr rfl, EXTCALL⟩
            case step_skip_or_continue_loop1 =>
              rename_i s1 s2 k' HSKIP
              rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
            case step_skip_break_switch =>
              rename_i k' HSKIP
              rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
          · rcases TSTATE with ⟨TSTATE, HBUILTIN⟩
            subst tstate
            cases TGTSTEP
            case step_builtin =>
              rename_i vargs vres' m'' EVAL_ARGS EXTCALL
              have HVARGS : vargs = vl :=
                Clight_eval_exprlist_determ al vargs vl
                  (Clight.globalenv prog) te tle m targs
                  EVAL_ARGS EVAL
              subst vargs
              simp only [external_call, builtin_or_external_sem,
                HBUILTIN] at EXTCALL
              exact ⟨vres', m'', Or.inr rfl, EXTCALL⟩
            case step_skip_or_continue_loop1 =>
              rename_i s1 s2 k' HSKIP
              rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
            case step_skip_break_switch =>
              rename_i k' HSKIP
              rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
          · rcases TSTATE with ⟨TSTATE, HBUILTIN⟩
            subst tstate
            cases TGTSTEP
            case step_builtin =>
              rename_i vargs vres' m'' EVAL_ARGS EXTCALL
              have HVARGS : vargs = vl :=
                Clight_eval_exprlist_determ al vargs vl
                  (Clight.globalenv prog) te tle m targs
                  EVAL_ARGS EVAL
              subst vargs
              simp only [external_call, builtin_or_external_sem,
                HBUILTIN] at EXTCALL
              exact ⟨vres', m'', Or.inr rfl, EXTCALL⟩
            case step_skip_or_continue_loop1 =>
              rename_i s1 s2 k' HSKIP
              rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
            case step_skip_break_switch =>
              rename_i k' HSKIP
              rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
      rcases TARGET with ⟨vres', m'', TSTATE', EXT'⟩
      have HLOOK0 := HLOOK
      unfold nextThread at HLOOK0
      rcases COND0 res fn sig vl m tr_tgt vres' m''
          pstate nextThreads ktr0 EXT' PSTATE HLOOK0 with
        ⟨evs_src, tl, LEN, MATCH, SRCSTEP⟩
      by_cases INTACT : trace_intact tr_tgt
      · have HLEN := LEN INTACT
        rw [Simulation.trace_cut_pterm_intact_eq tr_tgt INTACT]
          at MATCH
        have HMATCHLEN :=
          CoqlibC.Forall2_length (match_envvent null_map)
            evs_src (tr_tgt ** tl) MATCH
        unfold Eapp at HMATCHLEN
        rw [List.length_append] at HMATCHLEN
        have HTL_LEN : tl.length = 0 := by
          omega
        have HTL : tl = [] :=
          List.eq_nil_of_length_eq_zero HTL_LEN
        subst tl
        unfold Eapp at MATCH
        rw [List.append_nil] at MATCH
        let contThread :
            Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
          x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) (ktr vres') ;;
          ktr' x
        let beforeThreads :=
          nextThreads.set 0
            (ktr0 (((vres' : val)↑) : Any.t.{0}))
        let afterThreads := nextThreads.set 0 contThread
        let pstate' := PartialMap.insert pstate MemI.v_mem
          (some (((m'' : mem)↑) : Any.t.{0}))
        let st_mid := executor ms beforeThreads pstate' res
        let st_final := executor ms afterThreads pstate' res
        have HSILENT : steps false st_mid [] st_final := by
          have HBEFORE : beforeThreads[0]? =
              some (ktr0 (((vres' : val)↑) : Any.t.{0})) := by
            unfold beforeThreads
            exact List.getElem?_set_self
              (Iris.Std.List.lookup_lt_Some HLOOK)
          change steps false
            (executor ms beforeThreads pstate' res) []
            (executor ms afterThreads pstate' res)
          unfold executor
          rw [unfold_iterV]
          unfold LModTr.handle_callE
          dsimp only
          rw [HBEFORE]
          unfold ktr0
          rw [Any.upcast_downcast]
          rw [CRIS.unwrapU]
          rw [itreeS.bind_ret_l]
          simp only [itreeV_itree]
          rw [HOBSERVE_TAU]
          rw [itreeS.bind_tau]
          unfold LModTr.interp_stateE
          rw [itreeS.interp_state_tau]
          rw [itreeS.bind_tau]
          apply stepsCore.case_tau
          rw [itreeS.bind_ret_l]
          dsimp only
          rw [List.set_set]
          unfold afterThreads contThread compile_funbody
          exact stepsCore.case_nil _
        have HSTEPS :
            steps false (executor ms nextThreads pstate res)
              evs_src st_final := by
          have HS := steps_split
            (executor ms nextThreads pstate res) st_mid st_final
            evs_src [] SRCSTEP HSILENT
          simpa only [List.append_nil] using HS
        have HAFTER :
            afterThreads[0]? = some contThread := by
          unfold afterThreads
          exact List.getElem?_set_self
            (Iris.Std.List.lookup_lt_Some HLOOK)
        have HCONT :
            upaco4 (_sim (Clight.semantics2 prog)) r
              true true st_final st_tgt' := by
          left
          rcases TSTATE' with TSTATE' | TSTATE'
          · rw [TSTATE']
            tgtstep
            apply paco4_unfold (_sim (Clight.semantics2 prog))
              (sim_mon (Clight.semantics2 prog)) r
            unfold st_final pstate'
            apply NEXT m'' vres' afterThreads
            exact HAFTER
          · rw [TSTATE']
            unfold st_final pstate'
            apply NEXT m'' vres' afterThreads
            exact HAFTER
        left
        exact ⟨evs_src, st_final, HSTEPS, MATCH, HCONT⟩
      · right
        refine ⟨evs_src, _, INTACT, SRCSTEP, tl, MATCH⟩
  · have HNO :
        ∃ m0 : mem,
          ∀ t vres m',
            ¬ external_functions_sem fn sig
              (Genv.to_senv (Clight.globalenv prog).genv_genv)
              vl m0 t vres m' := by
      refine ⟨m, ?_⟩
      intro t vres m' EXT
      exact HEX ⟨t, vres, m', EXT⟩
    have HITR := COND1 fn sig vl HNO
    unfold nextThread at HLOOK
    rw [HITR] at HLOOK
    removeUB

@[rocq_alias step_inline_asm]
theorem step_inline_asm
    (prog : Clight.program) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → Clight.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (tstate : Clight.state)
    (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (k : Clight.cont)
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (tf : Clight.function) (te : Clight.env) (tle : Clight.temp_env)
    (oid : Option ident) (txt : String) (sig : signature)
    (clb : List String) (vl : List val)
    (TSTATE :
      ∃ targs,
        (∃ tres cconv,
          tstate = Callstate
            (Ctypes.fundef.External (EF_inline_asm txt sig clb)
              targs tres cconv)
            vl (Kcall oid tf te tle k) m) ∨
        (∃ al,
          tstate = State tf
              (Sbuiltin oid (EF_inline_asm txt sig clb) targs al)
              k te tle m ∧
          eval_exprlist (Clight.globalenv prog) te tle m al targs vl))
    (COND : external_cond (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (Clight.globalenv prog).genv_genv ms
      (fn_name ExtCallName.inline_asm) inline_assembly_sem)
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ»)
              ExtCallName.inline_asm (txt, sig, vl) ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ m' retv thl,
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (ktr retv) ;;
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
  classical
  rcases COND with ⟨itr, FFIND, COND0, COND1⟩
  unfold_wrappers
  get_call
  unfold cfunU SB.sandbox_body ModTr.trans_fnsem at H
  dsimp only at H
  rw [Any.upcast_downcast] at H
  normalize
  rw [SBRed.tau] at H
  rw [Red.tau] at H
  rw [itreeS.bind_tau] at H
  rw [unfold_iterV]
  unfold LModTr.handle_callE
  dsimp only
  rw [H]
  have HOBSERVE_TAU
      {E : itreeS.iEvent.{1,2}} {R : Type 1}
      (t : itree E R) :
      observe (Tau t) = itreeF.TauF t := by
    unfold Tau
    rw [observe_go]
  simp only [itreeV_itree]
  rw [HOBSERVE_TAU]
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rw [itreeS.bind_tau]
  apply paco4_fold
  apply _sim._sim_intro
  apply sim_def.sim_tau_src
  apply paco4_unfold (_sim (Clight.semantics2 prog))
    (sim_mon (Clight.semantics2 prog)) r
  rw [itreeS.bind_ret_l]
  rw [CRIS.unwrapU] at H ⊢
  simp only [itreeS.bind_ret_l] at H ⊢
  rw [itreeS.bind_ret_l]
  let ktr0 : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
    fun x =>
      Tau
        (y <- ModTr.trans Any.t.{0}
            (SB.sandbox
              (msk_real (msk_scp [] msk_true))
              (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                (r0 <- CRIS.unwrapU (E := crisE.{0} «Σ»)
                    (X := val) (Any.downcast (T := val) x) ;;
                 ktr r0))) ;;
         ktr' y)
  let nextThread :
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
    x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ)
        (vret <- itr (txt, sig, vl) ;;
         Ret (((vret : val)↑) : Any.t.{0})) ;;
    ktr0 x
  let nextThreads := th.set 0 nextThread
  have HTHREAD : th[0]? = some (Tau nextThread) := by
    unfold nextThread ktr0 compile_funbody
    simpa only using H
  have HLT : 0 < th.length :=
    Iris.Std.List.lookup_lt_Some HTHREAD
  have HLOOK : nextThreads[0]? = some nextThread := by
    unfold nextThreads
    exact List.getElem?_set_self HLT
  change paco4 (_sim (Clight.semantics2 prog)) r true b
    (executor ms nextThreads pstate res) tstate
  by_cases HEX :
      ∃ t vres m',
        inline_assembly_sem txt sig
          (Genv.to_senv (Clight.globalenv prog).genv_genv)
          vl m t vres m'
  · rcases HEX with ⟨t, vres, m', EXT⟩
    apply paco4_fold
    apply _sim._sim_intro
    apply sim_def.sim_vis
    · rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
      · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
        subst tstate
        refine ⟨t,
          Returnstate vres (Kcall oid tf te tle k) m', ?_⟩
        apply Clight.step_external_function
        simp only [external_call]
        exact EXT
      · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
        subst tstate
        refine ⟨t,
          State tf Sskip k te (set_opttemp oid vres tle) m', ?_⟩
        apply Clight.step_builtin
        · exact EVAL
        · simp only [external_call]
          exact EXT
    · intro tr_tgt st_tgt' TGTSTEP
      clear EXT t vres m'
      have TARGET :
          ∃ vres m',
            (st_tgt' =
                Returnstate vres (Kcall oid tf te tle k) m' ∨
              st_tgt' =
                State tf Sskip k te
                  (set_opttemp oid vres tle) m') ∧
            inline_assembly_sem txt sig
              (Genv.to_senv (Clight.globalenv prog).genv_genv)
              vl m tr_tgt vres m' := by
        rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
        · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
          subst tstate
          cases TGTSTEP
          rename_i vres' m'' EXTCALL
          simp only [external_call] at EXTCALL
          exact ⟨vres', m'', Or.inl rfl, EXTCALL⟩
        · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
          subst tstate
          cases TGTSTEP
          case step_builtin =>
            rename_i vargs vres' m'' EVAL_ARGS EXTCALL
            have HVARGS : vargs = vl :=
              Clight_eval_exprlist_determ al vargs vl
                (Clight.globalenv prog) te tle m targs
                EVAL_ARGS EVAL
            subst vargs
            simp only [external_call] at EXTCALL
            exact ⟨vres', m'', Or.inr rfl, EXTCALL⟩
          case step_skip_or_continue_loop1 =>
            rename_i s1 s2 k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
          case step_skip_break_switch =>
            rename_i k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
      rcases TARGET with ⟨vres', m'', TSTATE', EXT'⟩
      have HLOOK0 := HLOOK
      unfold nextThread at HLOOK0
      rcases COND0 res txt sig vl m tr_tgt vres' m''
          pstate nextThreads ktr0 EXT' PSTATE HLOOK0 with
        ⟨evs_src, tl, LEN, MATCH, SRCSTEP⟩
      by_cases INTACT : trace_intact tr_tgt
      · have HLEN := LEN INTACT
        rw [Simulation.trace_cut_pterm_intact_eq tr_tgt INTACT]
          at MATCH
        have HMATCHLEN :=
          CoqlibC.Forall2_length (match_envvent null_map)
            evs_src (tr_tgt ** tl) MATCH
        unfold Eapp at HMATCHLEN
        rw [List.length_append] at HMATCHLEN
        have HTL_LEN : tl.length = 0 := by
          omega
        have HTL : tl = [] :=
          List.eq_nil_of_length_eq_zero HTL_LEN
        subst tl
        unfold Eapp at MATCH
        rw [List.append_nil] at MATCH
        let contThread :
            Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
          x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) (ktr vres') ;;
          ktr' x
        let beforeThreads :=
          nextThreads.set 0
            (ktr0 (((vres' : val)↑) : Any.t.{0}))
        let afterThreads := nextThreads.set 0 contThread
        let pstate' := PartialMap.insert pstate MemI.v_mem
          (some (((m'' : mem)↑) : Any.t.{0}))
        let st_mid := executor ms beforeThreads pstate' res
        let st_final := executor ms afterThreads pstate' res
        have HSILENT : steps false st_mid [] st_final := by
          have HBEFORE : beforeThreads[0]? =
              some (ktr0 (((vres' : val)↑) : Any.t.{0})) := by
            unfold beforeThreads
            exact List.getElem?_set_self
              (Iris.Std.List.lookup_lt_Some HLOOK)
          change steps false
            (executor ms beforeThreads pstate' res) []
            (executor ms afterThreads pstate' res)
          unfold executor
          rw [unfold_iterV]
          unfold LModTr.handle_callE
          dsimp only
          rw [HBEFORE]
          unfold ktr0
          rw [Any.upcast_downcast]
          rw [CRIS.unwrapU]
          rw [itreeS.bind_ret_l]
          simp only [itreeV_itree]
          rw [HOBSERVE_TAU]
          rw [itreeS.bind_tau]
          unfold LModTr.interp_stateE
          rw [itreeS.interp_state_tau]
          rw [itreeS.bind_tau]
          apply stepsCore.case_tau
          rw [itreeS.bind_ret_l]
          dsimp only
          rw [List.set_set]
          unfold afterThreads contThread compile_funbody
          exact stepsCore.case_nil _
        have HSTEPS :
            steps false (executor ms nextThreads pstate res)
              evs_src st_final := by
          have HS := steps_split
            (executor ms nextThreads pstate res) st_mid st_final
            evs_src [] SRCSTEP HSILENT
          simpa only [List.append_nil] using HS
        have HAFTER :
            afterThreads[0]? = some contThread := by
          unfold afterThreads
          exact List.getElem?_set_self
            (Iris.Std.List.lookup_lt_Some HLOOK)
        have HCONT :
            upaco4 (_sim (Clight.semantics2 prog)) r
              true true st_final st_tgt' := by
          left
          rcases TSTATE' with TSTATE' | TSTATE'
          · rw [TSTATE']
            tgtstep
            apply paco4_unfold (_sim (Clight.semantics2 prog))
              (sim_mon (Clight.semantics2 prog)) r
            unfold st_final pstate'
            apply NEXT m'' vres' afterThreads
            exact HAFTER
          · rw [TSTATE']
            unfold st_final pstate'
            apply NEXT m'' vres' afterThreads
            exact HAFTER
        left
        exact ⟨evs_src, st_final, HSTEPS, MATCH, HCONT⟩
      · right
        refine ⟨evs_src, _, INTACT, SRCSTEP, tl, MATCH⟩
  · have HNO :
        ∃ m0 : mem,
          ∀ t vres m',
            ¬ inline_assembly_sem txt sig
              (Genv.to_senv (Clight.globalenv prog).genv_genv)
              vl m0 t vres m' := by
      refine ⟨m, ?_⟩
      intro t vres m' EXT
      exact HEX ⟨t, vres, m', EXT⟩
    have HITR := COND1 txt sig vl HNO
    unfold nextThread at HLOOK
    rw [HITR] at HLOOK
    removeUB

end PROOF

end

end ClightPlus
