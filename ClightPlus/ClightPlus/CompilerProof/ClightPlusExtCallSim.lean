/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompilerProof.ClightPlusFunSimLib
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Simulation of Clight external calls

Lean port of `compiler_proof/ClightPlusExtCallSim.v`.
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

@[rocq_alias step_capture]
theorem step_capture
    (prog : Clight.program) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → Clight.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (ms : LMod.t.{0} (GRAUR «Σ»)) (tge : Senv.t) (m : mem)
    (k : Clight.cont) (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (tstate : Clight.state)
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (FFIND : PartialMap.get? (LMod.fnsems ms) (fid MemName.capture) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp MemI.scopes msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (List val) val) MemI.capture i))))))
    (vl : List val) (oid : Option ident) (tf : Clight.function)
    (te : Clight.env) (tle : Clight.temp_env)
    (TSTATE :
      ∃ targs,
        (∃ tres cconv,
          tstate = Callstate
            (Ctypes.fundef.External EF_capture targs tres cconv)
            vl (Kcall oid tf te tle k) m) ∨
        (∃ al,
          tstate = State tf (Sbuiltin oid EF_capture targs al)
              k te tle m ∧
          eval_exprlist (Clight.globalenv prog) te tle m al targs vl))
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
          (r0 <- ccallU (E := crisE.{0} «Σ») MemName.capture vl ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ m' vres thl,
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (ktr vres) ;;
         ktr' x) →
      extcall_capture_sem tge vl m E0 vres m' →
      paco4 (_sim (Clight.semantics2 prog)) r true true
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
            (PartialMap.insert pstate MemI.v_mem
              (some (((m' : mem)↑) : Any.t.{0})), res) ;;
         Ret x.2)
        (State tf Sskip k te (set_opttemp oid vres tle) m')) :
    paco4 (_sim (Clight.semantics2 prog)) r b' b
      (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
          (iterV (LModTr.handle_callE (LMod.prog ms))
            ((0, thl) : LModTr.ths_state.{0} («Σ» := GRAUR «Σ»)))
          (pstate, res) ;;
       Ret x.2)
      tstate := by
  unfold_wrappers
  get_call
  get_fun MemI.capture
  rw [itreeS.bind_bind] at H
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
  dsimp only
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
  let captureRun : Citree.{0} (crisE.{0} «Σ») Any.t.{0} :=
    r0 <- cgetU (E := crisE.{0} «Σ») (T := mem) MemI.v_mem ;;
    vret <-
      match vl with
      | [Vptr b0 ofs] =>
          guarantee (E := crisE.{0} «Σ»)
            (¬Mem.capture_oom r0 b0) ;;;
          assume (E := crisE.{0} «Σ»)
            (∃ addr mem', Mem.capture r0 b0 addr mem') ;;;
          chosen <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
            (ULift.{1,0}
              {im' : _root_.Int × mem //
                Mem.capture r0 b0 im'.1 im'.2})
            (coreE.Choose
              (ULift.{1,0}
                {im' : _root_.Int × mem //
                  Mem.capture r0 b0 im'.1 im'.2})) ;;
          let i := chosen.down.val.1
          let mem' := chosen.down.val.2
          cput (E := crisE.{0} «Σ») MemI.v_mem mem' ;;;
          Ret (E := crisE.{0} «Σ»)
            (Vptrofs (Ptrofs.repr (i + Ptrofs.unsigned ofs)))
      | [Vint i] =>
          if Archi.ptr64 then triggerUB (E := crisE.{0} «Σ»)
          else Ret (E := crisE.{0} «Σ») (Vint i)
      | [Vlong i] =>
          if Archi.ptr64 then Ret (E := crisE.{0} «Σ») (Vlong i)
          else triggerUB (E := crisE.{0} «Σ»)
      | _ => triggerUB (E := crisE.{0} «Σ») ;;
    Ret (((vret : val)↑) : Any.t.{0})
  let nextThread :
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
    x <- ModTr.trans Any.t.{0}
        (SB.sandbox
          (msk_real (msk_scp MemI.scopes msk_true))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
            captureRun)) ;;
    ktr0 x
  let nextThreads := th.set 0 nextThread
  have HTHREAD : th[0]? = some (Tau nextThread) := by
    unfold nextThread captureRun ktr0
    simp only [CRIS.unwrapU]
    simpa only using! H
  have HLT : 0 < th.length :=
    Iris.Std.List.lookup_lt_Some HTHREAD
  have HLOOK : nextThreads[0]? = some nextThread := by
    unfold nextThreads
    exact List.getElem?_set_self HLT
  change paco4 (_sim (Clight.semantics2 prog)) r true b
    (executor ms nextThreads pstate res) tstate
  unfold nextThread captureRun at HLOOK
  unfold CRIS.cgetU at HLOOK
  rw [itreeS.bind_bind] at HLOOK
  get_get
  have take_false_bind {A : Type 1}
      (k0 : EventProp.{0} False → itree (crisE.{0} «Σ») A) :
      (h <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
          (EventProp.{0} False) (coreE.Take (EventProp.{0} False)) ;;
        k0 h) =
        CRIS.impossibleU (E := crisE.{0} «Σ») (A := A) := by
    unfold CRIS.impossibleU
    apply congrArg
    funext h
    exact False.elim h.down.down
  removeUB
  case h_1 =>
    rename_i th0 vl0 b0 ofs0 H0
    by_cases OOM : Mem.capture_oom m b0
    · apply paco4_fold
      apply _sim._sim_intro
      apply sim_def.sim_vis
      · rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
        · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
          subst tstate
          refine ⟨[Event_pterm],
            Returnstate Vundef (Kcall oid tf te tle k) m, ?_⟩
          apply Clight.step_external_function
          exact extcall_capture_sem_fail b0 m ofs0 OOM
        · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
          subst tstate
          refine ⟨[Event_pterm],
            State tf Sskip k te (set_opttemp oid Vundef tle) m, ?_⟩
          apply Clight.step_builtin
          · exact EVAL
          · exact extcall_capture_sem_fail b0 m ofs0 OOM
      · intro tr_tgt st_tgt' TGTSTEP
        rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
        · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
          subst tstate
          cases TGTSTEP
          rename_i vres' m' EXTCALL
          simp only [external_call] at EXTCALL
          cases EXTCALL
          next =>
            rename_i addr HRET CAPTURE
            exact (OOM.2 addr _ CAPTURE).elim
          next =>
            rename_i OOM'
            right
            refine ⟨[], _, ?_, stepsCore.case_nil _, [], ?_⟩
            · intro HINTACT
              exact HINTACT List.mem_cons_self
            · simp only [trace_cut_pterm, Eapp]
              exact List.Forall₂.nil
        · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
          subst tstate
          cases TGTSTEP
          ·
            rename_i vargs vres' m' EVAL_ARGS EXTCALL
            have HVARGS : vargs = [Vptr b0 ofs0] :=
              Clight_eval_exprlist_determ al vargs [Vptr b0 ofs0]
                (Clight.globalenv prog) te tle m targs
                EVAL_ARGS EVAL
            subst vargs
            simp only [external_call] at EXTCALL
            cases EXTCALL
            next =>
              rename_i addr HRET CAPTURE
              exact (OOM.2 addr _ CAPTURE).elim
            next =>
              rename_i OOM'
              right
              refine ⟨[], _, ?_, stepsCore.case_nil _, [], ?_⟩
              · intro HINTACT
                exact HINTACT List.mem_cons_self
              · simp only [trace_cut_pterm, Eapp]
                exact List.Forall₂.nil
          ·
            rename_i s1 s2 k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
          ·
            rename_i k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
    · unfold CRIS.guarantee at H
      rw [itreeS.bind_bind] at H
      rw [itreeS.bind_ret_l] at H
      get_choose
      let hOOM : EventProp.{0} (¬Mem.capture_oom m b0) :=
        ⟨⟨OOM⟩⟩
      refine ⟨hOOM, ?_⟩
      specialize H hOOM
      unfold CRIS.assume at H
      rw [itreeS.bind_bind] at H
      rw [itreeS.bind_ret_l] at H
      clear HTHREAD H0
      let afterAssume :
          (∃ addr mem', Mem.capture m b0 addr mem') →
            Citree.{0} (crisE.{0} «Σ») Any.t.{0} :=
        fun _ =>
          chosen <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
            (ULift.{1,0}
              {im' : _root_.Int × mem //
                Mem.capture m b0 im'.1 im'.2})
            (coreE.Choose
              (ULift.{1,0}
                {im' : _root_.Int × mem //
                  Mem.capture m b0 im'.1 im'.2})) ;;
          vret <-
            (cput (E := crisE.{0} «Σ») MemI.v_mem
                chosen.down.val.2 ;;;
             Ret (E := crisE.{0} «Σ»)
               (Vptrofs
                 (Ptrofs.repr
                   (chosen.down.val.1 + Ptrofs.unsigned ofs0)))) ;;
          Ret (((vret : val)↑) : Any.t.{0})
      apply SimLEM.get_take
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (L := Clight.semantics2 prog)
        (P := ∃ addr mem', Mem.capture m b0 addr mem')
        (Y := Any.t.{0}) (r := r) (scopes := MemI.scopes)
        (thl := th hOOM) (ktr := afterAssume) (ktr' := ktr0)
        (tstate := tstate)
        (prog := LMod.prog ms) (b := b) (b' := true)
        (st := (pstate, res)) (TH := H)
      intro th p H
      rcases p with ⟨addr0, mem0, CAPTURE0⟩
      apply paco4_fold
      apply _sim._sim_intro
      apply sim_def.sim_noevent_tgt
      · intro tr st_tgt' TGTSTEP
        rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
        · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
          subst tstate
          cases TGTSTEP
          rename_i vres' m' EXTCALL
          simp only [external_call] at EXTCALL
          cases EXTCALL
          · rfl
          ·
            rename_i OOM'
            exact (OOM OOM').elim
        · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
          subst tstate
          cases TGTSTEP
          ·
            rename_i vargs vres' m' EVAL_ARGS EXTCALL
            have HVARGS : vargs = [Vptr b0 ofs0] :=
              Clight_eval_exprlist_determ al vargs [Vptr b0 ofs0]
                (Clight.globalenv prog) te tle m targs
                EVAL_ARGS EVAL
            subst vargs
            simp only [external_call] at EXTCALL
            cases EXTCALL
            · rfl
            ·
              rename_i OOM'
              exact (OOM OOM').elim
          ·
            rename_i s1 s2 k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
          ·
            rename_i k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
      · let vres0 : val :=
          if Archi.ptr64 then
            Vlong (Int64.repr (addr0 + Ptrofs.unsigned ofs0))
          else
            Vint (Int.repr (addr0 + Ptrofs.unsigned ofs0))
        have HCAP0 : extcall_capture_sem
            (Genv.to_senv (Clight.globalenv prog).genv_genv)
            [Vptr b0 ofs0] m E0 vres0 mem0 :=
          extcall_capture_sem_intro b0 m mem0 addr0 ofs0 vres0
            CAPTURE0 rfl
        rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
        · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
          subst tstate
          refine ⟨E0,
            Returnstate vres0 (Kcall oid tf te tle k) mem0, ?_⟩
          apply Clight.step_external_function
          exact HCAP0
        · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
          subst tstate
          refine ⟨E0,
            State tf Sskip k te (set_opttemp oid vres0 tle) mem0, ?_⟩
          apply Clight.step_builtin
          · exact EVAL
          · exact HCAP0
      · intro st_tgt' TGTSTEP
        have TARGET :
            ∃ mem1 base vres,
              Mem.capture m b0 base mem1 ∧
              vres =
                (if Archi.ptr64 then
                  Vlong (Int64.repr (base + Ptrofs.unsigned ofs0))
                else
                  Vint (Int.repr (base + Ptrofs.unsigned ofs0))) ∧
              (st_tgt' =
                  Returnstate vres (Kcall oid tf te tle k) mem1 ∨
               st_tgt' =
                  State tf Sskip k te
                    (set_opttemp oid vres tle) mem1) := by
          rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
          · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
            subst tstate
            cases TGTSTEP
            rename_i vres' mem1 EXTCALL
            simp only [external_call] at EXTCALL
            cases EXTCALL
            exact ⟨mem1, _, vres', by assumption, by assumption,
              Or.inl rfl⟩
          · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
            subst tstate
            cases TGTSTEP
            ·
              rename_i vargs vres' mem1 EVAL_ARGS EXTCALL
              have HVARGS : vargs = [Vptr b0 ofs0] :=
                Clight_eval_exprlist_determ al vargs [Vptr b0 ofs0]
                  (Clight.globalenv prog) te tle m targs
                  EVAL_ARGS EVAL
              subst vargs
              simp only [external_call] at EXTCALL
              cases EXTCALL
              exact ⟨mem1, _, vres', by assumption, by assumption,
                Or.inr rfl⟩
            ·
              rename_i s1 s2 k' HSKIP
              rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
            ·
              rename_i k' HSKIP
              rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
        rcases TARGET with
          ⟨mem1, base, vres, CAPTURE, HRET, TSTATE'⟩
        apply paco4_unfold (_sim (Clight.semantics2 prog))
          (sim_mon (Clight.semantics2 prog)) r
        unfold afterAssume at H
        get_choose
        let chosen :
            ULift.{1,0}
              {im' : _root_.Int × mem //
                Mem.capture m b0 im'.1 im'.2} :=
          ⟨⟨(base, mem1), CAPTURE⟩⟩
        refine ⟨chosen, ?_⟩
        specialize H chosen
        rw [itreeS.bind_bind] at H
        rw [itreeS.bind_ret_l] at H
        unfold CRIS.cput at H
        rw [itreeS.bind_bind] at H
        rw [itreeS.bind_ret_l] at H
        get_put
        get_tau
        normalize
        normalize
        dsimp only [chosen] at H ⊢
        rw [CRIS.unwrapU] at H
        rw [itreeS.bind_ret_l] at H
        have HVRES :
            Vptrofs
                (Ptrofs.repr (base + Ptrofs.unsigned ofs0)) =
              vres := by
          rw [HRET]
          unfold Vptrofs
          split
          case isTrue HPTR64 =>
            congr 1
            unfold Ptrofs.to_int64
            apply Int64.eqm_samerepr
            apply (Ptrofs.eqm64 HPTR64 _ _).mpr
            exact (Ptrofs.eqm_unsigned_repr
              (base + Ptrofs.unsigned ofs0)).symm
          case isFalse HPTR64 =>
            have HPTR32 : Archi.ptr64 = false :=
              Bool.eq_false_of_not_eq_true HPTR64
            congr 1
            unfold Ptrofs.to_int
            apply Int.eqm_samerepr
            apply (Ptrofs.eqm32 HPTR32 _ _).mpr
            exact (Ptrofs.eqm_unsigned_repr
              (base + Ptrofs.unsigned ofs0)).symm
        rw [HVRES] at H
        rcases TSTATE' with TSTATE' | TSTATE'
        · rw [TSTATE']
          tgtstep
          apply paco4_unfold (_sim (Clight.semantics2 prog))
            (sim_mon (Clight.semantics2 prog)) r
          apply NEXT mem1 vres th
          · exact H
          · exact extcall_capture_sem_intro b0 m mem1 base ofs0 vres
              CAPTURE HRET
        · rw [TSTATE']
          apply NEXT mem1 vres th
          · exact H
          · exact extcall_capture_sem_intro b0 m mem1 base ofs0 vres
              CAPTURE HRET
  case h_2 =>
    rename_i th0 vl0 i32 H0
    split at H
    case isTrue =>
      normalize
      rw [take_false_bind] at H
      apply SimLEM.kill_by_ub
        (L := Clight.semantics2 prog) (TH := H)
    case isFalse HPTRFALSE =>
      rw [itreeS.bind_ret_l] at H
      get_ret
      get_tau
      normalize
      rw [CRIS.unwrapU] at H
      rw [itreeS.bind_ret_l] at H
      have HPTR64 : Archi.ptr64 = false :=
        Bool.eq_false_of_not_eq_true HPTRFALSE
      have HCAP_TGT :
          extcall_capture_sem
            (Genv.to_senv (Clight.globalenv prog).genv_genv)
            [Vint i32] m E0 (Vint i32) m :=
        extcall_capture_int HPTR64 m i32
      have HCAP_NEXT :
          extcall_capture_sem tge
            [Vint i32] m E0 (Vint i32) m :=
        extcall_capture_int HPTR64 m i32
      have HINSERT :
          PartialMap.insert pstate MemI.v_mem
            (some (((m : mem)↑) : Any.t.{0})) = pstate :=
        ExtensionalPartialMap.equiv_iff_eq.mp
          (Iris.Std.insert_id PSTATE)
      rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
      · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
        subst tstate
        apply paco4_fold
        apply _sim._sim_intro
        apply sim_def.sim_noevent_tgt
        · intro tr st_tgt' TGTSTEP
          cases TGTSTEP
          rename_i vres' m' EXTCALL
          simp only [external_call] at EXTCALL
          cases EXTCALL
          rfl
        · exact ⟨E0,
            Returnstate (Vint i32) (Kcall oid tf te tle k) m, by
              apply Clight.step_external_function
              exact HCAP_TGT⟩
        · intro st_tgt' TGTSTEP
          cases TGTSTEP
          rename_i vres' m' EXTCALL
          simp only [external_call] at EXTCALL
          cases EXTCALL
          tgtstep
          apply paco4_unfold (_sim (Clight.semantics2 prog))
            (sim_mon (Clight.semantics2 prog)) r
          rw [← HINSERT]
          apply NEXT m (Vint i32) th
          · exact H
          · exact HCAP_NEXT
      · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
        subst tstate
        apply paco4_fold
        apply _sim._sim_intro
        apply sim_def.sim_noevent_tgt
        · intro tr st_tgt' TGTSTEP
          cases TGTSTEP
          case step_builtin =>
            rename_i vargs vres' m' EVAL_ARGS EXTCALL
            have HVARGS : vargs = [Vint i32] :=
              Clight_eval_exprlist_determ al vargs [Vint i32]
                (Clight.globalenv prog) te tle m targs
                EVAL_ARGS EVAL
            subst vargs
            simp only [external_call] at EXTCALL
            cases EXTCALL
            rfl
          case step_skip_or_continue_loop1 =>
            rename_i s1 s2 k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
          case step_skip_break_switch =>
            rename_i k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
        · exact ⟨E0,
            State tf Sskip k te (set_opttemp oid (Vint i32) tle) m, by
              apply Clight.step_builtin
              · exact EVAL
              · exact HCAP_TGT⟩
        · intro st_tgt' TGTSTEP
          cases TGTSTEP
          case step_builtin =>
            rename_i vargs vres' m' EVAL_ARGS EXTCALL
            have HVARGS : vargs = [Vint i32] :=
              Clight_eval_exprlist_determ al vargs [Vint i32]
                (Clight.globalenv prog) te tle m targs
                EVAL_ARGS EVAL
            subst vargs
            simp only [external_call] at EXTCALL
            cases EXTCALL
            apply paco4_unfold (_sim (Clight.semantics2 prog))
              (sim_mon (Clight.semantics2 prog)) r
            rw [← HINSERT]
            apply NEXT m (Vint i32) th
            · exact H
            · exact HCAP_NEXT
          case step_skip_or_continue_loop1 =>
            rename_i s1 s2 k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
          case step_skip_break_switch =>
            rename_i k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
  case h_3 =>
    rename_i th0 vl0 i64 H0
    split at H
    case isTrue HPTR64 =>
      rw [itreeS.bind_ret_l] at H
      get_ret
      get_tau
      normalize
      rw [CRIS.unwrapU] at H
      rw [itreeS.bind_ret_l] at H
      have HCAP_TGT :
          extcall_capture_sem
            (Genv.to_senv (Clight.globalenv prog).genv_genv)
            [Vlong i64] m E0 (Vlong i64) m :=
        extcall_capture_long HPTR64 m i64
      have HCAP_NEXT :
          extcall_capture_sem tge
            [Vlong i64] m E0 (Vlong i64) m :=
        extcall_capture_long HPTR64 m i64
      have HINSERT :
          PartialMap.insert pstate MemI.v_mem
            (some (((m : mem)↑) : Any.t.{0})) = pstate :=
        ExtensionalPartialMap.equiv_iff_eq.mp
          (Iris.Std.insert_id PSTATE)
      rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
      · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
        subst tstate
        apply paco4_fold
        apply _sim._sim_intro
        apply sim_def.sim_noevent_tgt
        · intro tr st_tgt' TGTSTEP
          cases TGTSTEP
          rename_i vres' m' EXTCALL
          simp only [external_call] at EXTCALL
          cases EXTCALL
          rfl
        · exact ⟨E0,
            Returnstate (Vlong i64) (Kcall oid tf te tle k) m, by
              apply Clight.step_external_function
              exact HCAP_TGT⟩
        · intro st_tgt' TGTSTEP
          cases TGTSTEP
          rename_i vres' m' EXTCALL
          simp only [external_call] at EXTCALL
          cases EXTCALL
          tgtstep
          apply paco4_unfold (_sim (Clight.semantics2 prog))
            (sim_mon (Clight.semantics2 prog)) r
          rw [← HINSERT]
          apply NEXT m (Vlong i64) th
          · exact H
          · exact HCAP_NEXT
      · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
        subst tstate
        apply paco4_fold
        apply _sim._sim_intro
        apply sim_def.sim_noevent_tgt
        · intro tr st_tgt' TGTSTEP
          cases TGTSTEP
          case step_builtin =>
            rename_i vargs vres' m' EVAL_ARGS EXTCALL
            have HVARGS : vargs = [Vlong i64] :=
              Clight_eval_exprlist_determ al vargs [Vlong i64]
                (Clight.globalenv prog) te tle m targs
                EVAL_ARGS EVAL
            subst vargs
            simp only [external_call] at EXTCALL
            cases EXTCALL
            rfl
          case step_skip_or_continue_loop1 =>
            rename_i s1 s2 k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
          case step_skip_break_switch =>
            rename_i k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
        · exact ⟨E0,
            State tf Sskip k te (set_opttemp oid (Vlong i64) tle) m, by
              apply Clight.step_builtin
              · exact EVAL
              · exact HCAP_TGT⟩
        · intro st_tgt' TGTSTEP
          cases TGTSTEP
          case step_builtin =>
            rename_i vargs vres' m' EVAL_ARGS EXTCALL
            have HVARGS : vargs = [Vlong i64] :=
              Clight_eval_exprlist_determ al vargs [Vlong i64]
                (Clight.globalenv prog) te tle m targs
                EVAL_ARGS EVAL
            subst vargs
            simp only [external_call] at EXTCALL
            cases EXTCALL
            apply paco4_unfold (_sim (Clight.semantics2 prog))
              (sim_mon (Clight.semantics2 prog)) r
            rw [← HINSERT]
            apply NEXT m (Vlong i64) th
            · exact H
            · exact HCAP_NEXT
          case step_skip_or_continue_loop1 =>
            rename_i s1 s2 k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
          case step_skip_break_switch =>
            rename_i k' HSKIP
            rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
    case isFalse =>
      normalize
      rw [take_false_bind] at H
      apply SimLEM.kill_by_ub
        (L := Clight.semantics2 prog) (TH := H)

@[rocq_alias step_annot]
theorem step_annot
    (prog : Clight.program) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → Clight.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (tstate : Clight.state) (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (k : Clight.cont)
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (sgenv : GEnv.t.{0}) (publics : List String)
    (tf : Clight.function) (te : Clight.env) (tle : Clight.temp_env)
    (oid : Option ident) (vl : List val) (kind : Pos)
    (txt : String) (tys : List typ)
    (MGE : match_genv sgenv (Clight.globalenv prog))
    (WFPUBLIC : List.map Clightdefs.ident_of_string publics =
      (Clight.globalenv prog).genv_genv.genv_public)
    (TSTATE :
      ∃ targs,
        (∃ tres cconv,
          tstate = Callstate
            (Ctypes.fundef.External (EF_annot kind txt tys)
              targs tres cconv)
            vl (Kcall oid tf te tle k) m) ∨
        (∃ al,
          tstate = State tf
              (Sbuiltin oid (EF_annot kind txt tys) targs al)
              k te tle m ∧
          eval_exprlist (Clight.globalenv prog) te tle m al targs vl))
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
          (r0 <- _extcall_c sgenv publics
              (EF_annot kind txt tys) vl ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ retv thl,
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (ktr retv) ;;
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
  change thl[0]? = some
    (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
        (α := α) (β := β) (τ := τ)
        (r0 <-
          (args <- ChooseORStuck (eff := crisE.{0} «Σ»)
              (fun args =>
                eventval_list_match_plus sgenv publics args tys vl) ;;
           _triggerIO_c (eff := crisE.{0} «Σ»)
              "compcert::annot" (txt, args) ;;;
           Ret Vundef) ;;
         ktr r0) ;;
     ktr' x) at THMATCH
  unfold ChooseORStuck at THMATCH
  unfold CRIS.assume at THMATCH
  unfold_wrappers
  normalize
  let afterAssume :
      (∃ args,
        eventval_list_match_plus sgenv publics args tys vl) →
        Citree.{0} (crisE.{0} «Σ») Any.t.{0} :=
    fun _ =>
      chosen <- trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
        (ULift.{1,0}
          {args : List eventval //
            eventval_list_match_plus sgenv publics args tys vl})
        (coreE.Choose
          (ULift.{1,0}
            {args : List eventval //
              eventval_list_match_plus sgenv publics args tys vl})) ;;
      args <- Ret chosen.down.val ;;
      r0 <- (_triggerIO_c (eff := crisE.{0} «Σ»)
          "compcert::annot" (txt, args) ;;;
        Ret Vundef) ;;
      ktr r0
  apply SimLEM.get_take
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (L := Clight.semantics2 prog)
    (P := ∃ args,
      eventval_list_match_plus sgenv publics args tys vl)
    (Y := Any.t.{0}) (r := r) (scopes := [])
    (thl := thl) (ktr := afterAssume) (ktr' := ktr')
    (tstate := tstate) (prog := LMod.prog ms)
    (b := b) (b' := b') (st := (pstate, res)) (TH := THMATCH)
  intro th p H
  unfold afterAssume at H
  rcases p with ⟨args0, ARGS_PLUS0⟩
  have ARGS_TARGET0 :
      eventval_list_match
        (Genv.to_senv (Clight.globalenv prog).genv_genv)
        args0 tys vl :=
    match_envventval_list_match sgenv (Clight.globalenv prog)
      publics args0 tys vl MGE WFPUBLIC ARGS_PLUS0
  have HANNOT0 :
      external_call (EF_annot kind txt tys)
        (Genv.to_senv (Clight.globalenv prog).genv_genv)
        vl m [Event_annot txt args0] Vundef m := by
    simp only [external_call]
    exact extcall_annot_sem_intro vl m args0 ARGS_TARGET0
  apply paco4_fold
  apply _sim._sim_intro
  apply sim_def.sim_vis
  · rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
    · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
      subst tstate
      refine ⟨[Event_annot txt args0],
        Returnstate Vundef (Kcall oid tf te tle k) m, ?_⟩
      apply Clight.step_external_function
      exact HANNOT0
    · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
      subst tstate
      refine ⟨[Event_annot txt args0],
        State tf Sskip k te (set_opttemp oid Vundef tle) m, ?_⟩
      apply Clight.step_builtin
      · exact EVAL
      · exact HANNOT0
  · intro tr_tgt st_tgt' TGTSTEP
    have TARGET :
        ∃ args,
          eventval_list_match
              (Genv.to_senv (Clight.globalenv prog).genv_genv)
              args tys vl ∧
          tr_tgt = [Event_annot txt args] ∧
          (st_tgt' =
              Returnstate Vundef (Kcall oid tf te tle k) m ∨
           st_tgt' =
              State tf Sskip k te
                (set_opttemp oid Vundef tle) m) := by
      rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
      · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
        subst tstate
        cases TGTSTEP
        rename_i vres' m' EXTCALL
        simp only [external_call] at EXTCALL
        cases EXTCALL
        exact ⟨_, by assumption, rfl, Or.inl rfl⟩
      · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
        subst tstate
        cases TGTSTEP
        ·
          rename_i vargs vres' m' EVAL_ARGS EXTCALL
          have HVARGS : vargs = vl :=
            Clight_eval_exprlist_determ al vargs vl
              (Clight.globalenv prog) te tle m targs
              EVAL_ARGS EVAL
          subst vargs
          simp only [external_call] at EXTCALL
          cases EXTCALL
          exact ⟨_, by assumption, rfl, Or.inr rfl⟩
        ·
          rename_i s1 s2 k' HSKIP
          rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
        ·
          rename_i k' HSKIP
          rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
    rcases TARGET with ⟨args, ARGS_TARGET, HTRACE, TSTATE'⟩
    subst tr_tgt
    have ARGS_PLUS :
        eventval_list_match_plus sgenv publics args tys vl :=
      match_envventval_list_match_rev sgenv (Clight.globalenv prog)
        publics args tys vl MGE WFPUBLIC ARGS_TARGET
    let currentThreads := th ⟨args0, ARGS_PLUS0⟩
    change currentThreads[0]? = _ at H
    let nextThread :
        Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
      x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) (ktr Vundef) ;;
      ktr' x
    let nextThreads := currentThreads.set 0 nextThread
    have HLOOK : nextThreads[0]? = some nextThread := by
      unfold nextThreads
      exact List.getElem?_set_self
        (Iris.Std.List.lookup_lt_Some H)
    let st_src' : Beh.L.{0} := executor ms nextThreads pstate res
    have HCONT :
        upaco4 (_sim (Clight.semantics2 prog)) r
          true true st_src' st_tgt' := by
      left
      rcases TSTATE' with TSTATE' | TSTATE'
      · rw [TSTATE']
        tgtstep
        apply paco4_unfold (_sim (Clight.semantics2 prog))
          (sim_mon (Clight.semantics2 prog)) r
        unfold st_src'
        apply NEXT Vundef nextThreads
        exact HLOOK
      · rw [TSTATE']
        unfold st_src'
        apply NEXT Vundef nextThreads
        exact HLOOK
    let srcEvent : outinE.{0} :=
      outinE.obs_io "compcert::annot"
        (ULift.{1,0} (String × List eventval)) EventUnit.{0}
        (ULift.up (txt, args)) PUnit.unit
    left
    refine ⟨[srcEvent], st_src', ?_, ?_, HCONT⟩
    · change steps false
        (executor ms currentThreads pstate res) [srcEvent] st_src'
      unfold executor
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
      simp only [msk_real, msk_scp, msk_true, subevent_core_cris_eq, SB.msk_default]
      simp only [Bool.true_or, cond_true]
      rw [itreeS.bind_bind]
      have HCHOOSE_VIS :
          (Vis
            (subevent (E := coreE.{0}) (F := crisE.{0} «Σ»)
              (ULift.{1,0}
                {args : List eventval //
                  eventval_list_match_plus sgenv publics args tys vl})
              (coreE.Choose
                (ULift.{1,0}
                  {args : List eventval //
                    eventval_list_match_plus
                      sgenv publics args tys vl})))
            (fun x => Ret (E := crisE.{0} «Σ») x)) =
          trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
            (ULift.{1,0}
              {args : List eventval //
                eventval_list_match_plus sgenv publics args tys vl})
            (coreE.Choose
              (ULift.{1,0}
                {args : List eventval //
                  eventval_list_match_plus
                    sgenv publics args tys vl})) := by
        rfl
      simp only [subevent_core_cris_eq] at HCHOOSE_VIS
      rw [HCHOOSE_VIS]
      rw [Red.core]
      rw [itreeS.bind_trigger]
      have HOBSERVE_VIS
          {E : itreeS.iEvent.{1,2}} {R X : Type 1}
          (e : E X) (k : X → itree E R) :
          observe (Vis e k) = itreeF.VisF e k := by
        unfold Vis
        rw [observe_go]
      rw [HOBSERVE_VIS]
      simp only [itreeV_itree]
      simp only [itreeS.subevent, itreeS.Subevent.subevent]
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
        (x := ULift.up ⟨args, ARGS_PLUS⟩)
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
      simp only [SB.handle, subevent_core_cris_eq, msk_real, msk_scp, msk_true,
        SB.msk_default, Bool.true_or, cond_true]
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
            (F := lmodE.{0} (GRAUR «Σ»)) EventUnit.{0}
            (coreE.IO
              (O := ULift.{1,0} (String × List eventval))
              (I := EventUnit.{0}) "compcert::annot"
              (ULift.up (txt, args))) =
          (sum1.inr1
            (sum1.inr1
              (coreE.IO
                (O := ULift.{1,0} (String × List eventval))
                (I := EventUnit.{0}) "compcert::annot"
                (ULift.up (txt, args)))) :
            lmodE.{0} (GRAUR «Σ») EventUnit.{0}) := by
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
      unfold st_src' nextThreads nextThread compile_funbody
      unfold executor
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
      · apply match_envvent.match_annot
        exact Simulation.evval_list_rel_eq args
      · exact List.Forall₂.nil

@[rocq_alias step_annot_val]
theorem step_annot_val
    (prog : Clight.program) (b' b : Bool)
    (r : Bool → Bool → Beh.L.{0} → Clight.state → Prop)
    (ktr : val → Citree.{0} (crisE.{0} «Σ») Any.t.{0})
    (ktr' : Any.t.{0} →
      Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
    (ms : LMod.t.{0} (GRAUR «Σ»)) (m : mem)
    (tstate : Clight.state) (pstate : GMap key (Option Any.t.{0}))
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (k : Clight.cont)
    (WF : FinMap.map_Forall (fun _ x => is_Some x) pstate)
    (PSTATE : PartialMap.get? pstate MemI.v_mem =
      some (some (((m : mem)↑) : Any.t.{0})))
    (sgenv : GEnv.t.{0}) (publics : List String)
    (tf : Clight.function) (te : Clight.env) (tle : Clight.temp_env)
    (oid : Option ident) (vl : List val) (kind : Pos)
    (txt : String) (ty : typ)
    (MGE : match_genv sgenv (Clight.globalenv prog))
    (WFPUBLIC : List.map Clightdefs.ident_of_string publics =
      (Clight.globalenv prog).genv_genv.genv_public)
    (TSTATE :
      ∃ targs,
        (∃ tres cconv,
          tstate = Callstate
            (Ctypes.fundef.External (EF_annot_val kind txt ty)
              targs tres cconv)
            vl (Kcall oid tf te tle k) m) ∨
        (∃ al,
          tstate = State tf
              (Sbuiltin oid (EF_annot_val kind txt ty) targs al)
              k te tle m ∧
          eval_exprlist (Clight.globalenv prog) te tle m al targs vl))
    (THMATCH : thl[0]? = some
      (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
          (r0 <- _extcall_c sgenv publics
              (EF_annot_val kind txt ty) vl ;;
           ktr r0) ;;
       ktr' x))
    (NEXT : ∀ retv thl,
      thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ) (ktr retv) ;;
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
  cases vl with
  | nil =>
      change thl[0]? = some
        (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
            (α := α) (β := β) (τ := τ)
            (r0 <- triggerUB (E := crisE.{0} «Σ») ;;
             ktr r0) ;;
         ktr' x) at THMATCH
      unfold_wrappers
      removeUB
  | cons varg vl =>
      cases vl with
      | cons varg' vl =>
          change thl[0]? = some
            (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ)
                (r0 <- triggerUB (E := crisE.{0} «Σ») ;;
                 ktr r0) ;;
             ktr' x) at THMATCH
          unfold_wrappers
          removeUB
      | nil =>
          change thl[0]? = some
            (x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ)
                (r0 <-
                  (arg <- ChooseORStuck (eff := crisE.{0} «Σ»)
                      (fun arg =>
                        eventval_match_plus
                          sgenv publics arg ty varg) ;;
                   _triggerIO_c (eff := crisE.{0} «Σ»)
                      "compcert::annot" (txt, [arg]) ;;;
                   Ret varg) ;;
                 ktr r0) ;;
             ktr' x) at THMATCH
          unfold ChooseORStuck at THMATCH
          unfold CRIS.assume at THMATCH
          unfold_wrappers
          normalize
          let afterAssume :
              (∃ arg,
                eventval_match_plus
                  sgenv publics arg ty varg) →
                Citree.{0} (crisE.{0} «Σ») Any.t.{0} :=
            fun _ =>
              chosen <- trigger (E := coreE.{0})
                (F := crisE.{0} «Σ»)
                (ULift.{1,0}
                  {arg : eventval //
                    eventval_match_plus
                      sgenv publics arg ty varg})
                (coreE.Choose
                  (ULift.{1,0}
                    {arg : eventval //
                      eventval_match_plus
                        sgenv publics arg ty varg})) ;;
              arg <- Ret chosen.down.val ;;
              r0 <- (_triggerIO_c (eff := crisE.{0} «Σ»)
                  "compcert::annot" (txt, [arg]) ;;;
                Ret varg) ;;
              ktr r0
          apply SimLEM.get_take
            (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (L := Clight.semantics2 prog)
            (P := ∃ arg,
              eventval_match_plus sgenv publics arg ty varg)
            (Y := Any.t.{0}) (r := r) (scopes := [])
            (thl := thl) (ktr := afterAssume) (ktr' := ktr')
            (tstate := tstate) (prog := LMod.prog ms)
            (b := b) (b' := b') (st := (pstate, res))
            (TH := THMATCH)
          intro th p H
          unfold afterAssume at H
          rcases p with ⟨arg0, ARG_PLUS0⟩
          have ARG_TARGET0 :
              eventval_match
                (Genv.to_senv (Clight.globalenv prog).genv_genv)
                arg0 ty varg :=
            match_envventval_match sgenv (Clight.globalenv prog)
              publics arg0 ty varg MGE WFPUBLIC ARG_PLUS0
          have HANNOT0 :
              external_call (EF_annot_val kind txt ty)
                (Genv.to_senv (Clight.globalenv prog).genv_genv)
                [varg] m [Event_annot txt [arg0]] varg m := by
            simp only [external_call]
            exact extcall_annot_val_sem_intro varg m arg0 ARG_TARGET0
          apply paco4_fold
          apply _sim._sim_intro
          apply sim_def.sim_vis
          · rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
            · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
              subst tstate
              refine ⟨[Event_annot txt [arg0]],
                Returnstate varg (Kcall oid tf te tle k) m, ?_⟩
              apply Clight.step_external_function
              exact HANNOT0
            · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
              subst tstate
              refine ⟨[Event_annot txt [arg0]],
                State tf Sskip k te (set_opttemp oid varg tle) m, ?_⟩
              apply Clight.step_builtin
              · exact EVAL
              · exact HANNOT0
          · intro tr_tgt st_tgt' TGTSTEP
            have TARGET :
                ∃ arg,
                  eventval_match
                      (Genv.to_senv
                        (Clight.globalenv prog).genv_genv)
                      arg ty varg ∧
                  tr_tgt = [Event_annot txt [arg]] ∧
                  (st_tgt' =
                      Returnstate varg (Kcall oid tf te tle k) m ∨
                   st_tgt' =
                      State tf Sskip k te
                        (set_opttemp oid varg tle) m) := by
              rcases TSTATE with ⟨targs, TSTATE | TSTATE⟩
              · rcases TSTATE with ⟨tres, cconv, TSTATE⟩
                subst tstate
                cases TGTSTEP
                rename_i vres' m' EXTCALL
                simp only [external_call] at EXTCALL
                cases EXTCALL
                exact ⟨_, by assumption, rfl, Or.inl rfl⟩
              · rcases TSTATE with ⟨al, TSTATE, EVAL⟩
                subst tstate
                cases TGTSTEP
                ·
                  rename_i vargs vres' m' EVAL_ARGS EXTCALL
                  have HVARGS : vargs = [varg] :=
                    Clight_eval_exprlist_determ al vargs [varg]
                      (Clight.globalenv prog) te tle m targs
                      EVAL_ARGS EVAL
                  subst vargs
                  simp only [external_call] at EXTCALL
                  cases EXTCALL
                  exact ⟨_, by assumption, rfl, Or.inr rfl⟩
                ·
                  rename_i s1 s2 k' HSKIP
                  rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
                ·
                  rename_i k' HSKIP
                  rcases HSKIP with HSKIP | HSKIP <;> cases HSKIP
            rcases TARGET with
              ⟨arg, ARG_TARGET, HTRACE, TSTATE'⟩
            subst tr_tgt
            have ARG_PLUS :
                eventval_match_plus sgenv publics arg ty varg :=
              match_envventval_match_rev sgenv (Clight.globalenv prog)
                publics arg ty varg MGE WFPUBLIC ARG_TARGET
            let currentThreads := th ⟨arg0, ARG_PLUS0⟩
            change currentThreads[0]? = _ at H
            let nextThread :
                Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
              x <- compile_funbody (Γ := Γ) («Σ» := «Σ»)
                  (α := α) (β := β) (τ := τ) (ktr varg) ;;
              ktr' x
            let nextThreads := currentThreads.set 0 nextThread
            have HLOOK : nextThreads[0]? = some nextThread := by
              unfold nextThreads
              exact List.getElem?_set_self
                (Iris.Std.List.lookup_lt_Some H)
            let st_src' : Beh.L.{0} :=
              executor ms nextThreads pstate res
            have HCONT :
                upaco4 (_sim (Clight.semantics2 prog)) r
                  true true st_src' st_tgt' := by
              left
              rcases TSTATE' with TSTATE' | TSTATE'
              · rw [TSTATE']
                tgtstep
                apply paco4_unfold (_sim (Clight.semantics2 prog))
                  (sim_mon (Clight.semantics2 prog)) r
                unfold st_src'
                apply NEXT varg nextThreads
                exact HLOOK
              · rw [TSTATE']
                unfold st_src'
                apply NEXT varg nextThreads
                exact HLOOK
            let srcEvent : outinE.{0} :=
              outinE.obs_io "compcert::annot"
                (ULift.{1,0} (String × List eventval)) EventUnit.{0}
                (ULift.up (txt, [arg])) PUnit.unit
            left
            refine ⟨[srcEvent], st_src', ?_, ?_, HCONT⟩
            · change steps false
                (executor ms currentThreads pstate res)
                [srcEvent] st_src'
              unfold executor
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
              simp only [msk_real, msk_scp, msk_true, subevent_core_cris_eq,
                SB.msk_default]
              simp only [Bool.true_or, cond_true]
              rw [itreeS.bind_bind]
              have HCHOOSE_VIS :
                  (Vis
                    (subevent (E := coreE.{0})
                      (F := crisE.{0} «Σ»)
                      (ULift.{1,0}
                        {arg : eventval //
                          eventval_match_plus
                            sgenv publics arg ty varg})
                      (coreE.Choose
                        (ULift.{1,0}
                          {arg : eventval //
                            eventval_match_plus
                              sgenv publics arg ty varg})))
                    (fun x => Ret (E := crisE.{0} «Σ») x)) =
                  trigger (E := coreE.{0}) (F := crisE.{0} «Σ»)
                    (ULift.{1,0}
                      {arg : eventval //
                        eventval_match_plus
                          sgenv publics arg ty varg})
                    (coreE.Choose
                      (ULift.{1,0}
                        {arg : eventval //
                          eventval_match_plus
                            sgenv publics arg ty varg})) := by
                rfl
              simp only [subevent_core_cris_eq] at HCHOOSE_VIS
              rw [HCHOOSE_VIS]
              rw [Red.core]
              rw [itreeS.bind_trigger]
              have HOBSERVE_VIS
                  {E : itreeS.iEvent.{1,2}} {R X : Type 1}
                  (e : E X) (k : X → itree E R) :
                  observe (Vis e k) = itreeF.VisF e k := by
                unfold Vis
                rw [observe_go]
              rw [HOBSERVE_VIS]
              simp only [itreeV_itree]
              simp only [itreeS.subevent, itreeS.Subevent.subevent]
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
                (x := ULift.up ⟨arg, ARG_PLUS⟩)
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
              simp only [SB.handle, subevent_core_cris_eq, msk_real, msk_scp, msk_true,
                SB.msk_default, Bool.true_or, cond_true]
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
                    (F := lmodE.{0} (GRAUR «Σ»)) EventUnit.{0}
                    (coreE.IO
                      (O := ULift.{1,0} (String × List eventval))
                      (I := EventUnit.{0}) "compcert::annot"
                      (ULift.up (txt, [arg]))) =
                  (sum1.inr1
                    (sum1.inr1
                      (coreE.IO
                        (O := ULift.{1,0} (String × List eventval))
                        (I := EventUnit.{0}) "compcert::annot"
                        (ULift.up (txt, [arg])))) :
                    lmodE.{0} (GRAUR «Σ») EventUnit.{0}) := by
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
              unfold st_src' nextThreads nextThread compile_funbody
              unfold executor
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
              · apply match_envvent.match_annot
                exact Simulation.evval_list_rel_eq [arg]
              · exact List.Forall₂.nil

end PROOF

end

end ClightPlus
