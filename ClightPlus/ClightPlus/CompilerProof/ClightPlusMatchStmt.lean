/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusgen
public import ClightPlus.CompilerProof.STS2SmallStep
public import ClightPlus.CompilerProof.ClightPlusMatchEnv
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus source/target statement-state matching

Lean port of `compiler_proof/ClightPlusMatchStmt.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Std
open Ctypes Clight
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

section MATCH

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

variable (sk : GEnv.t.{0})
variable (tge : Genv.t Clight.fundef Ctypes.type)
variable (publics : List String)
variable (ce : cp_cenv)
variable (tce : Ctypes.composite_env)
variable (ms : LMod.t.{0} (GRAUR «Σ»))

@[rocq_alias executor]
def executor
    (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
    (pstate : GMap key (Option Any.t.{0})) (res : GRAUR «Σ») :
    Beh.L.{0} :=
  x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
    (iterV (LModTr.handle_callE (LMod.prog ms))
      ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
    (pstate, res) ;;
  Ret x.2

@[rocq_alias itree_satisfies_extsem]
def itree_satisfies_extsem
    (sem : String → signature → extcall_sem)
    (itr : String × signature × List val →
      itree (crisE.{0} «Σ») val) : Prop :=
  (∀ (res : GRAUR «Σ») (fn : String) (sg : signature)
      (args : List val) (m : mem) (t : trace) (vret : val) (m' : mem)
      (pstate : GMap key (Option Any.t.{0}))
      (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
      (ktr : Any.t.{0} →
        Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}),
    sem fn sg (Genv.to_senv tge) args m t vret m' →
    PartialMap.get? pstate MemI.v_mem =
      some (some ((m : mem)↑ : Any.t.{0})) →
    thl[0]? = some
      (v <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ)
        (vret <- itr (fn, sg, args) ;;
          Ret ((vret : val)↑ : Any.t.{0})) ;;
       ktr v) →
    ∃ (evs_src : List outinE.{0}) (tl : trace),
      (trace_intact t → evs_src.length = t.length) ∧
      List.Forall₂ (match_envvent null_map) evs_src
        ((trace_cut_pterm t) ** tl) ∧
      steps true (executor ms thl pstate res) evs_src
        (executor ms
          (thl.set 0 (ktr (((vret : val)↑) : Any.t.{0})))
          (PartialMap.insert pstate MemI.v_mem
            (some (((m' : mem)↑) : Any.t.{0}))) res)) ∧
  ∀ (fn : String) (sg : signature) (args : List val),
    (∃ m : mem, ∀ (t : trace) (vres : val) (m' : mem),
      ¬ sem fn sg (Genv.to_senv tge) args m t vres m') →
    itr (fn, sg, args) = triggerUB

@[rocq_alias external_cond]
def external_cond (semname : String)
    (sem : String → signature → extcall_sem) : Prop :=
  ∃ itr : String × signature × List val →
      itree (crisE.{0} «Σ») val,
    PartialMap.get? (LMod.fnsems ms) (fname.funid semname) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp [] msk_true),
              fun i : Any.t.{0} =>
                Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                  (cfunU (fntyp (String × signature × List val) val)
                    itr i))))) ∧
    itree_satisfies_extsem (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) tge ms sem itr

@[rocq_alias fnsem_has_internal]
def fnsem_has_internal : Prop :=
  ∀ (s : String) (f : Clight.function),
    (s, ((Gfun (Ctypes.fundef.Internal f) :
      globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) ∈ sk →
    PartialMap.get? (LMod.fnsems ms) (fname.funid s) =
      some
        (ModTr.trans_fnsem
          (SB.sandbox_body
            (msk_real (msk_scp [] msk_true),
              SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) ∅
                (none,
                  cfunU (E := crisE.{0} «Σ»)
                    (fntyp (List val) val)
                    (interp_function sk ce publics f function_entry_c)))))

@[rocq_alias split_cont]
def split_cont : Clight.cont →
    Clight.cont ×
      Option (Option ident × Clight.function × Clight.env ×
        Clight.temp_env × Clight.cont)
  | Kstop => (Kstop, none)
  | Kseq s k =>
      let (k', opt) := split_cont k
      (Kseq s k', opt)
  | Kloop1 s1 s2 k =>
      let (k', opt) := split_cont k
      (Kloop1 s1 s2 k', opt)
  | Kloop2 s1 s2 k =>
      let (k', opt) := split_cont k
      (Kloop2 s1 s2 k', opt)
  | Kswitch k =>
      let (k', opt) := split_cont k
      (Kswitch k', opt)
  | Kcall oid f e le k =>
      (Kstop, some (oid, f, e, le, k))

@[rocq_alias match_cont]
inductive match_cont :
    (Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}) →
    Option (Option ident × Clight.function × Clight.env ×
      Clight.temp_env × Clight.cont) → Prop where
  | case_exit :
      match_cont
        (fun anyv =>
          Tau
            (compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ)
              (v <- unwrapU (E := crisE.{0} «Σ»)
                  (Any.downcast (T := val) anyv) ;;
               InitI.is_int v)))
        none
  | case_load_cont
      (oid : Option ident) (tf : Clight.function)
      (tcont tcont' : Clight.cont)
      (opt : Option (Option ident × Clight.function × Clight.env ×
        Clight.temp_env × Clight.cont))
      (e : cp_env) (te : Clight.env)
      (le : cp_tenv) (tle : Clight.temp_env)
      (ktr ktr' :
        Any.t.{0} → Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
      (MAIN : split_cont tcont = (tcont', opt))
      (ME : match_env e te) (ML : match_tenv le tle)
      (ITR : ktr =
        fun anycalleev =>
          Tau
            (anyv <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ)
                (calleev <- unwrapU (E := crisE.{0} «Σ»)
                    (Any.downcast (T := val) anycalleev) ;;
                 callerv <- Tau
                    (interp_runtime_env sk ce publics tf
                      (Sskip, tcont', e,
                        set_opttemp_alist oid calleev le)) ;;
                 Ret ((callerv : val)↑ : Any.t.{0})) ;;
             ktr' anyv))
      (REC : match_cont ktr' opt) :
      match_cont ktr (some (oid, tf, te, tle, tcont))

@[rocq_alias match_states]
inductive match_states : Beh.L.{0} → Clight.state → Prop where
  | match_states_intro
      (res : GRAUR «Σ») (tf : Clight.function)
      (pstate : GMap key (Option Any.t.{0}))
      (e : cp_env) (te : Clight.env)
      (le : cp_tenv) (tle : Clight.temp_env)
      (tcode : Clight.statement) (m : mem) (tcont : Clight.cont)
      (thl : List (Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0}))
      (tcont_head : Clight.cont)
      (opttail : Option (Option ident × Clight.function × Clight.env ×
        Clight.temp_env × Clight.cont))
      (ktr : Any.t.{0} →
        Citree.{0} (lmodE.{0} (GRAUR «Σ»)) Any.t.{0})
      (MGE : match_genv sk tge)
      (MCE : match_cenv ce tce)
      (ME : match_env e te)
      (ML : match_tenv le tle)
      (WF : FinMap.map_Forall (fun _ v => is_Some v) pstate)
      (PSTATE : PartialMap.get? pstate MemI.v_mem =
        some (some (((m : mem)↑) : Any.t.{0})))
      (WFMS : fnsem_has_internal (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) sk publics ce ms)
      (WFPUBLIC : List.map Clightdefs.ident_of_string publics =
        tge.genv_public)
      (DCONT : split_cont tcont = (tcont_head, opttail))
      (MCONT : match_cont (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) sk publics ce ktr opttail)
      (THMATCH : thl[0]? = some
        (anyv <- compile_funbody (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ)
            (vret <- interp_runtime_env sk ce publics tf
                (tcode, tcont_head, e, le) ;;
             Ret ((vret : val)↑ : Any.t.{0})) ;;
         ktr anyv)) :
      match_states
        (x <- LModTr.interp_stateE (E := coreE.{0}) Any.t.{0}
            (iterV (LModTr.handle_callE (LMod.prog ms))
              ((0, thl) : LModTr.ths_state.{0} ( «Σ» := GRAUR «Σ» )))
            (pstate, res) ;;
         Ret x.2)
        (Clight.State tf tcode tcont te tle m)

end MATCH

end

end ClightPlus
