/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.Imp
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # IMP rewriting lemmas

Lean port skeleton of `sequential/imp_system/imp/ImpProofs.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

section PROOFS

variable {«Σ» : GRA.{g+1}}


/-! ## Constructor denotation unfold lemmas

The definitions in `Imp.lean` are now monomorphic.  These declarations keep the
Coq-facing names available while the stronger RHS forms are re-expanded against
the direct event representation.
-/

@[rocq_alias denote_expr_Var]
theorem denote_expr_Var (ge : GEnv.t.{g}) (le0 : lenv.{g}) (v : var) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Var v)) le0 =
      interp_imp («Σ» := «Σ») ge
        (u <- trigger (E := ImpState.{g}) (F := effs.{g} «Σ»)
          (ULift.{g+1,g} val.{g}) (GetVar v) ;;
         Ret (E := effs.{g} «Σ») (R := val.{g}) u.down) le0 := by
  rfl

@[rocq_alias denote_expr_Lit]
theorem denote_expr_Lit (ge : GEnv.t.{g}) (le0 : lenv.{g}) (n : Int) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Lit n)) le0 =
      interp_imp («Σ» := «Σ») ge
        (Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) (Vint n))) le0 := by
  rfl

@[rocq_alias denote_expr_Eq]
theorem denote_expr_Eq (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Eq a b)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let l ← denote_expr (eff := effs.{g} «Σ») a
          let r ← denote_expr (eff := effs.{g} «Σ») b
          (if wf_val l && wf_val r then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
          match l, r with
          | Vint lv, Vint rv =>
              Ret (E := effs.{g} «Σ») (R := val.{g})
                (if lv = rv then Vint 1 else Vint 0)
          | _, _ => triggerUB (E := effs.{g} «Σ») (A := val.{g})) le0 := by
  rfl

@[rocq_alias denote_expr_Lt]
theorem denote_expr_Lt (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Lt a b)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let l ← denote_expr (eff := effs.{g} «Σ») a
          let r ← denote_expr (eff := effs.{g} «Σ») b
          (if wf_val l && wf_val r then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
          match l, r with
          | Vint lv, Vint rv =>
              Ret (E := effs.{g} «Σ») (R := val.{g})
                (if lv < rv then Vint 1 else Vint 0)
          | _, _ => triggerUB (E := effs.{g} «Σ») (A := val.{g})) le0 := by
  rfl

@[rocq_alias denote_expr_Plus]
theorem denote_expr_Plus (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Plus a b)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let l ← denote_expr (eff := effs.{g} «Σ») a
          let r ← denote_expr (eff := effs.{g} «Σ») b
          let u ← (vadd l r)?
          Ret (E := effs.{g} «Σ») (R := val.{g}) u) le0 := by
  rfl

@[rocq_alias denote_expr_Minus]
theorem denote_expr_Minus (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Minus a b)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let l ← denote_expr (eff := effs.{g} «Σ») a
          let r ← denote_expr (eff := effs.{g} «Σ») b
          let u ← (vsub l r)?
          Ret (E := effs.{g} «Σ») (R := val.{g}) u) le0 := by
  rfl

@[rocq_alias denote_expr_Mult]
theorem denote_expr_Mult (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Mult a b)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let l ← denote_expr (eff := effs.{g} «Σ») a
          let r ← denote_expr (eff := effs.{g} «Σ») b
          let u ← (vmul l r)?
          Ret (E := effs.{g} «Σ») (R := val.{g}) u) le0 := by
  rfl

@[rocq_alias denote_stmt_Skip]
theorem denote_stmt_Skip (ge : GEnv.t.{g}) (le0 : lenv.{g}) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») Skip) le0 =
      interp_imp («Σ» := «Σ») ge
        (Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_Assign]
theorem denote_stmt_Assign (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (e : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Assign x e)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let v ← denote_expr (eff := effs.{g} «Σ») e
          trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
            (SetVar x v) ;;;
          Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_Seq]
theorem denote_stmt_Seq (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : stmt) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Seq a b)) le0 =
      interp_imp («Σ» := «Σ») ge
        (Tau (do
          let _ ← denote_stmt (eff := effs.{g} «Σ») a
          denote_stmt (eff := effs.{g} «Σ») b)) le0 := by
  rfl

@[rocq_alias denote_stmt_If]
theorem denote_stmt_If (ge : GEnv.t.{g}) (le0 : lenv.{g}) (i : expr) (t e : stmt) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (If i t e)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let v ← denote_expr (eff := effs.{g} «Σ») i
          (if wf_val v then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
          b <- unwrapU (E := effs.{g} «Σ») (is_true v) ;;
          Tau (if b then denote_stmt (eff := effs.{g} «Σ») t
            else denote_stmt (eff := effs.{g} «Σ») e)) le0 := by
  rfl

@[rocq_alias denote_stmt_AddrOf]
theorem denote_stmt_AddrOf (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x X : String) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (AddrOf x X)) le0 =
      interp_imp («Σ» := «Σ») ge
        (v <- trigger (E := GlobEnv.{g}) (F := effs.{g} «Σ»)
          (ULift.{g+1,g} val.{g}) (GetPtr X) ;;
         trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
          (SetVar x v.down) ;;;
         Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_Malloc]
theorem denote_stmt_Malloc (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (se : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Malloc x se)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let s ← denote_expr (eff := effs.{g} «Σ») se
          let v ← ccallU (E := effs.{g} «Σ») MemHdr.alloc.{g} [s]
          trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
            (SetVar x v) ;;;
          Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_Free]
theorem denote_stmt_Free (ge : GEnv.t.{g}) (le0 : lenv.{g}) (pe : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Free pe)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let p ← denote_expr (eff := effs.{g} «Σ») pe
          let t ← ccallU (E := effs.{g} «Σ») MemHdr.free.{g} [p]
          Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_Load]
theorem denote_stmt_Load (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (pe : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Load x pe)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let p ← denote_expr (eff := effs.{g} «Σ») pe
          (if wf_val p then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
          v <- ccallU (E := effs.{g} «Σ») MemHdr.load.{g} [p] ;;
          trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
            (SetVar x v) ;;;
          Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_Store]
theorem denote_stmt_Store (ge : GEnv.t.{g}) (le0 : lenv.{g}) (pe ve : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Store pe ve)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let p ← denote_expr (eff := effs.{g} «Σ») pe
          (if wf_val p then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
          v <- denote_expr (eff := effs.{g} «Σ») ve ;;
          t <- ccallU (E := effs.{g} «Σ») MemHdr.store.{g} [p, v] ;;
          Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_Cmp]
theorem denote_stmt_Cmp (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (ae be : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Cmp x ae be)) le0 =
      interp_imp («Σ» := «Σ») ge
        (do
          let a ← denote_expr (eff := effs.{g} «Σ») ae
          let b ← denote_expr (eff := effs.{g} «Σ») be
          (if wf_val a && wf_val b then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
          v <- ccallU (E := effs.{g} «Σ») MemHdr.cmp.{g} [a, b] ;;
          trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
            (SetVar x v) ;;;
          Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_CallFun]
theorem denote_stmt_CallFun (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x f : String)
    (args : List expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (CallFun x f args)) le0 =
      interp_imp («Σ» := «Σ») ge
        ((if call_ban f then
            triggerUB (E := effs.{g} «Σ») (A := Unit)
          else
            Ret (E := effs.{g} «Σ») (R := Unit) ()) ;;;
         eval_args <- denote_exprs (eff := effs.{g} «Σ») args ;;
         v <- ccallU (E := effs.{g} «Σ») (fnsig f imp_fun_t) eval_args ;;
         trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
          (SetVar x v) ;;;
         Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_CallPtr]
theorem denote_stmt_CallPtr (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (e : expr)
    (args : List expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (CallPtr x e args)) le0 =
      interp_imp («Σ» := «Σ») ge
        ((if (match e with | Var _ => true | _ => false) then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
         p <- denote_expr (eff := effs.{g} «Σ») e ;;
         f <- trigger (E := GlobEnv.{g}) (F := effs.{g} «Σ»)
          (ULift.{g+1,0} String) (GetName p) ;;
         eval_args <- denote_exprs (eff := effs.{g} «Σ») args ;;
         v <- ccallU (E := effs.{g} «Σ») (fnsig f.down imp_fun_t) eval_args ;;
         trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
          (SetVar x v) ;;;
         Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

@[rocq_alias denote_stmt_CallSys]
theorem denote_stmt_CallSys (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x f : String)
    (args : List expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (CallSys x f args)) le0 =
      interp_imp («Σ» := «Σ») ge
        (sig <- unwrapU (E := effs.{g} «Σ») (alist_find f syscalls) ;;
         (if sig = args.length then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
         eval_args <- denote_exprs (eff := effs.{g} «Σ») args ;;
         (if eval_args.all (fun v => match v with | Vint _ => true | _ => false) then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
         let eval_zs : List Int :=
          eval_args.map (fun v => match v with | Vint z => z | _ => 0)
         (if eval_zs.all intrange_64 then
            Ret (E := effs.{g} «Σ») (R := Unit) ()
          else
            triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
         v <- trigger (E := coreE.{g}) (F := effs.{g} «Σ») Z.{g+1}
          (coreE.IO (O := List Z.{g+1}) (I := Z.{g+1}) f (eval_zs.map zOfInt)) ;;
         trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
          (SetVar x (Vint v.down)) ;;;
         Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 := by
  rfl

/-! ## Generic interpreter laws -/

@[rocq_alias interp_imp_bind]
theorem interp_imp_bind {T : Type u} {R : Type v}
    (itr : itree (effs.{g} «Σ») T)
    (ktr : T → itree (effs.{g} «Σ») R)
    (ge : GEnv.t.{g}) (le0 : lenv.{g}) :
    interp_imp («Σ» := «Σ») ge (x <- itr ;; ktr x) le0 =
      out <- interp_imp («Σ» := «Σ») ge itr le0 ;;
      interp_imp («Σ» := «Σ») ge (ktr out.2) out.1 := by
  simp [interp_imp, interp_ImpState, interp_GlobEnv, itreeS.interp_bind,
    itreeS.interp_state_bind, itreeS.map_bind, itreeS.bind_map]

@[rocq_alias interp_imp_tau]
theorem interp_imp_tau {T : Type u} (itr : itree (effs.{g} «Σ») T)
    (ge : GEnv.t.{g}) (le0 : lenv.{g}) :
    interp_imp («Σ» := «Σ») ge (Tau itr) le0 =
      Tau (interp_imp («Σ» := «Σ») ge itr le0) := by
  simp [interp_imp, interp_ImpState, interp_GlobEnv, itreeS.interp_tau,
    itreeS.interp_state_tau, itreeS.map_tau]

@[rocq_alias interp_imp_Ret]
theorem interp_imp_Ret {T : Type u} (ge : GEnv.t.{g}) (le0 : lenv.{g}) (v : T) :
    interp_imp («Σ» := «Σ») ge (Ret (E := effs.{g} «Σ») (R := T) v) le0 =
      Ret (E := crisE.{g} «Σ») (R := lenv.{g} × T) (le0, v) := by
  simp [interp_imp, interp_ImpState, interp_GlobEnv, itreeS.interp_ret,
    itreeS.interp_state_ret, itreeS.map_ret]

/-! ## Event rewrite lemmas

The event lemmas are the monomorphic counterparts of the Coq rewrites.  Lean's
event index forces `ULift` wrappers for `ImpState`/`GlobEnv` return payloads, but
the externally visible sequencing and tau structure follows the Coq baseline.
-/

private theorem interp_imp_core_trigger {T : Type (g+1)} (ge : GEnv.t.{g})
    (le0 : lenv.{g}) (ev : coreE.{g} T) :
    interp_imp («Σ» := «Σ») ge
        (trigger (E := coreE.{g}) (F := effs.{g} «Σ») T ev) le0 =
      v <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») T ev ;;
      Tau (Tau (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × T) (le0, v))) := by
  unfold interp_imp interp_ImpState interp_GlobEnv
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.interp_vis]
  unfold itreeS.case_sum1
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1
  simp only
  rw [itreeS.interp_state_bind]
  rw [itreeS.interp_state_vis]
  simp
  unfold LModTr.pure_state
  rw [itreeS.bind_bind]
  rw [itreeS.bind_bind]
  simp [itreeS.bind_ret_l]
  rw [itreeS.map_bind]
  apply congrArg
  funext v
  rw [itreeS.bind_tau]
  rw [itreeS.map_tau]
  rw [itreeS.interp_state_ret]
  rw [itreeS.bind_ret_l]
  rw [itreeS.interp_state_tau]
  rw [itreeS.interp_ret]
  rw [itreeS.interp_state_ret]
  rw [itreeS.map_tau]
  rw [itreeS.map_ret]

private theorem interp_imp_call_trigger {T : Type (g+1)} (ge : GEnv.t.{g})
    (le0 : lenv.{g}) (ev : callE.{g} T) :
    interp_imp («Σ» := «Σ») ge
        (trigger (E := callE.{g}) (F := effs.{g} «Σ») T ev) le0 =
      v <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») T ev ;;
      Tau (Tau (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × T) (le0, v))) := by
  unfold interp_imp interp_ImpState interp_GlobEnv
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.interp_vis]
  unfold itreeS.case_sum1
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1
  simp only
  rw [itreeS.interp_state_bind]
  rw [itreeS.interp_state_vis]
  simp
  unfold LModTr.pure_state
  rw [itreeS.bind_bind]
  rw [itreeS.bind_bind]
  simp [itreeS.bind_ret_l]
  rw [itreeS.map_bind]
  apply congrArg
  funext v
  rw [itreeS.bind_tau]
  rw [itreeS.map_tau]
  rw [itreeS.interp_state_ret]
  rw [itreeS.bind_ret_l]
  rw [itreeS.interp_state_tau]
  rw [itreeS.interp_ret]
  rw [itreeS.interp_state_ret]
  rw [itreeS.map_tau]
  rw [itreeS.map_ret]

private theorem interp_imp_state_triggerUB {T : Type u} (le0 : lenv.{g}) :
    ITree.map (fun out : liftLenv.{g} × T => (out.1.down, out.2))
      (interp_ImpState (eff := crisE.{g} «Σ») T
        (triggerUB (E := ImpState.{g} +' crisE.{g} «Σ») (A := T))
        (ULift.up le0 : liftLenv.{g})) =
      triggerUB (E := crisE.{g} «Σ») (A := lenv.{g} × T) := by
  unfold interp_ImpState triggerUB unwrapU impossibleU
  rw [itreeS.interp_state_bind]
  rw [itreeS.map_bind]
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.interp_state_vis]
  unfold itreeS.case_sum1 LModTr.pure_state
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1
  simp only
  rw [itreeS.bind_bind]
  rw [itreeS.bind_bind]
  apply congrArg
  funext h
  cases h.down.down

@[rocq_alias interp_imp_triggerUB]
theorem interp_imp_triggerUB {T : Type u} (ge : GEnv.t.{g}) (le0 : lenv.{g}) :
    interp_imp («Σ» := «Σ») ge (triggerUB (E := effs.{g} «Σ») (A := T)) le0 =
      triggerUB (E := crisE.{g} «Σ») (A := lenv.{g} × T) := by
  unfold triggerUB unwrapU impossibleU
  rw [interp_imp_bind]
  rw [interp_imp_core_trigger]
  rw [itreeS.bind_bind]
  apply congrArg
  funext h
  cases h.down.down

@[rocq_alias interp_imp_triggerUB_bind]
theorem interp_imp_triggerUB_bind {U : Type u} {T : Type v}
    (ge : GEnv.t.{g}) (le0 : lenv.{g})
    (ktr : U → itree (effs.{g} «Σ») T) :
    interp_imp («Σ» := «Σ») ge
        (x <- triggerUB (E := effs.{g} «Σ») (A := U) ;; ktr x) le0 =
      triggerUB (E := crisE.{g} «Σ») (A := lenv.{g} × T) := by
  rw [interp_imp_bind]
  rw [interp_imp_triggerUB]
  unfold triggerUB unwrapU
  rw [impossibleU_bind]

@[rocq_alias interp_imp_triggerNB]
theorem interp_imp_triggerNB {T : Type u} (ge : GEnv.t.{g}) (le0 : lenv.{g}) :
    interp_imp («Σ» := «Σ») ge (triggerNB (E := effs.{g} «Σ») (A := T)) le0 =
      triggerNB (E := crisE.{g} «Σ») (A := lenv.{g} × T) := by
  unfold triggerNB unwrapN impossibleN
  rw [interp_imp_bind]
  rw [interp_imp_core_trigger]
  rw [itreeS.bind_bind]
  apply congrArg
  funext h
  cases h.down.down

@[rocq_alias interp_imp_triggerNB_bind]
theorem interp_imp_triggerNB_bind {U : Type u} {T : Type v}
    (ge : GEnv.t.{g}) (le0 : lenv.{g})
    (ktr : U → itree (effs.{g} «Σ») T) :
    interp_imp («Σ» := «Σ») ge
        (x <- triggerNB (E := effs.{g} «Σ») (A := U) ;; ktr x) le0 =
      triggerNB (E := crisE.{g} «Σ») (A := lenv.{g} × T) := by
  rw [interp_imp_bind]
  rw [interp_imp_triggerNB]
  unfold triggerNB unwrapN
  rw [impossibleN_bind]

@[rocq_alias interp_imp_unwrapU]
theorem interp_imp_unwrapU {T : Type u} (x : Option T)
    (ge : GEnv.t.{g}) (le0 : lenv.{g}) :
    interp_imp («Σ» := «Σ») ge (unwrapU (E := effs.{g} «Σ») x) le0 =
      r <- unwrapU (E := crisE.{g} «Σ») x ;;
      Ret (E := crisE.{g} «Σ») (R := lenv.{g} × T) (le0, r) := by
  cases x with
  | none =>
      simpa [unwrapU, triggerUB, impossibleU_bind] using
        (interp_imp_triggerUB (T := T) (ge := ge) (le0 := le0) («Σ» := «Σ»))
  | some v =>
      simp [unwrapU, interp_imp_Ret, itreeS.bind_ret_l]

@[rocq_alias interp_imp_unwrapN]
theorem interp_imp_unwrapN {T : Type u} (x : Option T)
    (ge : GEnv.t.{g}) (le0 : lenv.{g}) :
    interp_imp («Σ» := «Σ») ge (unwrapN (E := effs.{g} «Σ») x) le0 =
      r <- unwrapN (E := crisE.{g} «Σ») x ;;
      Ret (E := crisE.{g} «Σ») (R := lenv.{g} × T) (le0, r) := by
  cases x with
  | none =>
      simpa [unwrapN, triggerNB, impossibleN_bind] using
        (interp_imp_triggerNB (T := T) (ge := ge) (le0 := le0) («Σ» := «Σ»))
  | some v =>
      simp [unwrapN, interp_imp_Ret, itreeS.bind_ret_l]

@[rocq_alias interp_imp_GetPtr]
theorem interp_imp_GetPtr (ge : GEnv.t.{g}) (le0 : lenv.{g}) (X : String) :
    interp_imp («Σ» := «Σ») ge
        (trigger (E := GlobEnv.{g}) (F := effs.{g} «Σ») (ULift.{g+1,g} val.{g})
          (GetPtr X)) le0 =
      r <- unwrapU (E := crisE.{g} «Σ») ((CEnv.load_genv ge).id2blk X) ;;
      Tau
        (Ret (E := crisE.{g} «Σ»)
          (R := lenv.{g} × ULift.{g+1,g} val.{g})
          (le0, ULift.up (Vptr (r, 0)))) := by
  unfold interp_imp interp_ImpState interp_GlobEnv
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.interp_vis]
  unfold itreeS.case_sum1
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inl1
  simp only
  simp [handle_GlobEnv]
  cases h : (CEnv.load_genv ge).id2blk X with
  | none =>
      simp [unwrapU]
      rw [itreeS.bind_bind]
      rw [impossibleU_bind]
      change ITree.map
          (fun out : liftLenv.{g} × ULift.{g+1,g} val.{g} => (out.1.down, out.2))
          (interp_ImpState (eff := crisE.{g} «Σ») (ULift.{g+1,g} val.{g})
            (triggerUB (E := ImpState.{g} +' crisE.{g} «Σ»)
              (A := ULift.{g+1,g} val.{g}))
            (ULift.up le0 : liftLenv.{g})) =
        r <- impossibleU (E := crisE.{g} «Σ») (A := mblock) ;;
        Tau
          (Ret (E := crisE.{g} «Σ»)
            (R := lenv.{g} × ULift.{g+1,g} val.{g})
            (le0, ULift.up (Vptr (r, 0))))
      rw [interp_imp_state_triggerUB]
      simp [triggerUB, unwrapU, impossibleU_bind]
  | some r =>
      simp [unwrapU, itreeS.bind_ret_l]
      rw [itreeS.interp_state_tau]
      rw [itreeS.interp_ret]
      rw [itreeS.interp_state_ret]
      rw [itreeS.map_tau]
      rw [itreeS.map_ret]

@[rocq_alias interp_imp_GetName]
theorem interp_imp_GetName (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : val.{g}) :
    interp_imp («Σ» := «Σ») ge
        (trigger (E := GlobEnv.{g}) (F := effs.{g} «Σ») (ULift.{g+1,0} String)
          (GetName x)) le0 =
      match x with
      | Vptr (n, 0) =>
          u <- unwrapU (E := crisE.{g} «Σ») ((CEnv.load_genv ge).blk2id n) ;;
          Tau
            (Ret (E := crisE.{g} «Σ»)
              (R := lenv.{g} × ULift.{g+1,0} String)
              (le0, ULift.up u))
      | _ =>
          triggerUB (E := crisE.{g} «Σ»)
            (A := lenv.{g} × ULift.{g+1,0} String) := by
  unfold interp_imp interp_ImpState interp_GlobEnv
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.interp_vis]
  unfold itreeS.case_sum1
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inl1
  simp only
  simp [handle_GlobEnv]
  cases x with
  | Vint n =>
      simp [triggerUB, unwrapU]
      rw [impossibleU_bind]
      change ITree.map
          (fun out : liftLenv.{g} × ULift.{g+1,0} String => (out.1.down, out.2))
          (interp_ImpState (eff := crisE.{g} «Σ») (ULift.{g+1,0} String)
            (triggerUB (E := ImpState.{g} +' crisE.{g} «Σ»)
              (A := ULift.{g+1,0} String))
            (ULift.up le0 : liftLenv.{g})) =
        triggerUB (E := crisE.{g} «Σ») (A := lenv.{g} × ULift.{g+1,0} String)
      exact interp_imp_state_triggerUB (T := ULift.{g+1,0} String) (le0 := le0)
  | Vundef =>
      simp [triggerUB, unwrapU]
      rw [impossibleU_bind]
      change ITree.map
          (fun out : liftLenv.{g} × ULift.{g+1,0} String => (out.1.down, out.2))
          (interp_ImpState (eff := crisE.{g} «Σ») (ULift.{g+1,0} String)
            (triggerUB (E := ImpState.{g} +' crisE.{g} «Σ»)
              (A := ULift.{g+1,0} String))
            (ULift.up le0 : liftLenv.{g})) =
        triggerUB (E := crisE.{g} «Σ») (A := lenv.{g} × ULift.{g+1,0} String)
      exact interp_imp_state_triggerUB (T := ULift.{g+1,0} String) (le0 := le0)
  | Vptr bo =>
      rcases bo with ⟨blk, ofs⟩
      by_cases hof : ofs = 0
      · simp [hof]
        cases h : (CEnv.load_genv ge).blk2id blk with
        | none =>
            simp [unwrapU]
            rw [itreeS.bind_bind]
            rw [impossibleU_bind]
            change ITree.map
                (fun out : liftLenv.{g} × ULift.{g+1,0} String => (out.1.down, out.2))
                (interp_ImpState (eff := crisE.{g} «Σ») (ULift.{g+1,0} String)
                  (triggerUB (E := ImpState.{g} +' crisE.{g} «Σ»)
                    (A := ULift.{g+1,0} String))
                  (ULift.up le0 : liftLenv.{g})) =
              u <- impossibleU (E := crisE.{g} «Σ») (A := String) ;;
              Tau
                (Ret (E := crisE.{g} «Σ»)
                  (R := lenv.{g} × ULift.{g+1,0} String)
                  (le0, ULift.up u))
            rw [interp_imp_state_triggerUB]
            simp [triggerUB, unwrapU, impossibleU_bind]
        | some u =>
            simp [unwrapU, itreeS.bind_ret_l]
            rw [itreeS.interp_state_tau]
            rw [itreeS.interp_ret]
            rw [itreeS.interp_state_ret]
            rw [itreeS.map_tau]
            rw [itreeS.map_ret]
      · simp [hof, triggerUB, unwrapU]
        rw [impossibleU_bind]
        change ITree.map
            (fun out : liftLenv.{g} × ULift.{g+1,0} String => (out.1.down, out.2))
            (interp_ImpState (eff := crisE.{g} «Σ») (ULift.{g+1,0} String)
              (triggerUB (E := ImpState.{g} +' crisE.{g} «Σ»)
                (A := ULift.{g+1,0} String))
              (ULift.up le0 : liftLenv.{g})) =
          triggerUB (E := crisE.{g} «Σ») (A := lenv.{g} × ULift.{g+1,0} String)
        exact interp_imp_state_triggerUB (T := ULift.{g+1,0} String) (le0 := le0)

@[rocq_alias interp_imp_GetVar]
theorem interp_imp_GetVar (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) :
    interp_imp («Σ» := «Σ») ge
        (trigger (E := ImpState.{g}) (F := effs.{g} «Σ») (ULift.{g+1,g} val.{g})
          (GetVar x)) le0 =
      r <- unwrapU (E := crisE.{g} «Σ») (alist_find x le0) ;;
      Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × ULift.{g+1,g} val.{g})
          (le0, ULift.up r))) := by
  unfold interp_imp interp_ImpState interp_GlobEnv
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.interp_vis]
  unfold itreeS.case_sum1
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1 itreeS.inl1
  simp only
  rw [itreeS.interp_state_bind]
  rw [itreeS.interp_state_vis]
  simp [handle_ImpState]
  rw [itreeS.bind_bind]
  rw [itreeS.bind_bind]
  simp [itreeS.bind_ret_l]
  rw [itreeS.map_bind]
  apply congrArg
  funext r
  rw [itreeS.bind_tau]
  rw [itreeS.map_tau]
  rw [itreeS.interp_state_ret]
  rw [itreeS.bind_ret_l]
  rw [itreeS.interp_state_tau]
  rw [itreeS.interp_ret]
  rw [itreeS.interp_state_ret]
  rw [itreeS.map_tau]
  rw [itreeS.map_ret]

@[rocq_alias interp_imp_SetVar]
theorem interp_imp_SetVar (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (v : val.{g}) :
    interp_imp («Σ» := «Σ») ge
        (trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
          (SetVar x v)) le0 =
      Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × EventUnit.{g})
          (alist_add x v le0, PUnit.unit))) := by
  unfold interp_imp interp_ImpState interp_GlobEnv
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.interp_vis]
  unfold itreeS.case_sum1
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1 itreeS.inl1
  simp only
  rw [itreeS.interp_state_bind]
  rw [itreeS.interp_state_vis]
  simp [handle_ImpState]
  rw [itreeS.bind_ret_l]
  rw [itreeS.bind_tau]
  rw [itreeS.map_tau]
  rw [itreeS.interp_state_ret]
  rw [itreeS.bind_ret_l]
  rw [itreeS.interp_state_tau]
  rw [itreeS.interp_ret]
  rw [itreeS.interp_state_ret]
  rw [itreeS.map_tau]
  rw [itreeS.map_ret]

@[rocq_alias interp_imp_ccallU]
theorem interp_imp_ccallU (ge : GEnv.t.{g}) (le0 : lenv.{g}) (f : String)
    (args : List val.{g}) :
    interp_imp («Σ» := «Σ») ge
        (ccallU (E := effs.{g} «Σ») (fnsig f imp_fun_t) args) le0 =
      vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
        (callE.Call.{g} f (args↑)) ;;
      Tau (Tau
        (v <- unwrapU (E := crisE.{g} «Σ») (Any.downcast (T := val.{g}) vret) ;;
         Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g}) (le0, v))) := by
  unfold ccallU
  rw [interp_imp_bind]
  rw [interp_imp_call_trigger]
  rw [itreeS.bind_bind]
  apply congrArg
  funext vret
  simp [itreeS.bind_tau, itreeS.bind_ret_l, interp_imp_unwrapU]

@[rocq_alias interp_imp_IO]
theorem interp_imp_IO (ge : GEnv.t.{g}) (le0 : lenv.{g})
    (I O : Type (g+1)) (f : String) (args : I) :
    interp_imp («Σ» := «Σ») ge
        (trigger (E := coreE.{g}) (F := effs.{g} «Σ») O
          (coreE.IO (O := I) (I := O) f args)) le0 =
      v <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») O
        (coreE.IO (O := I) (I := O) f args) ;;
      Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × O) (le0, v))) := by
  exact interp_imp_core_trigger (ge := ge) (le0 := le0)
    (ev := coreE.IO (O := I) (I := O) f args)

@[rocq_alias interp_imp_assume]
theorem interp_imp_assume (ge : GEnv.t.{g}) (le0 : lenv.{g}) (p : Prop) :
    interp_imp («Σ» := «Σ») ge (assume (E := effs.{g} «Σ») p) le0 =
      assume (E := crisE.{g} «Σ») p ;;;
      Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × Unit) (le0, ()))) := by
  unfold assume
  rw [interp_imp_bind]
  rw [interp_imp_core_trigger]
  rw [itreeS.bind_bind]
  rw [itreeS.bind_bind]
  apply congrArg
  funext h
  simp [itreeS.bind_tau, itreeS.bind_ret_l, interp_imp_Ret]

@[rocq_alias interp_imp_guarantee]
theorem interp_imp_guarantee (ge : GEnv.t.{g}) (le0 : lenv.{g}) (p : Prop) :
    interp_imp («Σ» := «Σ») ge (guarantee (E := effs.{g} «Σ») p) le0 =
      guarantee (E := crisE.{g} «Σ») p ;;;
      Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × Unit) (le0, ()))) := by
  unfold guarantee
  rw [interp_imp_bind]
  rw [interp_imp_core_trigger]
  rw [itreeS.bind_bind]
  rw [itreeS.bind_bind]
  apply congrArg
  funext h
  simp [itreeS.bind_tau, itreeS.bind_ret_l, interp_imp_Ret]

@[rocq_alias interp_modE_ext]
theorem interp_modE_ext {R : Type u} (ge : GEnv.t.{g})
    (itr0 itr1 : itree (effs.{g} «Σ») R) (le0 : lenv.{g}) :
    itr0 = itr1 → interp_imp («Σ» := «Σ») ge itr0 le0 =
      interp_imp («Σ» := «Σ») ge itr1 le0 := by
  intro h
  subst h
  rfl

/-! ## Expression rewrites -/

@[rocq_alias interp_imp_expr_Var]
theorem interp_imp_expr_Var (ge : GEnv.t.{g}) (le0 : lenv.{g}) (v : var) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Var v)) le0 =
      r <- unwrapU (E := crisE.{g} «Σ») (alist_find v le0) ;;
      Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g}) (le0, r))) := by
  rw [denote_expr_Var]
  rw [interp_imp_bind]
  rw [interp_imp_GetVar]
  rw [itreeS.bind_bind]
  apply congrArg
  funext r
  rw [itreeS.bind_tau]
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_expr_Lit]
theorem interp_imp_expr_Lit (ge : GEnv.t.{g}) (le0 : lenv.{g}) (n : Int) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Lit n)) le0 =
      Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g}) (le0, Vint n)) := by
  rw [denote_expr_Lit]
  rw [interp_imp_tau]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_expr_Eq]
theorem interp_imp_expr_Eq (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Eq a b)) le0 =
      out1 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») a) le0 ;;
      out2 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») b) out1.1 ;;
      (if wf_val out1.2 && wf_val out2.2 then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      match out1.2, out2.2 with
      | Vint lv, Vint rv =>
          Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
            (out2.1, if lv = rv then Vint 1 else Vint 0)
      | _, _ =>
          triggerUB (E := crisE.{g} «Σ») (A := lenv.{g} × val.{g}) := by
  rw [denote_expr_Eq]
  change interp_imp («Σ» := «Σ») ge
      (l <- denote_expr (eff := effs.{g} «Σ») a ;;
       r <- denote_expr (eff := effs.{g} «Σ») b ;;
       (if wf_val l && wf_val r then
          Ret (E := effs.{g} «Σ») (R := Unit) ()
        else
          triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
       match l, r with
       | Vint lv, Vint rv =>
           Ret (E := effs.{g} «Σ») (R := val.{g})
            (if lv = rv then Vint 1 else Vint 0)
       | _, _ =>
           triggerUB (E := effs.{g} «Σ») (A := val.{g})) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out1
  rw [interp_imp_bind]
  apply congrArg
  funext out2
  rw [interp_imp_bind]
  cases h : (wf_val out1.2 && wf_val out2.2) <;> simp
  · rw [interp_imp_triggerUB]
    simp [triggerUB, unwrapU, impossibleU_bind]
  · rw [interp_imp_Ret]
    simp [itreeS.bind_ret_l]
    cases out1.2 <;> cases out2.2 <;>
      simp [interp_imp_Ret, interp_imp_triggerUB]

@[rocq_alias interp_imp_expr_Lt]
theorem interp_imp_expr_Lt (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Lt a b)) le0 =
      out1 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») a) le0 ;;
      out2 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») b) out1.1 ;;
      (if wf_val out1.2 && wf_val out2.2 then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      match out1.2, out2.2 with
      | Vint lv, Vint rv =>
          Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
            (out2.1, if lv < rv then Vint 1 else Vint 0)
      | _, _ =>
          triggerUB (E := crisE.{g} «Σ») (A := lenv.{g} × val.{g}) := by
  rw [denote_expr_Lt]
  change interp_imp («Σ» := «Σ») ge
      (l <- denote_expr (eff := effs.{g} «Σ») a ;;
       r <- denote_expr (eff := effs.{g} «Σ») b ;;
       (if wf_val l && wf_val r then
          Ret (E := effs.{g} «Σ») (R := Unit) ()
        else
          triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
       match l, r with
       | Vint lv, Vint rv =>
           Ret (E := effs.{g} «Σ») (R := val.{g})
            (if lv < rv then Vint 1 else Vint 0)
       | _, _ =>
           triggerUB (E := effs.{g} «Σ») (A := val.{g})) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out1
  rw [interp_imp_bind]
  apply congrArg
  funext out2
  rw [interp_imp_bind]
  cases h : (wf_val out1.2 && wf_val out2.2) <;> simp
  · rw [interp_imp_triggerUB]
    simp [triggerUB, unwrapU, impossibleU_bind]
  · rw [interp_imp_Ret]
    simp [itreeS.bind_ret_l]
    cases out1.2 <;> cases out2.2 <;>
      simp [interp_imp_Ret, interp_imp_triggerUB]

@[rocq_alias interp_imp_expr_Plus]
theorem interp_imp_expr_Plus (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Plus a b)) le0 =
      out1 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») a) le0 ;;
      out2 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») b) out1.1 ;;
      u <- unwrapU (E := crisE.{g} «Σ») (vadd out1.2 out2.2) ;;
      Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g}) (out2.1, u) := by
  rw [denote_expr_Plus]
  change interp_imp («Σ» := «Σ») ge
      (l <- denote_expr (eff := effs.{g} «Σ») a ;;
       r <- denote_expr (eff := effs.{g} «Σ») b ;;
       u <- unwrapU (E := effs.{g} «Σ») (vadd l r) ;;
       Ret (E := effs.{g} «Σ») (R := val.{g}) u) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out1
  rw [interp_imp_bind]
  apply congrArg
  funext out2
  rw [interp_imp_bind]
  rw [interp_imp_unwrapU]
  rw [itreeS.bind_bind]
  apply congrArg
  funext u
  rw [itreeS.bind_ret_l]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_expr_Minus]
theorem interp_imp_expr_Minus (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Minus a b)) le0 =
      out1 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») a) le0 ;;
      out2 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») b) out1.1 ;;
      u <- unwrapU (E := crisE.{g} «Σ») (vsub out1.2 out2.2) ;;
      Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g}) (out2.1, u) := by
  rw [denote_expr_Minus]
  change interp_imp («Σ» := «Σ») ge
      (l <- denote_expr (eff := effs.{g} «Σ») a ;;
       r <- denote_expr (eff := effs.{g} «Σ») b ;;
       u <- unwrapU (E := effs.{g} «Σ») (vsub l r) ;;
       Ret (E := effs.{g} «Σ») (R := val.{g}) u) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out1
  rw [interp_imp_bind]
  apply congrArg
  funext out2
  rw [interp_imp_bind]
  rw [interp_imp_unwrapU]
  rw [itreeS.bind_bind]
  apply congrArg
  funext u
  rw [itreeS.bind_ret_l]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_expr_Mult]
theorem interp_imp_expr_Mult (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : expr) :
    interp_imp («Σ» := «Σ») ge (denote_expr (eff := effs.{g} «Σ») (Mult a b)) le0 =
      out1 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») a) le0 ;;
      out2 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») b) out1.1 ;;
      u <- unwrapU (E := crisE.{g} «Σ») (vmul out1.2 out2.2) ;;
      Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g}) (out2.1, u) := by
  rw [denote_expr_Mult]
  change interp_imp («Σ» := «Σ») ge
      (l <- denote_expr (eff := effs.{g} «Σ») a ;;
       r <- denote_expr (eff := effs.{g} «Σ») b ;;
       u <- unwrapU (E := effs.{g} «Σ») (vmul l r) ;;
       Ret (E := effs.{g} «Σ») (R := val.{g}) u) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out1
  rw [interp_imp_bind]
  apply congrArg
  funext out2
  rw [interp_imp_bind]
  rw [interp_imp_unwrapU]
  rw [itreeS.bind_bind]
  apply congrArg
  funext u
  rw [itreeS.bind_ret_l]
  rw [interp_imp_Ret]

/-! ## Statement rewrites -/

@[rocq_alias interp_imp_Skip]
theorem interp_imp_Skip (ge : GEnv.t.{g}) (le0 : lenv.{g}) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») Skip) le0 =
      Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g}) (le0, Vundef)) := by
  rw [denote_stmt_Skip]
  rw [interp_imp_tau]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_Assign]
theorem interp_imp_Assign (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (e : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Assign x e)) le0 =
      out <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») e) le0 ;;
      Tau (Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
          (alist_add x out.2 out.1, Vundef)))) := by
  rw [denote_stmt_Assign]
  change interp_imp («Σ» := «Σ») ge
      (v <- denote_expr (eff := effs.{g} «Σ») e ;;
       trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g} (SetVar x v) ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out
  rw [interp_imp_bind]
  rw [interp_imp_SetVar]
  rw [itreeS.bind_tau]
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  rw [interp_imp_tau]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_Seq]
theorem interp_imp_Seq (ge : GEnv.t.{g}) (le0 : lenv.{g}) (a b : stmt) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Seq a b)) le0 =
      Tau
        (out <- interp_imp («Σ» := «Σ») ge
          (denote_stmt (eff := effs.{g} «Σ») a) le0 ;;
        interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») b) out.1) := by
  rw [denote_stmt_Seq]
  rw [interp_imp_tau]
  congr
  change interp_imp («Σ» := «Σ») ge
      (denote_stmt (eff := effs.{g} «Σ») a ;;;
       denote_stmt (eff := effs.{g} «Σ») b) le0 = _
  rw [interp_imp_bind]

@[rocq_alias interp_imp_If]
theorem interp_imp_If (ge : GEnv.t.{g}) (le0 : lenv.{g}) (i : expr) (t e : stmt) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (If i t e)) le0 =
      out <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») i) le0 ;;
      (if wf_val out.2 then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      b <- unwrapU (E := crisE.{g} «Σ») (is_true out.2) ;;
      Tau
        (if b then
          interp_imp («Σ» := «Σ») ge
            (denote_stmt (eff := effs.{g} «Σ») t) out.1
        else
          interp_imp («Σ» := «Σ») ge
            (denote_stmt (eff := effs.{g} «Σ») e) out.1) := by
  rw [denote_stmt_If]
  change interp_imp («Σ» := «Σ») ge
      (v <- denote_expr (eff := effs.{g} «Σ») i ;;
       (if wf_val v then
          Ret (E := effs.{g} «Σ») (R := Unit) ()
        else
          triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
       b <- unwrapU (E := effs.{g} «Σ») (is_true v) ;;
       Tau (if b then denote_stmt (eff := effs.{g} «Σ») t
        else denote_stmt (eff := effs.{g} «Σ») e)) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out
  rw [interp_imp_bind]
  cases h : wf_val out.2 <;> simp
  · rw [interp_imp_triggerUB]
    simp [triggerUB, unwrapU, impossibleU_bind]
  · rw [interp_imp_Ret]
    simp [itreeS.bind_ret_l]
    rw [interp_imp_bind]
    rw [interp_imp_unwrapU]
    rw [itreeS.bind_bind]
    apply congrArg
    funext b
    rw [itreeS.bind_ret_l]
    rw [interp_imp_tau]
    cases b <;> rfl

@[rocq_alias interp_imp_AddrOf]
theorem interp_imp_AddrOf (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x X : String) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (AddrOf x X)) le0 =
      r <- unwrapU (E := crisE.{g} «Σ») ((CEnv.load_genv ge).id2blk X) ;;
      Tau (Tau (Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
          (alist_add x (Vptr (r, 0)) le0, Vundef))))) := by
  rw [denote_stmt_AddrOf]
  change interp_imp («Σ» := «Σ») ge
      (v <- trigger (E := GlobEnv.{g}) (F := effs.{g} «Σ») (ULift.{g+1,g} val.{g})
          (GetPtr X) ;;
       trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
          (SetVar x v.down) ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 = _
  rw [interp_imp_bind]
  rw [interp_imp_GetPtr]
  rw [itreeS.bind_bind]
  apply congrArg
  funext r
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  rw [interp_imp_bind]
  rw [interp_imp_SetVar]
  rw [itreeS.bind_tau]
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  rw [interp_imp_tau]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_Malloc]
theorem interp_imp_Malloc (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (se : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Malloc x se)) le0 =
      out <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») se) le0 ;;
      vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
        (callE.Call.{g} (fn_name MemHdr.alloc.{g}) ([out.2]↑)) ;;
      Tau (Tau
        (v <- unwrapU (E := crisE.{g} «Σ») (Any.downcast (T := val.{g}) vret) ;;
         Tau (Tau (Tau
          (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
            (alist_add x v out.1, Vundef)))))) := by
  rw [denote_stmt_Malloc]
  change interp_imp («Σ» := «Σ») ge
      (s <- denote_expr (eff := effs.{g} «Σ») se ;;
       v <- ccallU (E := effs.{g} «Σ») MemHdr.alloc.{g} [s] ;;
       trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g} (SetVar x v) ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out
  rw [interp_imp_bind]
  unfold MemHdr.alloc
  rw [interp_imp_ccallU]
  rw [itreeS.bind_bind]
  apply congrArg
  funext vret
  rw [itreeS.bind_tau]
  rw [itreeS.bind_tau]
  apply congrArg (fun tr => Tau (Tau tr))
  rw [itreeS.bind_bind]
  apply congrArg
  funext v
  rw [itreeS.bind_ret_l]
  rw [interp_imp_bind]
  rw [interp_imp_SetVar]
  rw [itreeS.bind_tau]
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  rw [interp_imp_tau]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_Free]
theorem interp_imp_Free (ge : GEnv.t.{g}) (le0 : lenv.{g}) (pe : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Free pe)) le0 =
      out <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») pe) le0 ;;
      vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
        (callE.Call.{g} (fn_name MemHdr.free.{g}) ([out.2]↑)) ;;
      Tau (Tau
        (v <- unwrapU (E := crisE.{g} «Σ») (Any.downcast (T := val.{g}) vret) ;;
         Tau
          (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g}) (out.1, Vundef)))) := by
  rw [denote_stmt_Free]
  change interp_imp («Σ» := «Σ») ge
      (p <- denote_expr (eff := effs.{g} «Σ») pe ;;
       ccallU (E := effs.{g} «Σ») MemHdr.free.{g} [p] ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out
  rw [interp_imp_bind]
  unfold MemHdr.free
  rw [interp_imp_ccallU]
  rw [itreeS.bind_bind]
  apply congrArg
  funext vret
  rw [itreeS.bind_tau]
  rw [itreeS.bind_tau]
  apply congrArg (fun tr => Tau (Tau tr))
  rw [itreeS.bind_bind]
  apply congrArg
  funext v
  rw [itreeS.bind_ret_l]
  rw [interp_imp_tau]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_Load]
theorem interp_imp_Load (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (pe : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Load x pe)) le0 =
      out <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») pe) le0 ;;
      (if wf_val out.2 then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
        (callE.Call.{g} (fn_name MemHdr.load.{g}) ([out.2]↑)) ;;
      Tau (Tau
        (v <- unwrapU (E := crisE.{g} «Σ») (Any.downcast (T := val.{g}) vret) ;;
         Tau (Tau (Tau
          (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
            (alist_add x v out.1, Vundef)))))) := by
  rw [denote_stmt_Load]
  change interp_imp («Σ» := «Σ») ge
      (p <- denote_expr (eff := effs.{g} «Σ») pe ;;
       (if wf_val p then
          Ret (E := effs.{g} «Σ») (R := Unit) ()
        else
          triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
       v <- ccallU (E := effs.{g} «Σ») MemHdr.load.{g} [p] ;;
       trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g} (SetVar x v) ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out
  rw [interp_imp_bind]
  cases h : wf_val out.2 <;> simp
  · rw [interp_imp_triggerUB]
    simp [triggerUB, unwrapU, impossibleU_bind]
  · rw [interp_imp_Ret]
    simp [itreeS.bind_ret_l]
    rw [interp_imp_bind]
    unfold MemHdr.load
    rw [interp_imp_ccallU]
    rw [itreeS.bind_bind]
    apply congrArg
    funext vret
    rw [itreeS.bind_tau]
    rw [itreeS.bind_tau]
    apply congrArg (fun tr => Tau (Tau tr))
    rw [itreeS.bind_bind]
    apply congrArg
    funext v
    rw [itreeS.bind_ret_l]
    rw [interp_imp_bind]
    rw [interp_imp_SetVar]
    rw [itreeS.bind_tau]
    rw [itreeS.bind_tau]
    rw [itreeS.bind_ret_l]
    rw [interp_imp_tau]
    rw [interp_imp_Ret]

@[rocq_alias interp_imp_Store]
theorem interp_imp_Store (ge : GEnv.t.{g}) (le0 : lenv.{g}) (pe ve : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Store pe ve)) le0 =
      out1 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») pe) le0 ;;
      (if wf_val out1.2 then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      out2 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») ve) out1.1 ;;
      vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
        (callE.Call.{g} (fn_name MemHdr.store.{g}) ([out1.2, out2.2]↑)) ;;
      Tau (Tau
        (_v <- unwrapU (E := crisE.{g} «Σ») (Any.downcast (T := val.{g}) vret) ;;
         Tau
          (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g}) (out2.1, Vundef)))) := by
  rw [denote_stmt_Store]
  change interp_imp («Σ» := «Σ») ge
      (p <- denote_expr (eff := effs.{g} «Σ») pe ;;
       (if wf_val p then
          Ret (E := effs.{g} «Σ») (R := Unit) ()
        else
          triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
       v <- denote_expr (eff := effs.{g} «Σ») ve ;;
       ccallU (E := effs.{g} «Σ») MemHdr.store.{g} [p, v] ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out1
  rw [interp_imp_bind]
  cases h : wf_val out1.2 <;> simp
  · rw [interp_imp_triggerUB]
    simp [triggerUB, unwrapU, impossibleU_bind]
  · rw [interp_imp_Ret]
    simp [itreeS.bind_ret_l]
    rw [interp_imp_bind]
    apply congrArg
    funext out2
    rw [interp_imp_bind]
    unfold MemHdr.store
    rw [interp_imp_ccallU]
    rw [itreeS.bind_bind]
    apply congrArg
    funext vret
    rw [itreeS.bind_tau]
    rw [itreeS.bind_tau]
    apply congrArg (fun tr => Tau (Tau tr))
    rw [itreeS.bind_bind]
    apply congrArg
    funext v
    rw [itreeS.bind_ret_l]
    rw [interp_imp_tau]
    rw [interp_imp_Ret]

@[rocq_alias interp_imp_Cmp]
theorem interp_imp_Cmp (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (ae be : expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (Cmp x ae be)) le0 =
      out1 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») ae) le0 ;;
      out2 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») be) out1.1 ;;
      (if wf_val out1.2 && wf_val out2.2 then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
        (callE.Call.{g} (fn_name MemHdr.cmp.{g}) ([out1.2, out2.2]↑)) ;;
      Tau (Tau
        (v <- unwrapU (E := crisE.{g} «Σ») (Any.downcast (T := val.{g}) vret) ;;
         Tau (Tau (Tau
          (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
            (alist_add x v out2.1, Vundef)))))) := by
  rw [denote_stmt_Cmp]
  change interp_imp («Σ» := «Σ») ge
      (a <- denote_expr (eff := effs.{g} «Σ») ae ;;
       b <- denote_expr (eff := effs.{g} «Σ») be ;;
       (if wf_val a && wf_val b then
          Ret (E := effs.{g} «Σ») (R := Unit) ()
        else
          triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
       v <- ccallU (E := effs.{g} «Σ») MemHdr.cmp.{g} [a, b] ;;
       trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g} (SetVar x v) ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 = _
  rw [interp_imp_bind]
  apply congrArg
  funext out1
  rw [interp_imp_bind]
  apply congrArg
  funext out2
  rw [interp_imp_bind]
  cases h : (wf_val out1.2 && wf_val out2.2) <;> simp
  · rw [interp_imp_triggerUB]
    simp [triggerUB, unwrapU, impossibleU_bind]
  · rw [interp_imp_Ret]
    simp [itreeS.bind_ret_l]
    rw [interp_imp_bind]
    unfold MemHdr.cmp
    rw [interp_imp_ccallU]
    rw [itreeS.bind_bind]
    apply congrArg
    funext vret
    rw [itreeS.bind_tau]
    rw [itreeS.bind_tau]
    apply congrArg (fun tr => Tau (Tau tr))
    rw [itreeS.bind_bind]
    apply congrArg
    funext v
    rw [itreeS.bind_ret_l]
    rw [interp_imp_bind]
    rw [interp_imp_SetVar]
    rw [itreeS.bind_tau]
    rw [itreeS.bind_tau]
    rw [itreeS.bind_ret_l]
    rw [interp_imp_tau]
    rw [interp_imp_Ret]

@[rocq_alias interp_imp_Call_args]
theorem interp_imp_Call_args (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x f : String)
    (args : List expr) :
    interp_imp («Σ» := «Σ») ge
      (eval_args <- denote_exprs (eff := effs.{g} «Σ») args ;;
       v <- ccallU (E := effs.{g} «Σ») (fnsig f imp_fun_t) eval_args ;;
       trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g} (SetVar x v) ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 =
      out <- interp_imp («Σ» := «Σ») ge
        (denote_exprs (eff := effs.{g} «Σ») args) le0 ;;
      vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
        (callE.Call.{g} f (out.2↑)) ;;
      Tau (Tau
        (v <- unwrapU (E := crisE.{g} «Σ») (Any.downcast (T := val.{g}) vret) ;;
         Tau (Tau (Tau
          (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
            (alist_add x v out.1, Vundef)))))) := by
  rw [interp_imp_bind]
  apply congrArg
  funext out
  rw [interp_imp_bind]
  rw [interp_imp_ccallU]
  rw [itreeS.bind_bind]
  apply congrArg
  funext vret
  rw [itreeS.bind_tau]
  rw [itreeS.bind_tau]
  apply congrArg (fun tr => Tau (Tau tr))
  rw [itreeS.bind_bind]
  apply congrArg
  funext v
  rw [itreeS.bind_ret_l]
  rw [interp_imp_bind]
  rw [interp_imp_SetVar]
  rw [itreeS.bind_tau]
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  rw [interp_imp_tau]
  rw [interp_imp_Ret]

@[rocq_alias interp_imp_CallFun]
theorem interp_imp_CallFun (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x f : String)
    (args : List expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (CallFun x f args)) le0 =
      (if call_ban f then
        triggerUB (E := crisE.{g} «Σ») (A := Unit)
      else
        Ret (E := crisE.{g} «Σ») (R := Unit) ()) ;;;
      out <- interp_imp («Σ» := «Σ») ge
        (denote_exprs (eff := effs.{g} «Σ») args) le0 ;;
      vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
        (callE.Call.{g} f (out.2↑)) ;;
      Tau (Tau
        (v <- unwrapU (E := crisE.{g} «Σ») (Any.downcast (T := val.{g}) vret) ;;
         Tau (Tau (Tau
          (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
            (alist_add x v out.1, Vundef)))))) := by
  rw [denote_stmt_CallFun]
  change interp_imp («Σ» := «Σ») ge
      ((if call_ban f then
          triggerUB (E := effs.{g} «Σ») (A := Unit)
        else
          Ret (E := effs.{g} «Σ») (R := Unit) ()) ;;;
       eval_args <- denote_exprs (eff := effs.{g} «Σ») args ;;
       v <- ccallU (E := effs.{g} «Σ») (fnsig f imp_fun_t) eval_args ;;
       trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g} (SetVar x v) ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 = _
  rw [interp_imp_bind]
  cases h : call_ban f <;> simp
  · rw [interp_imp_Ret]
    simp [itreeS.bind_ret_l]
    rw [interp_imp_Call_args]
  · rw [interp_imp_triggerUB]
    simp [triggerUB, unwrapU, impossibleU_bind]

@[rocq_alias interp_imp_CallPtr]
theorem interp_imp_CallPtr (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x : var) (e : expr)
    (args : List expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (CallPtr x e args)) le0 =
      (if (match e with | Var _ => true | _ => false) then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      out1 <- interp_imp («Σ» := «Σ») ge
        (denote_expr (eff := effs.{g} «Σ») e) le0 ;;
      match out1.2 with
      | Vptr (n, 0) =>
          f <- unwrapU (E := crisE.{g} «Σ») ((CEnv.load_genv ge).blk2id n) ;;
          Tau
            (out2 <- interp_imp («Σ» := «Σ») ge
              (denote_exprs (eff := effs.{g} «Σ») args) out1.1 ;;
             vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ») Any.t.{g}
              (callE.Call.{g} f (out2.2↑)) ;;
             Tau (Tau
              (v <- unwrapU (E := crisE.{g} «Σ») (Any.downcast (T := val.{g}) vret) ;;
               Tau (Tau (Tau
                (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
                  (alist_add x v out2.1, Vundef)))))))
      | _ => triggerUB (E := crisE.{g} «Σ») (A := lenv.{g} × val.{g}) := by
  rw [denote_stmt_CallPtr]
  rw [interp_imp_bind]
  cases e with
  | Var pv =>
      simp
      rw [interp_imp_Ret]
      simp [itreeS.bind_ret_l]
      change interp_imp («Σ» := «Σ») ge
          (pv0 <- denote_expr (eff := effs.{g} «Σ») (Var pv) ;;
           fn <- trigger (E := GlobEnv.{g}) (F := effs.{g} «Σ») (ULift.{g+1,0} String)
              (GetName pv0) ;;
           eval_args <- denote_exprs (eff := effs.{g} «Σ») args ;;
           v <- ccallU (E := effs.{g} «Σ») (fnsig fn.down imp_fun_t) eval_args ;;
           trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g} (SetVar x v) ;;;
           Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 = _
      rw [interp_imp_bind]
      apply congrArg
      funext out1
      rw [interp_imp_bind]
      rw [interp_imp_GetName]
      cases out1.2 with
      | Vint n =>
          simp [triggerUB, unwrapU, impossibleU_bind]
      | Vundef =>
          simp [triggerUB, unwrapU, impossibleU_bind]
      | Vptr bo =>
          rcases bo with ⟨blk, ofs⟩
          by_cases hof : ofs = 0
          · simp [hof]
            cases hname : (CEnv.load_genv ge).blk2id blk with
            | none =>
                simp [unwrapU, impossibleU_bind]
            | some fn =>
                simp [unwrapU, itreeS.bind_ret_l]
                rw [itreeS.bind_tau]
                rw [itreeS.bind_ret_l]
                rw [interp_imp_Call_args]
                simp [unwrapU]
          · simp [hof, triggerUB, unwrapU, impossibleU_bind]
  | Lit n =>
      simp
      rw [interp_imp_triggerUB]
      simp [triggerUB, unwrapU, impossibleU_bind]
  | Eq a b =>
      simp
      rw [interp_imp_triggerUB]
      simp [triggerUB, unwrapU, impossibleU_bind]
  | Lt a b =>
      simp
      rw [interp_imp_triggerUB]
      simp [triggerUB, unwrapU, impossibleU_bind]
  | Plus a b =>
      simp
      rw [interp_imp_triggerUB]
      simp [triggerUB, unwrapU, impossibleU_bind]
  | Minus a b =>
      simp
      rw [interp_imp_triggerUB]
      simp [triggerUB, unwrapU, impossibleU_bind]
  | Mult a b =>
      simp
      rw [interp_imp_triggerUB]
      simp [triggerUB, unwrapU, impossibleU_bind]

@[rocq_alias interp_imp_IO_args]
theorem interp_imp_IO_args (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x f : String)
    (args : List expr) :
    interp_imp («Σ» := «Σ») ge
      (eval_args <- denote_exprs (eff := effs.{g} «Σ») args ;;
       (if eval_args.all (fun v => match v with | Vint _ => true | _ => false) then
          Ret (E := effs.{g} «Σ») (R := Unit) ()
        else
          triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
       let eval_zs : List Int :=
        eval_args.map (fun v => match v with | Vint z => z | _ => 0)
       (if eval_zs.all intrange_64 then
          Ret (E := effs.{g} «Σ») (R := Unit) ()
        else
          triggerUB (E := effs.{g} «Σ») (A := Unit)) ;;;
       v <- trigger (E := coreE.{g}) (F := effs.{g} «Σ») Z.{g+1}
        (coreE.IO (O := List Z.{g+1}) (I := Z.{g+1}) f
          (eval_zs.map zOfInt)) ;;
       trigger (E := ImpState.{g}) (F := effs.{g} «Σ») EventUnit.{g}
        (SetVar x (Vint v.down)) ;;;
       Tau (Ret (E := effs.{g} «Σ») (R := val.{g}) Vundef)) le0 =
      out <- interp_imp («Σ» := «Σ») ge
        (denote_exprs (eff := effs.{g} «Σ») args) le0 ;;
      (if out.2.all (fun v => match v with | Vint _ => true | _ => false) then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      let eval_zs : List Int :=
        out.2.map (fun v => match v with | Vint z => z | _ => 0)
      (if eval_zs.all intrange_64 then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      v <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») Z.{g+1}
        (coreE.IO (O := List Z.{g+1}) (I := Z.{g+1}) f
          (eval_zs.map zOfInt)) ;;
      Tau (Tau (Tau (Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
          (alist_add x (Vint v.down) out.1, Vundef)))))) := by
  rw [interp_imp_bind]
  apply congrArg
  funext out
  rw [interp_imp_bind]
  split
  · rename_i hvals
    rw [interp_imp_Ret]
    simp [itreeS.bind_ret_l]
    rw [interp_imp_bind]
    split
    · rename_i hrange
      rw [interp_imp_Ret]
      simp [itreeS.bind_ret_l]
      rw [interp_imp_bind]
      rw [interp_imp_IO]
      rw [itreeS.bind_bind]
      apply congrArg
      funext v
      rw [itreeS.bind_tau]
      rw [itreeS.bind_tau]
      rw [itreeS.bind_ret_l]
      rw [interp_imp_bind]
      rw [interp_imp_SetVar]
      rw [itreeS.bind_tau]
      rw [itreeS.bind_tau]
      rw [itreeS.bind_ret_l]
      rw [interp_imp_tau]
      rw [interp_imp_Ret]
    · rename_i hrange
      rw [interp_imp_triggerUB]
      simp [triggerUB, unwrapU, impossibleU_bind]
  · rename_i hvals
    rw [interp_imp_triggerUB]
    simp [triggerUB, unwrapU, impossibleU_bind]

@[rocq_alias interp_imp_CallSys]
theorem interp_imp_CallSys (ge : GEnv.t.{g}) (le0 : lenv.{g}) (x f : String)
    (args : List expr) :
    interp_imp («Σ» := «Σ») ge (denote_stmt (eff := effs.{g} «Σ») (CallSys x f args)) le0 =
      sig <- unwrapU (E := crisE.{g} «Σ») (alist_find f syscalls) ;;
      (if sig = args.length then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      out <- interp_imp («Σ» := «Σ») ge
        (denote_exprs (eff := effs.{g} «Σ») args) le0 ;;
      (if out.2.all (fun v => match v with | Vint _ => true | _ => false) then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      let eval_zs : List Int :=
        out.2.map (fun v => match v with | Vint z => z | _ => 0)
      (if eval_zs.all intrange_64 then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      v <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») Z.{g+1}
        (coreE.IO (O := List Z.{g+1}) (I := Z.{g+1}) f
          (eval_zs.map zOfInt)) ;;
      Tau (Tau (Tau (Tau (Tau
        (Ret (E := crisE.{g} «Σ») (R := lenv.{g} × val.{g})
          (alist_add x (Vint v.down) out.1, Vundef)))))) := by
  rw [denote_stmt_CallSys]
  rw [interp_imp_bind]
  rw [interp_imp_unwrapU]
  rw [itreeS.bind_bind]
  apply congrArg
  funext sig
  rw [itreeS.bind_ret_l]
  rw [interp_imp_bind]
  split
  · rename_i hlen
    rw [interp_imp_Ret]
    simp only [itreeS.bind_ret_l]
    exact interp_imp_IO_args (ge := ge) (le0 := le0) (x := x) (f := f) (args := args)
  · rename_i hlen
    rw [interp_imp_triggerUB]
    simp [triggerUB, unwrapU, impossibleU_bind]

@[rocq_alias unfold_eval_imp]
theorem unfold_eval_imp (ge : GEnv.t.{g}) (fparams fvars : List var) (fbody : stmt)
    (args : List val.{g}) :
    vret <- eval_imp («Σ» := «Σ») ge (mk_function fparams fvars fbody) args ;;
      Ret (E := crisE.{g} «Σ») (R := Any.t.{g}) (vret↑) =
    vret <-
      (let vars := fvars ++ ["return", "_"]
       let params := fparams
       (if (decide (params ++ vars).Nodup) then
          Ret (E := crisE.{g} «Σ») (R := Unit) ()
        else
          triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
       match init_args params args (init_lenv vars) with
       | some iargs =>
           x_ <- interp_imp («Σ» := «Σ») ge
             (Tau
               (denote_stmt (eff := effs.{g} «Σ») fbody ;;;
                retv <- denote_expr (eff := effs.{g} «Σ») (Var "return") ;;
                Ret (E := effs.{g} «Σ») (R := val.{g}) retv)) iargs ;;
           let (_, retv) := x_
           Ret (E := crisE.{g} «Σ») (R := val.{g}) retv
       | none => triggerUB (E := crisE.{g} «Σ») (A := val.{g})) ;;
    Ret (E := crisE.{g} «Σ») (R := Any.t.{g}) (vret↑) := by
  unfold eval_imp
  rfl

@[rocq_alias unfold_eval_imp_only]
theorem unfold_eval_imp_only (ge : GEnv.t.{g}) (f : function) (args : List val.{g}) :
    eval_imp («Σ» := «Σ») ge f args =
      let vars := f.fn_vars ++ ["return", "_"]
      let params := f.fn_params
      (if (decide (params ++ vars).Nodup) then
        Ret (E := crisE.{g} «Σ») (R := Unit) ()
      else
        triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
      match init_args params args (init_lenv vars) with
      | some iargs =>
          x_ <- interp_imp («Σ» := «Σ») ge
            (Tau
              (denote_stmt (eff := effs.{g} «Σ») f.fn_body ;;;
               retv <- denote_expr (eff := effs.{g} «Σ») (Var "return") ;;
               Ret (E := effs.{g} «Σ») (R := val.{g}) retv)) iargs ;;
          let (_, retv) := x_
          Ret (E := crisE.{g} «Σ») (R := val.{g}) retv
      | none => triggerUB (E := crisE.{g} «Σ») (A := val.{g}) := by
  unfold eval_imp
  rfl

end PROOFS

end

end CRIS
