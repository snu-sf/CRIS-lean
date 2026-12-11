/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.ImpPrelude
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemHeader
public import CRIS.Modules.LModTr
public import CRIS.Modules.Sp
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # The IMP language

Lean port of `sequential/imp_system/imp/Imp.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

/-! ## Global-environment lookup helpers -/

@[rocq_alias _find_idx]
def _find_idx {A : Type u} (f : A → Bool) : List A → Nat → Option (Nat × A)
  | [], _ => none
  | hd :: tl, acc =>
      if f hd then some (acc, hd) else _find_idx f tl (acc + 1)

@[rocq_alias find_idx]
def find_idx {A : Type u} (f : A → Bool) (l : List A) : Option (Nat × A) :=
  _find_idx f l 0

private theorem _find_idx_add {A : Type u} (f : A → Bool) (l : List A) (acc k : Nat) :
    _find_idx f l (acc + k) =
      (_find_idx f l acc).map (fun p => (p.1 + k, p.2)) := by
  induction l generalizing acc with
  | nil => simp [_find_idx]
  | cons hd tl ih =>
      simp [_find_idx]
      split
      · simp
      · have hacc : (acc + k) + 1 = (acc + 1) + k := by omega
        rw [hacc, ih]

@[rocq_alias find_idx_red]
theorem find_idx_red {A : Type u} (f : A → Bool) (l : List A) :
    find_idx f l =
      match l with
      | [] => none
      | hd :: tl =>
          if f hd then some (0, hd)
          else
            match find_idx f tl with
            | some (n, a) => some (n + 1, a)
            | none => none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      simp [find_idx, _find_idx]
      split
      · rfl
      · rw [_find_idx_add f tl 0 1]
        cases _find_idx f tl 0 <;> simp

private theorem find_idx_some_get? {A : Type u} (f : A → Bool) {l : List A}
    {idx : Nat} {a : A} (FIND : find_idx f l = some (idx, a)) :
    l[idx]? = some a ∧ f a = true := by
  induction l generalizing idx with
  | nil =>
      simp [find_idx, _find_idx] at FIND
  | cons hd tl ih =>
      rw [find_idx_red] at FIND
      by_cases hhd : f hd = true
      · simp [hhd] at FIND
        rcases FIND with ⟨rfl, rfl⟩
        simp [hhd]
      · have hhd_false : f hd = false := Bool.eq_false_iff.mpr hhd
        simp [hhd_false] at FIND
        cases hfind : find_idx f tl with
        | none =>
            simp [hfind] at FIND
        | some p =>
            rcases p with ⟨idx', a'⟩
            simp [hfind] at FIND
            rcases FIND with ⟨rfl, rfl⟩
            have htail := ih hfind
            simp [htail.1, htail.2]

private theorem find_idx_key_of_get? {l : List (String × Any.t.{g})}
    {idx : Nat} {id : String} {defn : Any.t.{g}}
    (ND : (l.map Prod.fst).Nodup)
    (GET : l[idx]? = some (id, defn)) :
    find_idx (fun p : String × Any.t.{g} => decide (id = p.1)) l =
      some (idx, (id, defn)) := by
  induction l generalizing idx with
  | nil =>
      simp at GET
  | cons hd tl ih =>
      cases idx with
      | zero =>
          simp at GET
          subst hd
          rw [find_idx_red]
          simp
      | succ idx =>
          simp at GET
          have NDtl : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp ND).2
          have hfind := ih NDtl GET
          have hne : id ≠ hd.1 := by
            intro heq
            have hmem_pair : (id, defn) ∈ tl :=
              List.mem_iff_getElem?.mpr ⟨idx, GET⟩
            have hmem_key : id ∈ tl.map Prod.fst :=
              List.mem_map.mpr ⟨(id, defn), hmem_pair, rfl⟩
            exact (List.nodup_cons.mp ND).1 (by simpa [heq] using hmem_key)
          rw [find_idx_red]
          simp [hne, hfind]

namespace CEnv

@[rocq_alias CEnv.t]
structure t where
  blk2id : mblock → Option String
  id2blk : String → Option mblock

@[rocq_alias CEnv.wf]
def wf (genve : t) : Prop :=
  ∀ id blk, genve.id2blk id = some blk ↔ genve.blk2id blk = some id

@[irreducible, rocq_alias CEnv.load_genv]
def load_genv (genv : GEnv.t.{g}) : t :=
  { blk2id := fun blk => (genv[blk]?).map Prod.fst
    id2blk := fun id =>
      (find_idx (fun p : String × Any.t.{g} => decide (id = p.1)) genv).map Prod.fst }

instance instCoeGEnvCEnv : Coe (GEnv.t.{g}) t where
  coe := load_genv

@[rocq_alias CEnv.load_genv_wf]
theorem load_genv_wf (genv : GEnv.t.{g}) (WF : GEnv.wf genv) :
    wf (load_genv genv) := by
  intro id blk
  constructor
  · intro H
    unfold load_genv at H ⊢
    simp only at H ⊢
    cases hfind : find_idx (fun p : String × Any.t.{g} => decide (id = p.1)) genv with
    | none => simp [hfind] at H
    | some p =>
        rcases p with ⟨idx, pair⟩
        simp [hfind] at H
        subst blk
        have hidx := find_idx_some_get? (fun p : String × Any.t.{g} => decide (id = p.1))
          (l := genv) hfind
        have hid : pair.1 = id := by
          exact of_decide_eq_true hidx.2 |>.symm
        subst id
        simp [hidx.1]
  · intro H
    unfold load_genv at H ⊢
    simp only at H ⊢
    cases hget : genv[blk]? with
    | none => simp [hget] at H
    | some pair =>
        simp [hget] at H
        subst id
        have hfind := find_idx_key_of_get? (l := genv) (idx := blk)
          (id := pair.1) (defn := pair.2) WF hget
        simp [hfind]

@[rocq_alias CEnv.incl_env]
def incl_env (genv0 : GEnv.t.{g}) (genvenv : t) : Prop :=
  ∀ gn gd, (gn, gd) ∈ genv0 → ∃ blk, genvenv.id2blk gn = some blk

@[rocq_alias CEnv.incl_incl_env]
theorem incl_incl_env (genv0 genv1 : GEnv.t.{g}) (WF : GEnv.wf genv1)
    (INCL : ∀ x, x ∈ genv0 → x ∈ genv1) :
    incl_env genv0 (load_genv genv1) := by
  intro gn gd IN
  have hmem : (gn, gd) ∈ genv1 := INCL (gn, gd) IN
  rcases List.mem_iff_getElem?.mp hmem with ⟨blk, hget⟩
  refine ⟨blk, ?_⟩
  unfold load_genv
  simp only
  have hfind := find_idx_key_of_get? (l := genv1) (idx := blk)
    (id := gn) (defn := gd) WF hget
  simp [hfind]

@[rocq_alias CEnv.in_env_in_genv]
theorem in_env_in_genv (genv : GEnv.t.{g}) (blk : mblock) (symb : String)
    (WF : GEnv.wf genv)
    (FIND : (load_genv genv).blk2id blk = some symb) :
    ∃ «def», (symb, «def») ∈ genv := by
  unfold load_genv at FIND
  simp only at FIND
  cases hget : genv[blk]? with
  | none => simp [hget] at FIND
  | some pair =>
      simp [hget] at FIND
      subst symb
      exact ⟨pair.2, List.mem_iff_getElem?.mpr ⟨blk, hget⟩⟩

@[rocq_alias CEnv.in_genv_in_env]
theorem in_genv_in_env (genv : GEnv.t.{g}) («def» : Any.t.{g}) (symb : String)
    (WF : GEnv.wf genv)
    (IN : (symb, «def») ∈ genv) :
    ∃ blk, (load_genv genv).blk2id blk = some symb := by
  rcases List.mem_iff_getElem?.mp IN with ⟨blk, hget⟩
  refine ⟨blk, ?_⟩
  unfold load_genv
  simp [hget]

@[rocq_alias CEnv.env_range_some]
theorem env_range_some (genv : GEnv.t.{g}) (blk : mblock)
    (WF : GEnv.wf genv)
    (BLKRANGE : blk < genv.length) :
    ∃ symb, (load_genv genv).blk2id blk = some symb := by
  let pair := genv[blk]
  have hget : genv[blk]? = some pair :=
    List.getElem?_eq_some_iff.mpr ⟨BLKRANGE, rfl⟩
  refine ⟨pair.1, ?_⟩
  unfold load_genv
  simp [hget]

@[rocq_alias CEnv.env_found_range]
theorem env_found_range (genv : GEnv.t.{g}) (symb : String) (blk : mblock)
    (WF : GEnv.wf genv)
    (FOUND : (load_genv genv).id2blk symb = some blk) :
    blk < genv.length := by
  unfold load_genv at FOUND
  simp only at FOUND
  cases hfind : find_idx (fun p : String × Any.t.{g} => decide (symb = p.1)) genv with
  | none => simp [hfind] at FOUND
  | some p =>
      rcases p with ⟨idx, pair⟩
      simp [hfind] at FOUND
      subst blk
      have hidx := find_idx_some_get? (fun p : String × Any.t.{g} => decide (symb = p.1))
        (l := genv) hfind
      exact (List.getElem?_eq_some_iff.mp hidx.1).1

end CEnv

/-! ## Function-block specs -/

@[rocq_alias fb_has_spec_in]
inductive fb_has_spec_in {«Σ» : GRA.{g+1}} (genvenv : GEnv.t.{g})
    (stb : specmap.{g} «Σ») (fb : mblock) (fsp : fspec.{g} «Σ») : Prop where
  | fb_has_spec_in_intro (fn : String)
      (FBLOCK : (CEnv.load_genv genvenv).blk2id fb = some fn)
      (SPEC : fn_has_spec_in stb fn fsp)

/-! ## Syntax -/

@[rocq_alias var]
abbrev var := String

@[rocq_alias expr]
inductive expr : Type where
  | Var (_ : var)
  | Lit (_ : Int)
  | Eq (_ _ : expr)
  | Lt (_ _ : expr)
  | Plus (_ _ : expr)
  | Minus (_ _ : expr)
  | Mult (_ _ : expr)
  deriving DecidableEq, Inhabited, Repr

export expr (Var Lit Eq Lt Plus Minus Mult)

@[rocq_alias stmt]
inductive stmt : Type where
  | Skip
  | Assign (x : var) (e : expr)
  | Seq (a b : stmt)
  | If (i : expr) (t e : stmt)
  | CallFun (x : var) (f : String) (args : List expr)
  | CallPtr (x : var) (p : expr) (args : List expr)
  | CallSys (x : var) (f : String) (args : List expr)
  | AddrOf (x : var) (X : String)
  | Malloc (x : var) (s : expr)
  | Free (p : expr)
  | Load (x : var) (p : expr)
  | Store (p : expr) (v : expr)
  | Cmp (x : var) (a : expr) (b : expr)
  deriving DecidableEq, Inhabited, Repr

export stmt (Skip Assign Seq If CallFun CallPtr CallSys AddrOf Malloc Free Load Store Cmp)

@[rocq_alias function]
structure function where
  fn_params : List var
  fn_vars : List var
  fn_body : stmt
  deriving Inhabited, Repr

@[rocq_alias mk_function]
abbrev mk_function (fn_params fn_vars : List var) (fn_body : stmt) : function :=
  { fn_params, fn_vars, fn_body }

@[rocq_alias call_ban]
def call_ban (f : String) : Bool :=
  decide (f = fn_name MemHdr.alloc.{0}) ||
  decide (f = fn_name MemHdr.free.{0}) ||
  decide (f = fn_name MemHdr.load.{0}) ||
  decide (f = fn_name MemHdr.store.{0}) ||
  decide (f = fn_name MemHdr.cmp.{0})

@[irreducible, rocq_alias syscalls]
def syscalls : List (String × Nat) :=
  [("print", 1), ("scan", 0)]

/-! ## Program records -/

@[rocq_alias extVars]
abbrev extVars := List String

@[rocq_alias extFuns]
abbrev extFuns := List (String × Nat)

@[rocq_alias progVars]
abbrev progVars.{g} := List (String × Z.{g})

@[rocq_alias progFuns]
abbrev progFuns := List (String × function)

def program_public (ext_vars : extVars) (ext_funs : extFuns)
    (prog_vars : progVars.{g}) (prog_funs : progFuns) : List String :=
  let sys := syscalls.map Prod.fst
  let evs := ext_vars
  let efs := ext_funs.map Prod.fst
  let ivs := prog_vars.map Prod.fst
  let ifs := prog_funs.map Prod.fst
  sys ++ evs ++ efs ++ ivs ++ ifs

def program_defs (prog_vars : progVars.{g}) (prog_funs : progFuns) :
    List (String × gdef.{g}) :=
  let fs := prog_funs.map (fun p => (p.1, Gfun))
  let vs := prog_vars.map (fun p => (p.1, Gvar p.2))
  (fs ++ vs).filter (fun p => ! call_ban p.1)

@[rocq_alias program]
structure program.{g} where
  ext_vars : extVars
  ext_funs : extFuns
  prog_vars : progVars.{g}
  prog_funs : progFuns
  «public» : List String := program_public ext_vars ext_funs prog_vars prog_funs
  defs : List (String × gdef.{g}) := program_defs prog_vars prog_funs
  deriving Inhabited, Repr

@[rocq_alias mk_program]
abbrev mk_program (ext_vars : extVars) (ext_funs : extFuns)
    (prog_vars : progVars.{g}) (prog_funs : progFuns)
    («public» : List String := program_public ext_vars ext_funs prog_vars prog_funs)
    (defs : List (String × gdef.{g}) := program_defs prog_vars prog_funs) : program.{g} :=
  { ext_vars, ext_funs, prog_vars, prog_funs, «public», defs }

/-! ## Semantics -/

@[rocq_alias ImpState]
inductive ImpState.{g} : CRIS.iEvent.{g} where
  | GetVar (x : var) : ImpState (ULift.{g+1,g} val.{g})
  | SetVar (x : var) (v : val.{g}) : ImpState EventUnit.{g}

export ImpState (GetVar SetVar)

@[rocq_alias GlobEnv]
inductive GlobEnv.{g} : CRIS.iEvent.{g} where
  | GetPtr (x : String) : GlobEnv (ULift.{g+1,g} val.{g})
  | GetName (p : val.{g}) : GlobEnv (ULift.{g+1,0} String)

export GlobEnv (GetPtr GetName)

section Denote

variable {eff : CRIS.iEvent.{g}}
variable [GlobEnv.{g} -< eff] [ImpState.{g} -< eff]
variable [callE.{g} -< eff] [coreE.{g} -< eff] [pgE.{g} -< eff]

@[rocq_alias denote_expr]
def denote_expr : expr → itree eff val.{g}
  | Var v =>
      u <- trigger (E := ImpState.{g}) (F := eff) (ULift.{g+1,g} val.{g})
        (GetVar v) ;;
      Ret (E := eff) (R := val.{g}) u.down
  | Lit n => Tau (Ret (E := eff) (R := val.{g}) (Vint n))
  | Eq a b => do
      let l ← denote_expr a
      let r ← denote_expr b
      (if wf_val l && wf_val r then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      match l, r with
      | Vint lv, Vint rv =>
          Ret (E := eff) (R := val.{g}) (if lv = rv then Vint 1 else Vint 0)
      | _, _ => triggerUB (E := eff) (A := val.{g})
  | Lt a b => do
      let l ← denote_expr a
      let r ← denote_expr b
      (if wf_val l && wf_val r then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      match l, r with
      | Vint lv, Vint rv =>
          Ret (E := eff) (R := val.{g}) (if lv < rv then Vint 1 else Vint 0)
      | _, _ => triggerUB (E := eff) (A := val.{g})
  | Plus a b => do
      let l ← denote_expr a
      let r ← denote_expr b
      let u ← (vadd l r)?
      Ret (E := eff) (R := val.{g}) u
  | Minus a b => do
      let l ← denote_expr a
      let r ← denote_expr b
      let u ← (vsub l r)?
      Ret (E := eff) (R := val.{g}) u
  | Mult a b => do
      let l ← denote_expr a
      let r ← denote_expr b
      let u ← (vmul l r)?
      Ret (E := eff) (R := val.{g}) u

@[rocq_alias is_true]
def is_true : val.{g} → Option Bool
  | Vint n => some (if n = 0 then false else true)
  | _ => none

@[rocq_alias denote_exprs_acc]
def denote_exprs_acc : List expr → List val.{g} →
    itree eff (List val.{g})
  | [], acc => Ret (E := eff) (R := List val.{g}) acc
  | e :: s, acc => do
      let v ← denote_expr e
      denote_exprs_acc s (acc ++ [v])

@[rocq_alias denote_exprs]
def denote_exprs : List expr → itree eff (List val.{g})
  | [] => Ret (E := eff) (R := List val.{g}) []
  | e :: s => do
      let v ← denote_expr e
      let vs ← denote_exprs s
      Ret (E := eff) (R := List val.{g}) (v :: vs)

@[rocq_alias denote_stmt]
def denote_stmt : stmt → itree eff val.{g}
  | Skip => Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | Assign x e => do
      let v ← denote_expr e
      trigger (E := ImpState.{g}) (F := eff) EventUnit.{g} (SetVar x v) ;;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | Seq a b =>
      Tau (do
        let _ ← denote_stmt a
        denote_stmt b)
  | If i t e => do
      let v ← denote_expr i
      (if wf_val v then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      b <- unwrapU (E := eff) (is_true v) ;;
      Tau (if b then denote_stmt t else denote_stmt e)
  | CallFun x f args =>
      (if call_ban f then
        triggerUB (E := eff) (A := Unit)
      else
        Ret (E := eff) (R := Unit) ()) ;;;
      eval_args <- denote_exprs args ;;
      v <- ccallU (E := eff) (fnsig f imp_fun_t) eval_args ;;
      trigger (E := ImpState.{g}) (F := eff) EventUnit.{g} (SetVar x v) ;;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | CallPtr x e args =>
      (if (match e with | Var _ => true | _ => false) then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      p <- denote_expr e ;;
      f <- trigger (E := GlobEnv.{g}) (F := eff) (ULift.{g+1,0} String) (GetName p) ;;
      eval_args <- denote_exprs args ;;
      v <- ccallU (E := eff) (fnsig f.down imp_fun_t) eval_args ;;
      trigger (E := ImpState.{g}) (F := eff) EventUnit.{g} (SetVar x v) ;;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | CallSys x f args =>
      sig <- unwrapU (E := eff) (alist_find f syscalls) ;;
      (if sig = args.length then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      eval_args <- denote_exprs args ;;
      (if eval_args.all (fun v => match v with | Vint _ => true | _ => false) then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      let eval_zs : List Int :=
        eval_args.map (fun v => match v with | Vint z => z | _ => 0)
      (if eval_zs.all intrange_64 then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      v <- trigger (E := coreE.{g}) (F := eff) Z.{g+1}
        (coreE.IO (O := List Z.{g+1}) (I := Z.{g+1}) f (eval_zs.map zOfInt)) ;;
      trigger (E := ImpState.{g}) (F := eff) EventUnit.{g}
        (SetVar x (Vint v.down)) ;;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | AddrOf x X =>
      v <- trigger (E := GlobEnv.{g}) (F := eff) (ULift.{g+1,g} val.{g}) (GetPtr X) ;;
      trigger (E := ImpState.{g}) (F := eff) EventUnit.{g} (SetVar x v.down) ;;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | Malloc x se => do
      let s ← denote_expr se
      let v ← ccallU (E := eff) MemHdr.alloc.{g} [s]
      trigger (E := ImpState.{g}) (F := eff) EventUnit.{g} (SetVar x v) ;;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | Free pe =>
      p <- denote_expr pe ;;
      t <- ccallU (E := eff) MemHdr.free.{g} [p] ;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | Load x pe => do
      let p ← denote_expr pe
      (if wf_val p then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      v <- ccallU (E := eff) MemHdr.load.{g} [p] ;;
      trigger (E := ImpState.{g}) (F := eff) EventUnit.{g} (SetVar x v) ;;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | Store pe ve =>
      p <- denote_expr pe ;;
      (if wf_val p then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      v <- denote_expr ve ;;
      t <- ccallU (E := eff) MemHdr.store.{g} [p, v] ;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)
  | Cmp x ae be => do
      let a ← denote_expr ae
      let b ← denote_expr be
      (if wf_val a && wf_val b then
        Ret (E := eff) (R := Unit) ()
      else
        triggerUB (E := eff) (A := Unit)) ;;;
      v <- ccallU (E := eff) MemHdr.cmp.{g} [a, b] ;;
      trigger (E := ImpState.{g}) (F := eff) EventUnit.{g} (SetVar x v) ;;;
      Tau (Ret (E := eff) (R := val.{g}) Vundef)

end Denote

/-! ## Interpretation -/

section Interp

@[rocq_alias effs]
abbrev effs.{g} («Σ» : GRA.{g+1}) : CRIS.iEvent.{g} :=
  GlobEnv.{g} +' ImpState.{g} +' crisE.{g} «Σ»

@[rocq_alias handle_GlobEnv]
def handle_GlobEnv {eff : CRIS.iEvent.{g}} [coreE.{g} -< eff] (ge : GEnv.t.{g}) :
    GlobEnv.{g} ~> itree eff :=
  fun _ ev =>
    match ev with
    | GlobEnv.GetPtr X =>
        r <- unwrapU (E := eff) ((CEnv.load_genv ge).id2blk X) ;;
        Ret (E := eff) (R := ULift.{g+1,g} val.{g}) (ULift.up (Vptr (r, 0)))
    | GlobEnv.GetName p =>
        match p with
        | Vptr (n, 0) =>
            x <- unwrapU (E := eff) ((CEnv.load_genv ge).blk2id n) ;;
            Ret (E := eff) (R := ULift.{g+1,0} String) (ULift.up x)
        | _ => triggerUB (E := eff) (A := ULift.{g+1,0} String)

@[rocq_alias interp_GlobEnv]
def interp_GlobEnv {eff : CRIS.iEvent.{g}} [coreE.{g} -< eff] (ge : GEnv.t.{g}) :
    (R : Type r) → itree (GlobEnv.{g} +' eff) R → itree eff R :=
  itreeS.interp
    (itreeS.case_sum1
      (handle_GlobEnv (eff := eff) ge)
      itreeS.trigger)

@[rocq_alias lenv]
abbrev lenv.{g} := alist var val.{g}

@[rocq_alias liftLenv]
abbrev liftLenv.{g} : Type (g+1) :=
  ULift.{g+1,g} lenv.{g}

@[rocq_alias handle_ImpState]
def handle_ImpState {eff : CRIS.iEvent.{g}} [coreE.{g} -< eff] :
    ImpState.{g} ~> Monads.stateT liftLenv.{g} (itree eff) :=
  fun _ ev le =>
    match ev with
    | ImpState.GetVar x =>
        r <- unwrapU (E := eff) (alist_find x le.down) ;;
        Ret (E := eff) (R := liftLenv.{g} × ULift.{g+1,g} val.{g}) (le, ULift.up r)
    | ImpState.SetVar x v =>
        Ret (E := eff) (R := liftLenv.{g} × EventUnit.{g})
          (ULift.up (alist_add x v le.down), PUnit.unit)

@[rocq_alias interp_ImpState]
def interp_ImpState {eff : CRIS.iEvent.{g}} [coreE.{g} -< eff] :
    (R : Type r) → itree (ImpState.{g} +' eff) R →
        Monads.stateT liftLenv.{g} (itree eff) R :=
  itreeS.interp_state
    (itreeS.case_sum1
      (handle_ImpState (eff := eff))
      LModTr.pure_state)

variable {«Σ» : GRA.{g+1}}

@[rocq_alias interp_imp]
def interp_imp (ge : GEnv.t.{g}) {R : Type r} :
    itree (effs.{g} «Σ») R → Monads.stateT lenv.{g} (itree (crisE.{g} «Σ»)) R :=
  fun itr le =>
    ITree.map (fun out => (out.1.down, out.2))
      (interp_ImpState (eff := crisE.{g} «Σ») R
        (interp_GlobEnv (eff := ImpState.{g} +' crisE.{g} «Σ») ge R itr)
        (ULift.up le : liftLenv.{g}))

@[rocq_alias init_lenv]
def init_lenv : List var → lenv.{g}
  | [] => []
  | x :: t => (x, Vundef) :: init_lenv t

@[rocq_alias init_args]
def init_args : List var → List val.{g} → lenv.{g} → Option lenv.{g}
  | [], [], acc => some acc
  | x :: part, v :: argt, acc => init_args part argt (alist_add x v acc)
  | _, _, _ => none

@[rocq_alias init_args_prop]
theorem init_args_prop (params : List var) (args : List val.{g}) (acc le : lenv.{g})
    (INITSOME : init_args params args acc = some le) :
    params.length = args.length := by
  induction params generalizing args acc with
  | nil =>
      cases args <;> simp [init_args] at INITSOME ⊢
  | cons x params ih =>
      cases args with
      | nil => simp [init_args] at INITSOME
      | cons v args =>
          simp [init_args] at INITSOME
          exact congrArg Nat.succ (ih args (alist_add x v acc) INITSOME)

@[rocq_alias eval_imp]
def eval_imp (ge : GEnv.t.{g}) (f : function) (args : List val.{g}) :
    itree (crisE.{g} «Σ») val.{g} :=
  let vars := f.fn_vars ++ ["return", "_"]
  let params := f.fn_params
  (if (decide (params ++ vars).Nodup) then
    Ret (E := crisE.{g} «Σ») (R := Unit) ()
  else
    triggerUB (E := crisE.{g} «Σ») (A := Unit)) ;;;
  match init_args params args (init_lenv vars) with
  | some iargs => do
      let (_, retv) ← interp_imp («Σ» := «Σ») ge
        (Tau (do
          let _ ← denote_stmt (eff := effs.{g} «Σ») f.fn_body
          let retv ← denote_expr (eff := effs.{g} «Σ») (Var "return")
          Ret (E := effs.{g} «Σ») (R := val.{g}) retv))
        iargs
      Ret (E := crisE.{g} «Σ») (R := val.{g}) retv
  | none => triggerUB (E := crisE.{g} «Σ») (A := val.{g})

end Interp

end

end CRIS
