/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.StatePredicate
public import CRIS.Modules.Mod
public import CRIS.Modules.ModTr
public import CRIS.Simulations.LSim.LSim
public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Simulations.MSim.MSim
public import CRIS.IrisCompat.Algebra.BigOp
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Adequacy of module simulation

Lean port of `theories/simulations/msim/MSimAdequacy.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section MSIM_ADEQUACY_DEFINITIONS

universe g

variable {«Σ» : GRA.{g+1}}

@[rocq_alias own_upd_in_middle]
theorem own_upd_in_middle
    (mr_src mr_tgt ctx fmr fmr0 state_res : GRAUR «Σ»)
    (UPD : (Own mr_src : iProp «Σ») ⊢
      iprop(|==> Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt)))
    (FMR : (Own fmr : iProp «Σ») ⊢ iprop(|==> Own fmr0)) :
    (Own mr_src : iProp «Σ») ⊢
      iprop(|==> Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr0) state_res) mr_tgt)) := by
  rw [Own_op, Own_op, Own_op] at UPD
  iintro H
  imod UPD $$ H with ⟨⟨⟨CTX, FMRown⟩, STATE⟩, MRT⟩
  imod FMR $$ FMRown with FMRown
  imodintro
  rw [Own_op, Own_op, Own_op]
  iframe

@[rocq_alias map_Forall_is_Some_mjoin_None]
private theorem map_Forall_is_Some_mjoin_None
    (m : GMap key (Option (Any.t.{g}))) (k : key)
    (WF : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true) m)
    (NONE : (PartialMap.get? m k).join = none) :
    PartialMap.get? m k = none := by
  cases LOOK : PartialMap.get? m k with
  | none => rfl
  | some v =>
      cases v with
      | none =>
          have SOME := WF k none LOOK
          simp at SOME
      | some v => simp [LOOK] at NONE

@[rocq_alias ctx_sem]
def ctx_sem (ctx : List (GRAUR «Σ»)) : GRAUR «Σ» :=
  ([^ Discrete.CMRA.op list] r ∈ ctx, r)

variable [stateGS «Σ»]

@[rocq_alias interp_inv]
inductive interp_inv (Ist : iProp «Σ») :
    List (GRAUR «Σ») → lstateT.{g} (GRAUR «Σ») ×
      lstateT.{g} (GRAUR «Σ») → Prop where
  | interp_inv_intro
      (ctx : List (GRAUR «Σ»))
      (mr_src mr_tgt : GRAUR «Σ»)
      (st_src st_tgt : GMap key (Option (Any.t.{g})))
      (mr state_res : GRAUR «Σ»)
      (WF : ✓ mr_src)
      (MRS : (Own mr_src : iProp «Σ») ⊢
        iprop(|==> Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx) mr) state_res) mr_tgt)))
      (MR : (Own mr : iProp «Σ») ⊢ iprop(|==> Ist))
      (STATE : (Own state_res : iProp «Σ») ⊢
        iprop(|==> (SI_src st_src ∗ SI_tgt st_tgt)))
      (NODUPS : FinMap.map_Forall
        (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_src)
      (NODUPT : FinMap.map_Forall
        (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_tgt) :
      interp_inv Ist ctx ((st_src, mr_src), (st_tgt, mr_tgt))

@[rocq_alias IstWorld]
def IstWorld (Ist : iProp «Σ») : LWorld.{g,g+1} (GRAUR «Σ») where
  world := GRAUR «Σ»
  winit := Discrete.CMRA.unit
  wf := interp_inv Ist
  wle := Eq
  wle_refl := fun _ => rfl
  wle_trans := fun _ _ _ hxy hyz => Eq.trans hxy hyz

@[rocq_alias ctx_set]
def ctx_set (my_tid : Nat) (ctx : List (GRAUR «Σ»)) (r : GRAUR «Σ») :
    List (GRAUR «Σ») :=
  ctx.set my_tid r

@[rocq_alias ctx_add]
def ctx_add (my_tid : Nat) (ctx : List (GRAUR «Σ»)) (r : GRAUR «Σ») :
    List (GRAUR «Σ») :=
  ctx_set my_tid ctx (Discrete.CMRA.op (ctx[my_tid]?.getD Discrete.CMRA.unit) r)

@[rocq_alias ctx_set_sem]
theorem ctx_set_sem
    (my_tid : Nat) (ctx : List (GRAUR «Σ»)) (r r' : GRAUR «Σ»)
    (IN : my_tid < ctx.length) :
    ctx_sem (ctx_set my_tid ctx (Discrete.CMRA.op r r')) =
      Discrete.CMRA.op (ctx_sem (ctx_set my_tid ctx r)) r' := by
  induction ctx generalizing my_tid r r' with
  | nil => cases IN
  | cons x xs IH =>
      cases my_tid with
      | zero =>
          simp only [ctx_sem, ctx_set, List.set_cons_zero,
            Iris.Algebra.BigOpL.bigOpL_cons]
          calc
            Discrete.CMRA.op (Discrete.CMRA.op r r') (Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => x) xs) =
                Discrete.CMRA.op r (Discrete.CMRA.op r'
                  (Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => x) xs)) := Discrete.CMRA.assoc.symm
            _ = Discrete.CMRA.op r (Discrete.CMRA.op
                (Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => x) xs) r') := by
              exact congrArg (Discrete.CMRA.op r) Discrete.CMRA.comm
            _ = Discrete.CMRA.op
                (Discrete.CMRA.op r (Iris.Algebra.bigOpL Discrete.CMRA.op (fun _ x => x) xs)) r' :=
              Discrete.CMRA.assoc
      | succ my_tid =>
          simp only [ctx_sem, ctx_set, List.set_cons_succ,
            Iris.Algebra.BigOpL.bigOpL_cons]
          change Discrete.CMRA.op x (ctx_sem (ctx_set my_tid xs (Discrete.CMRA.op r r'))) =
            Discrete.CMRA.op (Discrete.CMRA.op x (ctx_sem (ctx_set my_tid xs r))) r'
          rw [IH my_tid r r' (by simpa using IN)]
          exact Discrete.CMRA.assoc

@[rocq_alias ctx_add_sem]
theorem ctx_add_sem
    (my_tid : Nat) (ctx : List (GRAUR «Σ»)) (r : GRAUR «Σ»)
    (IN : my_tid < ctx.length) :
    ctx_sem (ctx_add my_tid ctx r) = Discrete.CMRA.op (ctx_sem ctx) r := by
  have SOME : ∃ mine, ctx[my_tid]? = some mine :=
    Iris.Std.List.lookup_lt_is_Some_2 (l := ctx) (i := my_tid) IN
  rcases SOME with ⟨mine, LOOK⟩
  have SET : ctx_set my_tid ctx mine = ctx := by
    have GET : ctx[my_tid] = mine := by
      have LOOK' := List.getElem?_eq_getElem (Iris.Std.List.lookup_lt_Some LOOK)
      rw [LOOK] at LOOK'
      exact Option.some.inj LOOK'.symm
    unfold ctx_set
    simpa [GET] using List.set_getElem_self (Iris.Std.List.lookup_lt_Some LOOK)
  unfold ctx_add
  simpa [LOOK, SET] using ctx_set_sem my_tid ctx mine r IN

@[rocq_alias le_mine_in]
theorem le_mine_in
    {Ist : iProp «Σ»} (my_tid : Nat)
    (ctx0 ctx : List (GRAUR «Σ»))
    (CTXLE : le_mine (IstWorld Ist) my_tid ctx0 ctx)
    (IN : my_tid < ctx0.length) :
    my_tid < ctx.length := by
  rcases CTXLE with ⟨LENGTH, LOOK⟩
  exact Nat.lt_of_lt_of_le IN LENGTH

@[rocq_alias ctx_set_le_others]
theorem ctx_set_le_others
    {Ist : iProp «Σ»} (my_tid : Nat)
    (ctx : List (GRAUR «Σ»)) (r : GRAUR «Σ») :
    le_others (IstWorld Ist) my_tid ctx (ctx_set my_tid ctx r) := by
  constructor
  · unfold ctx_set
    exact List.length_set.symm
  · intro i NE
    unfold ctx_set
    have NE' : my_tid ≠ i := Ne.symm NE
    exact (List.getElem?_set_ne NE').symm

@[rocq_alias ctx_le_mine_sem]
theorem ctx_le_mine_sem
    {Ist : iProp «Σ»} (my_tid : Nat)
    (w0 w1 : List (GRAUR «Σ»))
    (IN : my_tid < w0.length)
    (LE : le_mine (IstWorld Ist) my_tid w0 w1) :
    ctx_sem w1 =
      ctx_sem (ctx_set my_tid w1 (w0[my_tid]?.getD Discrete.CMRA.unit)) := by
  rcases LE with ⟨LENGTH, LOOKUP⟩
  have SOME : ∃ mine, w0[my_tid]? = some mine :=
    Iris.Std.List.lookup_lt_is_Some_2 (l := w0) (i := my_tid) IN
  rcases SOME with ⟨mine, LOOK⟩
  rcases LOOKUP mine LOOK with ⟨mine', LOOK', EQ⟩
  subst mine'
  have SET : ctx_set my_tid w1 mine = w1 := by
    rcases List.getElem?_eq_some_iff.mp LOOK' with ⟨IN', GET⟩
    unfold ctx_set
    rw [← GET]
    exact List.set_getElem_self IN'
  simp [LOOK, SET]

private theorem msim_adequacy_call_entry
    (my_tid : Nat) (ctx : List (GRAUR «Σ»))
    (mr_src mr_tgt fmr ist frame state_res : GRAUR «Σ»)
    (IN : my_tid < ctx.length)
    (FMR : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx) fmr) state_res) mr_tgt)))
    (UPD : (Own fmr : iProp «Σ») ⊢ iprop(|==> (Own ist ∗ Own frame))) :
    (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op
        (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem (ctx_add my_tid ctx frame)) ist) state_res)
        mr_tgt)) := by
  rw [Own_op, Own_op, Own_op] at FMR
  iintro Hsrc
  imod FMR $$ Hsrc with ⟨⟨⟨Hctx, Hfmr⟩, Hstate⟩, Htgt⟩
  imod UPD $$ Hfmr with ⟨Hist, Hframe⟩
  imodintro
  rw [ctx_add_sem my_tid ctx frame IN]
  rw [Own_op, Own_op, Own_op, Own_op]
  iframe

private theorem msim_adequacy_call_exit
    {Ist : iProp «Σ»} (my_tid : Nat)
    (ctx w1 : List (GRAUR «Σ»))
    (mr_src mr_tgt mr frame state_res : GRAUR «Σ»)
    (IN : my_tid < ctx.length)
    (LE : le_mine (IstWorld Ist) my_tid (ctx_add my_tid ctx frame) w1)
    (MRS : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem w1) mr) state_res) mr_tgt))) :
    (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op
        (Discrete.CMRA.op
          (Discrete.CMRA.op
            (ctx_sem (ctx_set my_tid w1 (ctx[my_tid]?.getD Discrete.CMRA.unit)))
            (Discrete.CMRA.op frame mr))
          state_res)
        mr_tgt)) := by
  have INadd : my_tid < (ctx_add my_tid ctx frame).length := by
    unfold ctx_add ctx_set
    simpa only [List.length_set] using IN
  have INw1 : my_tid < w1.length :=
    le_mine_in my_tid (ctx_add my_tid ctx frame) w1 LE INadd
  have ADD :
      (ctx_add my_tid ctx frame)[my_tid]?.getD Discrete.CMRA.unit =
        Discrete.CMRA.op (ctx[my_tid]?.getD Discrete.CMRA.unit) frame := by
    unfold ctx_add ctx_set
    have SOME : ∃ mine, ctx[my_tid]? = some mine :=
      Iris.Std.List.lookup_lt_is_Some_2 (l := ctx) (i := my_tid) IN
    rcases SOME with ⟨mine, LOOK⟩
    rw [List.getElem?_set_self', LOOK]
    rfl
  have SEM :
      ctx_sem w1 =
        Discrete.CMRA.op
          (ctx_sem (ctx_set my_tid w1 (ctx[my_tid]?.getD Discrete.CMRA.unit))) frame := by
    rw [ctx_le_mine_sem my_tid (ctx_add my_tid ctx frame) w1 INadd LE]
    rw [ADD]
    rw [ctx_set_sem my_tid w1 (ctx[my_tid]?.getD Discrete.CMRA.unit) frame INw1]
  rw [SEM] at MRS
  simpa only [Discrete.CMRA.assoc] using MRS

private theorem ctx_add_restore_le_mine
    {Ist : iProp «Σ»} (my_tid : Nat)
    (ctx0 ctx w1 : List (GRAUR «Σ»)) (frame : GRAUR «Σ»)
    (CTXLE : le_mine (IstWorld Ist) my_tid ctx0 ctx)
    (IN0 : my_tid < ctx0.length)
    (LE : le_mine (IstWorld Ist) my_tid (ctx_add my_tid ctx frame) w1) :
    le_mine (IstWorld Ist) my_tid ctx0
      (ctx_set my_tid w1 (ctx[my_tid]?.getD Discrete.CMRA.unit)) := by
  have INctx : my_tid < ctx.length := le_mine_in my_tid ctx0 ctx CTXLE IN0
  have INadd : my_tid < (ctx_add my_tid ctx frame).length := by
    unfold ctx_add ctx_set
    simpa only [List.length_set] using INctx
  have INw1 : my_tid < w1.length :=
    le_mine_in my_tid (ctx_add my_tid ctx frame) w1 LE INadd
  constructor
  · rcases CTXLE with ⟨LENGTH0, _⟩
    rcases LE with ⟨LENGTH1, _⟩
    have LENGTHadd : (ctx_add my_tid ctx frame).length = ctx.length := by
      unfold ctx_add ctx_set
      exact List.length_set
    have LENGTHctx : ctx.length ≤ w1.length := calc
      ctx.length = (ctx_add my_tid ctx frame).length := LENGTHadd.symm
      _ ≤ w1.length := LENGTH1
    calc
      ctx0.length ≤ ctx.length := LENGTH0
      _ ≤ w1.length := LENGTHctx
      _ = (ctx_set my_tid w1 (ctx[my_tid]?.getD Discrete.CMRA.unit)).length := by
        unfold ctx_set
        exact List.length_set.symm
  · intro wi LOOK
    rcases CTXLE.2 wi LOOK with ⟨wi', LOOKctx, EQ⟩
    subst wi'
    refine ⟨wi, ?_, rfl⟩
    unfold ctx_set
    have VALUE : ctx[my_tid]?.getD Discrete.CMRA.unit = wi := by
      have := congrArg (fun x : Option (GRAUR «Σ») => x.getD Discrete.CMRA.unit) LOOKctx
      exact this
    exact (List.getElem?_set_self
      (a := ctx[my_tid]?.getD Discrete.CMRA.unit) INw1).trans (congrArg some VALUE)

private theorem msim_adequacy_state_split
    (ctx mr_src mr_tgt fmr state_res fmr0 state_res0 : GRAUR «Σ»)
    (FMR : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt)))
    (SPLIT : (Own (Discrete.CMRA.op fmr state_res) : iProp «Σ») ⊢
      iprop(|==> (Own fmr0 ∗ Own state_res0))) :
    (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr0) state_res0) mr_tgt)) := by
  rw [Own_op, Own_op, Own_op] at FMR
  iintro Hsrc
  imod FMR $$ Hsrc with ⟨⟨⟨Hctx, Hfmr⟩, Hstate⟩, Htgt⟩
  ihave Hboth : (Own (Discrete.CMRA.op fmr state_res) : iProp «Σ») $$ [Hfmr Hstate]
  · rw [Own_op]
    iframe
  imod SPLIT $$ Hboth with ⟨Hfmr0, Hstate0⟩
  imodintro
  rw [Own_op, Own_op, Own_op]
  iframe

private theorem msim_adequacy_fmr_with_prop
    (fmr rP : GRAUR «Σ») (iP FMR0 : iProp «Σ»)
    (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> FMR0))
    (HP : (Own rP : iProp «Σ») ⊢ iP) :
    (Own (Discrete.CMRA.op fmr rP) : iProp «Σ») ⊢
      iprop(|==> (iP ∗ FMR0)) := by
  rw [Own_op]
  iintro ⟨Hfmr, HrP⟩
  imod CUR $$ Hfmr with HFMR
  ihave HiP := HP $$ HrP
  imodintro
  iframe

private theorem msim_adequacy_fmr_with_own
    (fmr r : GRAUR «Σ») (FMR0 : iProp «Σ»)
    (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> FMR0)) :
    (Own (Discrete.CMRA.op fmr r) : iProp «Σ») ⊢
      iprop(|==> (Own r ∗ FMR0)) := by
  rw [Own_op]
  iintro ⟨Hfmr, Hr⟩
  imod CUR $$ Hfmr with HFMR
  imodintro
  iframe

private theorem msim_adequacy_assume_src_fmr
    (ctx mrNew rP rOld mr_src mr_tgt fmr state_res : GRAUR «Σ»)
    (SPLIT : (Own mrNew : iProp «Σ») ⊢
      iprop(|==> (Own rP ∗ Own rOld)))
    (Hsrc : (Own rOld : iProp «Σ») ⊢ Own mr_src)
    (FMR : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt))) :
    (Own mrNew : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op
        (Discrete.CMRA.op (Discrete.CMRA.op ctx (Discrete.CMRA.op fmr rP)) state_res) mr_tgt)) := by
  iintro Hnew
  imod SPLIT $$ Hnew with ⟨HrP, Hrest⟩
  ihave Hsrc' := Hsrc $$ Hrest
  rw [Own_op, Own_op, Own_op] at FMR
  imod FMR $$ Hsrc' with ⟨⟨⟨Hctx, Hfmr⟩, Hstate⟩, Htgt⟩
  imodintro
  rw [Own_op, Own_op, Own_op, Own_op]
  iframe

private theorem msim_adequacy_assume_res_src_fmr
    (ctx r mr_src mr_tgt fmr state_res : GRAUR «Σ»)
    (FMR : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt))) :
    (Own (Discrete.CMRA.op r mr_src) : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op
        (Discrete.CMRA.op (Discrete.CMRA.op ctx (Discrete.CMRA.op fmr r)) state_res) mr_tgt)) := by
  rw [Own_op]
  iintro ⟨Hr, Hsrc⟩
  rw [Own_op, Own_op, Own_op] at FMR
  imod FMR $$ Hsrc with ⟨⟨⟨Hctx, Hfmr⟩, Hstate⟩, Htgt⟩
  imodintro
  rw [Own_op, Own_op, Own_op, Own_op]
  iframe

private theorem msim_adequacy_src_split_new
    (ctx mr_src mr_tgt fmr state_res rP rFMR : GRAUR «Σ»)
    (iP : iProp «Σ»)
    (FMR : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt)))
    (SPLIT : (Own fmr : iProp «Σ») ⊢
      iprop(|==> (Own rP ∗ Own rFMR)))
    (HP : (Own rP : iProp «Σ») ⊢ iP) :
    (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      (iP ∗ Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx rFMR) state_res) mr_tgt))) := by
  iintro Hsrc
  rw [Own_op, Own_op, Own_op] at FMR
  imod FMR $$ Hsrc with ⟨⟨⟨Hctx, Hfmr⟩, Hstate⟩, Htgt⟩
  imod SPLIT $$ Hfmr with ⟨HrP, HrFMR⟩
  ihave HiP := HP $$ HrP
  imodintro
  rw [Own_op, Own_op, Own_op]
  iframe

private theorem msim_adequacy_tgt_from_fmr_split
    (ctx mr_src mr_tgt fmr state_res rP rFMR : GRAUR «Σ»)
    (FMR : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt)))
    (SPLIT : (Own fmr : iProp «Σ») ⊢
      iprop(|==> (Own rP ∗ Own rFMR))) :
    (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op
        (Discrete.CMRA.op (Discrete.CMRA.op ctx rFMR) state_res) (Discrete.CMRA.op rP mr_tgt))) := by
  iintro Hsrc
  rw [Own_op, Own_op, Own_op] at FMR
  imod FMR $$ Hsrc with ⟨⟨⟨Hctx, Hfmr⟩, Hstate⟩, Htgt⟩
  imod SPLIT $$ Hfmr with ⟨HrP, HrFMR⟩
  imodintro
  rw [Own_op, Own_op, Own_op, Own_op]
  iframe

private theorem msim_adequacy_tgt_from_fmr_split_map
    (ctx mr_src mr_tgt fmr state_res rP rFMR r : GRAUR «Σ»)
    (FMR : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt)))
    (SPLIT : (Own fmr : iProp «Σ») ⊢
      iprop(|==> (Own rP ∗ Own rFMR)))
    (HP : (Own rP : iProp «Σ») ⊢ Own r) :
    (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op
        (Discrete.CMRA.op (Discrete.CMRA.op ctx rFMR) state_res) (Discrete.CMRA.op r mr_tgt))) := by
  iintro Hsrc
  rw [Own_op, Own_op, Own_op] at FMR
  imod FMR $$ Hsrc with ⟨⟨⟨Hctx, Hfmr⟩, Hstate⟩, Htgt⟩
  imod SPLIT $$ Hfmr with ⟨HrP, HrFMR⟩
  ihave Hr := HP $$ HrP
  imodintro
  rw [Own_op, Own_op, Own_op, Own_op]
  iframe

private theorem msim_adequacy_tgt_split_fmr
    (ctx mr_src mr_tgt mrNew rP rRest fmr state_res : GRAUR «Σ»)
    (FMR : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt)))
    (SPLIT : (Own mr_tgt : iProp «Σ») ⊢
      iprop(|==> (Own rP ∗ Own rRest)))
    (Hnew : (Own rRest : iProp «Σ») ⊢ Own mrNew) :
    (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op
        (Discrete.CMRA.op (Discrete.CMRA.op ctx (Discrete.CMRA.op fmr rP)) state_res) mrNew)) := by
  iintro Hsrc
  rw [Own_op, Own_op, Own_op] at FMR
  imod FMR $$ Hsrc with ⟨⟨⟨Hctx, Hfmr⟩, Hstate⟩, Htgt⟩
  imod SPLIT $$ Htgt with ⟨HrP, Hrest⟩
  ihave Hnew' := Hnew $$ Hrest
  imodintro
  rw [Own_op, Own_op, Own_op, Own_op]
  iframe

private theorem msim_adequacy_assume_tgt_cond
    (rP mr_tgt : GRAUR «Σ») (iP : iProp «Σ»)
    (HP : (Own rP : iProp «Σ») ⊢ iP) :
    (Own (Discrete.CMRA.op rP mr_tgt) : iProp «Σ») ⊢
      iprop(|==> (iP ∗ Own mr_tgt)) := by
  rw [Own_op]
  iintro ⟨HrP, Htgt⟩
  ihave HiP := HP $$ HrP
  imodintro
  iframe

private theorem msim_adequacy_exact_fmr
    (ctx fmr state_res mr_tgt : GRAUR «Σ») :
    (Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt) : iProp «Σ») ⊢
      iprop(|==> Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op ctx fmr) state_res) mr_tgt)) := by
  iintro H
  imodintro
  iexact H

@[rocq_alias msim_adequacy]
theorem msim_adequacy
    (contextual : contextuality)
    (fl_src fl_tgt :
      GMap fname (Option (Any.t.{g} → itree (crisE.{g} «Σ») Any.t.{g})))
    (Ist : iProp «Σ»)
    (my_tid : Nat)
    (fl_src0 fl_tgt0 :
      GMap fname (Any.t.{g} → itree (lmodE.{g} (GRAUR «Σ»)) Any.t.{g}))
    (FLS : fl_src0 =
      Std.ExtTreeMap.map (fun _ f => ModTr.trans_fnsem f) (omap_id fl_src))
    (FLT : fl_tgt0 =
      Std.ExtTreeMap.map (fun _ f => ModTr.trans_fnsem f) (omap_id fl_tgt))
    (ps pt : Bool)
    (st_src st_tgt : GMap key (Option (Any.t.{g})))
    (itr_src itr_tgt : itree (crisE.{g} «Σ») Any.t.{g})
    (RR : iProp «Σ»)
    (ctx0 ctx : List (GRAUR «Σ»))
    (mr_src mr_tgt fmr state_res : GRAUR «Σ»)
    (NODUPFS : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g} → itree (crisE.{g} «Σ») Any.t.{g})) =>
        v.isSome = true) fl_src)
    (NODUPFT : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g} → itree (crisE.{g} «Σ») Any.t.{g})) =>
        v.isSome = true) fl_tgt)
    (NODUPS : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_src)
    (NODUPT : FinMap.map_Forall
      (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_tgt)
    (CTXLE : le_mine (IstWorld Ist) my_tid ctx0 ctx)
    («TID» : my_tid < ctx0.length)
    (SIM : msim (ctx := contextual) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) (fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗ RR))
      ps pt itr_src itr_tgt fmr)
    (WF : ✓ mr_src)
    (FMR : (Own mr_src : iProp «Σ») ⊢ iprop(|==>
      Own (Discrete.CMRA.op (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx) fmr) state_res) mr_tgt)))
    (STATE : (Own state_res : iProp «Σ») ⊢
      iprop(|==> (SI_src st_src ∗ SI_tgt st_tgt))) :
    lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
      (lw := IstWorld Ist) (my_tid := my_tid)
      (interp_inv RR) ctx0 ps pt ctx
      ((st_src, mr_src), ModTr.trans _ itr_src)
      ((st_tgt, mr_tgt), ModTr.trans _ itr_tgt) := by
  classical
  unfold lsim
  let gf_m : msim_rel.{g,g+1,g+1} «Σ» → msim_rel.{g,g+1,g+1} «Σ» :=
    fun r Rs Rt RR0 => _msim (ctx := contextual) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) r RR0
  let gf_l :
      lsim_rel.{g,g+1,g+1,g+1} (GRAUR «Σ») (GRAUR «Σ») →
        lsim_rel.{g,g+1,g+1,g+1} (GRAUR «Σ») (GRAUR «Σ») :=
    fun r Rsrc Rtgt RR0 =>
      _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
        (lw := IstWorld Ist) (my_tid := my_tid) r RR0
  let Rsrc : Type (g+1) := Any.t.{g}
  let Rtgt : Type (g+1) := Any.t.{g}
  let RRl : List (GRAUR «Σ») →
      lstateT.{g} (GRAUR «Σ») → lstateT.{g} (GRAUR «Σ») →
      Rsrc → Rtgt → Prop :=
    final_rel (lw := IstWorld Ist) (my_tid := my_tid) (interp_inv RR) ctx0
  let seed : lsim_rel (GRAUR «Σ») (GRAUR «Σ») :=
    fun Rsrc' Rtgt' RRl' ps pt ctx_cur src tgt =>
      ∃ hRsrc : Rsrc' = Rsrc,
      ∃ hRtgt : Rtgt' = Rtgt,
      ∃ hRRl : HEq RRl' RRl,
      ∃ st_src st_tgt : GMap key (Option (Any.t.{g})),
      ∃ itr_src : itree (crisE.{g} «Σ») Rsrc,
      ∃ itr_tgt : itree (crisE.{g} «Σ») Rtgt,
      ∃ mr_src mr_tgt fmr state_res : GRAUR «Σ»,
        HEq src ((st_src, mr_src), ModTr.trans _ itr_src) ∧
        HEq tgt ((st_tgt, mr_tgt), ModTr.trans _ itr_tgt) ∧
        paco8 gf_m Bot8 Rsrc Rtgt
          (fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗ RR))
          ps pt itr_src itr_tgt fmr ∧
        FinMap.map_Forall
          (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_src ∧
        FinMap.map_Forall
          (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_tgt ∧
        le_mine (IstWorld Ist) my_tid ctx0 ctx_cur ∧
        ✓ mr_src ∧
        ((Own mr_src : iProp «Σ») ⊢ iprop(|==>
          Own (Discrete.CMRA.op
            (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_cur) fmr) state_res) mr_tgt))) ∧
        ((Own state_res : iProp «Σ») ⊢
          iprop(|==> (SI_src st_src ∗ SI_tgt st_tgt)))
  refine paco8_acc gf_l seed Bot8 ?_ Rsrc Rtgt RRl ps pt ctx
    ((st_src, mr_src), ModTr.trans _ itr_src)
    ((st_tgt, mr_tgt), ModTr.trans _ itr_tgt) ?_
  · intro rr _ CIH Rsrc' Rtgt' RRl' ps pt ctx_cur src tgt hseed
    rcases hseed with
      ⟨rfl, rfl, hRRl, st_src, st_tgt, itr_src, itr_tgt, mr_src, mr_tgt,
        fmr, state_res, hsrc, htgt, hpaco, NODS, NODT, CTXLEcur, WFcur,
        FMRcur, STATEcur⟩
    cases hRRl
    cases hsrc
    cases htgt
    have hstep_old :
        gf_m (upaco8 gf_m Bot8) Rsrc Rtgt
          (fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗ RR))
          ps pt itr_src itr_tgt fmr :=
      paco8_unfold gf_m
        (_msim_mon (ctx := contextual) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist))
        Bot8 Rsrc Rtgt (fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗ RR))
        ps pt itr_src itr_tgt fmr hpaco
    let Pmsim : msim_type «Σ» Rsrc Rtgt :=
      fun ps pt itr_src itr_tgt fmr =>
        ∀ (st_src st_tgt : GMap key (Option (Any.t.{g})))
          (ctx_next : List (GRAUR «Σ»))
          (mr_src mr_tgt state_res : GRAUR «Σ»),
          FinMap.map_Forall
              (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_src →
          FinMap.map_Forall
              (fun _ (v : Option (Any.t.{g})) => v.isSome = true) st_tgt →
          le_mine (IstWorld Ist) my_tid ctx0 ctx_next →
          ✓ mr_src →
          ((Own mr_src : iProp «Σ») ⊢ iprop(|==>
            Own (Discrete.CMRA.op
              (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) fmr) state_res) mr_tgt))) →
          ((Own state_res : iProp «Σ») ⊢
            iprop(|==> (SI_src st_src ∗ SI_tgt st_tgt))) →
          paco8 gf_l rr Rsrc Rtgt RRl ps pt ctx_next
            ((st_src, mr_src), ModTr.trans _ itr_src)
            ((st_tgt, mr_tgt), ModTr.trans _ itr_tgt)
    refine _msim_tarski (ctx := contextual) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) (upaco8 gf_m Bot8)
      (fun r_src r_tgt => iprop(⌜r_src = r_tgt⌝ ∗ RR)) Pmsim ?_
      ps pt itr_src itr_tgt fmr hstep_old
      st_src st_tgt ctx_cur mr_src mr_tgt state_res
      NODS NODT CTXLEcur WFcur FMRcur STATEcur
    intro ps0 pt0 itr_src0 itr_tgt0 fmr0 IN
      st_src st_tgt ctx_next mr_src' mr_tgt' state_res
      NODS' NODT' CTXLE' WF' FMR' STATE'
    have wf_all : ✓ (Discrete.CMRA.op
        (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) fmr0) state_res) mr_tgt') :=
      Own_wand_valid FMR' WF'
    have wffmr0 : ✓ fmr0 :=
      Discrete.CMRA.valid_op_right (Discrete.CMRA.valid_op_left (Discrete.CMRA.valid_op_left wf_all))
    rcases IN NODUPFS NODUPFT wffmr0 with ⟨fmr1, STEP, UPD⟩
    have wffmr1 : ✓ fmr1 := Own_wand_valid UPD wffmr0
    have FMR1 : (Own mr_src' : iProp «Σ») ⊢ iprop(|==>
        Own (Discrete.CMRA.op
          (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) fmr1) state_res) mr_tgt')) :=
      own_upd_in_middle mr_src' mr_tgt' (ctx_sem ctx_next) fmr0 fmr1
        state_res FMR' UPD
    have FMRSTATE : (Own mr_src' : iProp «Σ») ⊢
        iprop(|==> Own (Discrete.CMRA.op fmr1 state_res)) := by
      rw [Own_op, Own_op, Own_op] at FMR1
      iintro Hsrc
      imod FMR1 $$ Hsrc with ⟨⟨⟨_, Hfmr⟩, Hstate⟩, _⟩
      imodintro
      rw [Own_op]
      iframe
    have wffmrstate : ✓ (Discrete.CMRA.op fmr1 state_res) :=
      Own_wand_valid FMRSTATE WF'
    have hunfold_l {ps' pt' : Bool} {ctx' : List (GRAUR «Σ»)}
        {src' : lsim_state.{g} (GRAUR «Σ») Rsrc}
        {tgt' : lsim_state.{g} (GRAUR «Σ») Rtgt}
        (h : paco8 gf_l rr Rsrc Rtgt RRl ps' pt' ctx' src' tgt') :
        gf_l (upaco8 gf_l rr) Rsrc Rtgt RRl ps' pt' ctx' src' tgt' :=
      paco8_unfold gf_l
        (lsim_mon (fl_src := fl_src0) (fl_tgt := fl_tgt0)
          (lw := IstWorld Ist) (my_tid := my_tid))
        rr Rsrc Rtgt RRl ps' pt' ctx' src' tgt' h
    apply paco8_fold
    cases STEP with
    | msim_ret _ _ _ _ v_src v_tgt «RET» =>
        rw [Red.ret, Red.ret]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_ret (w0 := ctx_next)
        · exact le_others_refl (IstWorld Ist) my_tid ctx_next
        · refine ⟨CTXLE', ?_, ?_⟩
          · exact interp_inv.interp_inv_intro ctx_next mr_src' mr_tgt'
              st_src st_tgt fmr1 state_res WF' FMR1 (by
                iintro H
                imod «RET» $$ H with ⟨_, HRR⟩
                imodintro
                iexact HRR) STATE' NODS' NODT'
          · apply Own_bupd_pure_soundness wffmr1
            iintro H
            imod «RET» $$ H with ⟨HEQ, _⟩
            imodintro
            iexact HEQ
    | msim_call _ _ _ _ fn varg k_src k_tgt FR INV K =>
        rcases Own_bupd_split INV wffmr1 with
          ⟨ist, frame, UPDinv, Hist, Hframe, _⟩
        have INnext : my_tid < ctx_next.length :=
          le_mine_in my_tid ctx0 ctx_next CTXLE' «TID»
        unfold msim_call_src msim_call_tgt
        simp only [Red.bind, Red.call]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_call (w0 := ctx_add my_tid ctx_next frame)
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (fn := fn) (varg := varg)
          (k_src := fun vret => ModTr.trans _ (k_src vret))
          (k_tgt := fun vret => ModTr.trans _ (k_tgt vret))
        · exact ctx_set_le_others my_tid ctx_next
            (Discrete.CMRA.op (ctx_next[my_tid]?.getD Discrete.CMRA.unit) frame)
        · exact interp_inv.interp_inv_intro
            (ctx_add my_tid ctx_next frame) mr_src' mr_tgt'
            st_src st_tgt ist state_res WF'
            (msim_adequacy_call_entry my_tid ctx_next mr_src' mr_tgt'
              fmr1 ist frame state_res INnext FMR1 UPDinv)
            (by
              iintro H
              imodintro
              iapply Hist
              iexact H)
            STATE' NODS' NODT'
        · intro w1 vret st_src0 st_tgt0 WLE WF0
          cases WF0 with
          | interp_inv_intro mr_src0 mr_tgt0 st_src1 st_tgt1 mr0 state_res0
              WFsrc MRS MR STATE0 NODS0 NODT0 =>
              have CTXLEcont : le_mine (IstWorld Ist) my_tid ctx0
                  (ctx_set my_tid w1 (ctx_next[my_tid]?.getD Discrete.CMRA.unit)) :=
                ctx_add_restore_le_mine my_tid ctx0 ctx_next w1 frame
                  CTXLE' «TID» WLE
              have FMRcont : (Own mr_src0 : iProp «Σ») ⊢ iprop(|==>
                  Own (Discrete.CMRA.op
                    (Discrete.CMRA.op
                      (Discrete.CMRA.op
                        (ctx_sem (ctx_set my_tid w1
                          (ctx_next[my_tid]?.getD Discrete.CMRA.unit)))
                        (Discrete.CMRA.op frame mr0))
                      state_res0)
                    mr_tgt0)) :=
                msim_adequacy_call_exit my_tid ctx_next w1 mr_src0 mr_tgt0
                  mr0 frame state_res0 INnext WLE MRS
              have VALIDall := Own_wand_valid FMRcont WFsrc
              have VALIDframe : ✓ (Discrete.CMRA.op frame mr0) :=
                Discrete.CMRA.valid_op_right
                  (Discrete.CMRA.valid_op_left (Discrete.CMRA.valid_op_left VALIDall))
              have MRcont : (Own (Discrete.CMRA.op frame mr0) : iProp «Σ») ⊢
                  iprop(|==> (Ist ∗ FR)) := by
                rw [Own_op]
                iintro ⟨HframeOwn, Hmr⟩
                imod MR $$ Hmr with HIst
                ihave HFR := Hframe $$ HframeOwn
                imodintro
                iframe
              have SIMrest := hunfold_l
                (K vret (Discrete.CMRA.op frame mr0) VALIDframe MRcont
                  st_src1 st_tgt1
                  (ctx_set my_tid w1 (ctx_next[my_tid]?.getD Discrete.CMRA.unit))
                  mr_src0 mr_tgt0 state_res0 NODS0 NODT0 CTXLEcont WFsrc
                  FMRcont STATE0)
              exact lsim_wmon (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                (lw := IstWorld Ist) (my_tid := my_tid)
                (self := upaco8 gf_l rr) RRl w1
                (ctx_set my_tid w1 (ctx_next[my_tid]?.getD Discrete.CMRA.unit))
                true true
                ((st_src1, mr_src0), ModTr.trans _ (k_src vret))
                ((st_tgt1, mr_tgt0), ModTr.trans _ (k_tgt vret))
                SIMrest
                (ctx_set_le_others my_tid w1
                  (ctx_next[my_tid]?.getD Discrete.CMRA.unit))
    | msim_io _ _ _ _ I O fn varg k_src k_tgt K =>
        unfold msim_io_src msim_io_tgt
        simp only [Red.bind, Red.core]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_io
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (O := I) (I := O) (fn := fn) (varg := varg)
          (k_src := fun vret => ModTr.trans _ (k_src vret))
          (k_tgt := fun vret => ModTr.trans _ (k_tgt vret))
        intro vret
        exact hunfold_l (K vret st_src st_tgt ctx_next mr_src' mr_tgt'
          state_res NODS' NODT' CTXLE' WF' FMR1 STATE')
    | msim_inline_src _ _ _ _ fn f varg k_src i_tgt FUN K =>
        unfold msim_call_src
        simp only [Red.bind, Red.call]
        have FUN0 : PartialMap.get? fl_src0 (fname.funid fn) =
            some (ModTr.trans_fnsem f) := by
          rw [FLS]
          change (Std.ExtTreeMap.map (fun x f => ModTr.trans_fnsem f)
            (omap_id fl_src))[fname.funid fn]? = some (ModTr.trans_fnsem f)
          rw [Std.ExtTreeMap.getElem?_map]
          change Option.map (fun f => ModTr.trans_fnsem f)
            (PartialMap.get? (omap_id fl_src) (fname.funid fn)) =
              some (ModTr.trans_fnsem f)
          rw [lookup_omap_id, FUN]
          rfl
        apply _lsim._lsim_intro
        apply lsim_def.lsim_inline_src
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (f := ModTr.trans_fnsem f) (fn := fn) (varg := varg)
          (k_src := fun x => ModTr.trans _ (k_src x))
          (i_tgt := ModTr.trans _ itr_tgt0) (FUN := FUN0)
        simpa [ModTr.trans_fnsem, Red.bind, Red.tau] using
          (hunfold_l (K st_src st_tgt ctx_next mr_src' mr_tgt' state_res
            NODS' NODT' CTXLE' WF' FMR1 STATE'))
    | msim_inline_tgt _ _ _ _ fn f varg i_src k_tgt FUN K =>
        unfold msim_call_tgt
        simp only [Red.bind, Red.call]
        have FUN0 : PartialMap.get? fl_tgt0 (fname.funid fn) =
            some (ModTr.trans_fnsem f) := by
          rw [FLT]
          change (Std.ExtTreeMap.map (fun x f => ModTr.trans_fnsem f)
            (omap_id fl_tgt))[fname.funid fn]? = some (ModTr.trans_fnsem f)
          rw [Std.ExtTreeMap.getElem?_map]
          change Option.map (fun f => ModTr.trans_fnsem f)
            (PartialMap.get? (omap_id fl_tgt) (fname.funid fn)) =
              some (ModTr.trans_fnsem f)
          rw [lookup_omap_id, FUN]
          rfl
        apply _lsim._lsim_intro
        apply lsim_def.lsim_inline_tgt
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (f := ModTr.trans_fnsem f) (fn := fn) (varg := varg)
          (i_src := ModTr.trans _ itr_src0)
          (k_tgt := fun x => ModTr.trans _ (k_tgt x)) (FUN := FUN0)
        simpa [ModTr.trans_fnsem, Red.bind, Red.tau] using
          (hunfold_l (K st_src st_tgt ctx_next mr_src' mr_tgt' state_res
            NODS' NODT' CTXLE' WF' FMR1 STATE'))
    | msim_tau_src _ _ _ _ i_src i_tgt K =>
        rw [Red.tau]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_tau_src
        exact hunfold_l (K st_src st_tgt ctx_next mr_src' mr_tgt' state_res
          NODS' NODT' CTXLE' WF' FMR1 STATE')
    | msim_tau_tgt _ _ _ _ i_src i_tgt K =>
        rw [Red.tau]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_tau_tgt
        exact hunfold_l (K st_src st_tgt ctx_next mr_src' mr_tgt' state_res
          NODS' NODT' CTXLE' WF' FMR1 STATE')
    | msim_choose_src _ _ _ _ X x k_src i_tgt K =>
        unfold msim_choose_src
        simp only [Red.bind, Red.core]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_choose_src
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (x := x) (k_src := fun x => ModTr.trans _ (k_src x))
          (i_tgt := ModTr.trans _ itr_tgt0)
        exact hunfold_l (K st_src st_tgt ctx_next mr_src' mr_tgt' state_res
          NODS' NODT' CTXLE' WF' FMR1 STATE')
    | msim_choose_tgt _ _ _ _ X i_src k_tgt K =>
        unfold msim_choose_tgt
        simp only [Red.bind, Red.core]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_choose_tgt
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (i_src := ModTr.trans _ itr_src0)
          (k_tgt := fun x => ModTr.trans _ (k_tgt x))
        intro x
        exact hunfold_l (K x st_src st_tgt ctx_next mr_src' mr_tgt'
          state_res NODS' NODT' CTXLE' WF' FMR1 STATE')
    | msim_take_src _ _ _ _ X k_src i_tgt K =>
        unfold msim_take_src
        simp only [Red.bind, Red.core]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_take_src
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (k_src := fun x => ModTr.trans _ (k_src x))
          (i_tgt := ModTr.trans _ itr_tgt0)
        intro x
        exact hunfold_l (K x st_src st_tgt ctx_next mr_src' mr_tgt'
          state_res NODS' NODT' CTXLE' WF' FMR1 STATE')
    | msim_take_tgt _ _ _ _ X x i_src k_tgt K =>
        unfold msim_take_tgt
        simp only [Red.bind, Red.core]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_take_tgt
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (x := x) (i_src := ModTr.trans _ itr_src0)
          (k_tgt := fun x => ModTr.trans _ (k_tgt x))
        exact hunfold_l (K st_src st_tgt ctx_next mr_src' mr_tgt' state_res
          NODS' NODT' CTXLE' WF' FMR1 STATE')
    | msim_sput_src _ _ _ _ FMR0 k_src _ k v v' CUR K =>
        have UPD_STATE :
            (Own (Discrete.CMRA.op fmr1 state_res) : iProp «Σ») ⊢ iprop(|==>
              (((k ↦src v') ∗ FMR0) ∗
                (SI_src (PartialMap.insert st_src k (some v')) ∗
                  SI_tgt st_tgt))) := by
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Hpt, HFMRown⟩
          imod STATE' $$ Hstate with ⟨HSIS, HSIT⟩
          ihave Hupd := (SI_src_update st_src k v v') $$ HSIS
          imod Hupd $$ Hpt with ⟨HSIS, Hpt⟩
          imodintro
          iframe
        rcases Own_bupd_split UPD_STATE wffmrstate with
          ⟨fmr2, state_res2, SPLIT, HFMR2, HSTATE2, VALID2⟩
        have NODSins : FinMap.map_Forall
            (fun _ (x : Option (Any.t.{g})) => x.isSome = true)
            (PartialMap.insert st_src k (some v')) := by
          intro k' x hx
          rw [Iris.Std.lookup_insert_Some] at hx
          rcases hx with ⟨rfl, rfl⟩ | ⟨_, hget⟩
          · rfl
          · exact NODS' k' x hget
        have FMR2 : (Own mr_src' : iProp «Σ») ⊢ iprop(|==>
            Own (Discrete.CMRA.op
              (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) fmr2) state_res2)
              mr_tgt')) :=
          msim_adequacy_state_split (ctx_sem ctx_next) mr_src' mr_tgt'
            fmr1 state_res fmr2 state_res2 FMR1 SPLIT
        have CUR2 : (Own fmr2 : iProp «Σ») ⊢
            iprop(|==> ((k ↦src v') ∗ FMR0)) := by
          iintro H
          imodintro
          iapply HFMR2
          iexact H
        have STATE2 : (Own state_res2 : iProp «Σ») ⊢ iprop(|==>
            (SI_src (PartialMap.insert st_src k (some v')) ∗ SI_tgt st_tgt)) := by
          iintro H
          imodintro
          iapply HSTATE2
          iexact H
        unfold msim_sput_src
        rw [Red.bind, Red.pg]
        simp [ModTr.handle_pgE, ModTr.put_kv,
          itreeV_itree, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_src, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_src
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
              trigger (E := lstateE.{g} (GRAUR «Σ»))
                (F := lmodE.{g} (GRAUR «Σ»)) EventUnit.{g}
                (sPut (PartialMap.insert x.1 k (some v'), x.2)) ;;;
              ModTr.trans _ (k_src PUnit.unit))
            (i_tgt := ModTr.trans _ itr_tgt0)
            (by
              apply _lsim._lsim_intro
              simpa [lsim_supdate_src, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l, sPut] using
                (lsim_def.lsim_supdate_src
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := true) (pt := pt0) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventUnit.{g})
                  (run := fun _ : lstateT.{g} (GRAUR «Σ») =>
                    ((PartialMap.insert st_src k (some v'), mr_src'),
                      PUnit.unit))
                  (k_src := fun _ : EventUnit.{g} =>
                    ModTr.trans _ (k_src PUnit.unit))
                  (i_tgt := ModTr.trans _ itr_tgt0)
                  (hunfold_l
                    (K fmr2 (Discrete.CMRA.valid_op_left VALID2) CUR2
                      (PartialMap.insert st_src k (some v')) st_tgt ctx_next
                      mr_src' mr_tgt' state_res2 NODSins NODT' CTXLE' WF'
                      FMR2 STATE2)))))
    | msim_sput_tgt _ _ _ _ FMR0 _ k_tgt k v v' CUR K =>
        have UPD_STATE :
            (Own (Discrete.CMRA.op fmr1 state_res) : iProp «Σ») ⊢ iprop(|==>
              (((k ↦tgt v') ∗ FMR0) ∗
                (SI_src st_src ∗
                  SI_tgt (PartialMap.insert st_tgt k (some v'))))) := by
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Hpt, HFMRown⟩
          imod STATE' $$ Hstate with ⟨HSIS, HSIT⟩
          ihave Hupd := (SI_tgt_update st_tgt k v v') $$ HSIT
          imod Hupd $$ Hpt with ⟨HSIT, Hpt⟩
          imodintro
          iframe
        rcases Own_bupd_split UPD_STATE wffmrstate with
          ⟨fmr2, state_res2, SPLIT, HFMR2, HSTATE2, VALID2⟩
        have NODTins : FinMap.map_Forall
            (fun _ (x : Option (Any.t.{g})) => x.isSome = true)
            (PartialMap.insert st_tgt k (some v')) := by
          intro k' x hx
          rw [Iris.Std.lookup_insert_Some] at hx
          rcases hx with ⟨rfl, rfl⟩ | ⟨_, hget⟩
          · rfl
          · exact NODT' k' x hget
        have FMR2 : (Own mr_src' : iProp «Σ») ⊢ iprop(|==>
            Own (Discrete.CMRA.op
              (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) fmr2) state_res2)
              mr_tgt')) :=
          msim_adequacy_state_split (ctx_sem ctx_next) mr_src' mr_tgt'
            fmr1 state_res fmr2 state_res2 FMR1 SPLIT
        have CUR2 : (Own fmr2 : iProp «Σ») ⊢
            iprop(|==> ((k ↦tgt v') ∗ FMR0)) := by
          iintro H
          imodintro
          iapply HFMR2
          iexact H
        have STATE2 : (Own state_res2 : iProp «Σ») ⊢ iprop(|==>
            (SI_src st_src ∗
              SI_tgt (PartialMap.insert st_tgt k (some v')))) := by
          iintro H
          imodintro
          iapply HSTATE2
          iexact H
        unfold msim_sput_tgt
        rw [Red.bind, Red.pg]
        simp [ModTr.handle_pgE, ModTr.put_kv,
          itreeV_itree, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_tgt, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_tgt
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (i_src := ModTr.trans _ itr_src0)
            (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
              trigger (E := lstateE.{g} (GRAUR «Σ»))
                (F := lmodE.{g} (GRAUR «Σ»)) EventUnit.{g}
                (sPut (PartialMap.insert x.1 k (some v'), x.2)) ;;;
              ModTr.trans _ (k_tgt PUnit.unit))
            (by
              apply _lsim._lsim_intro
              simpa [lsim_supdate_tgt, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l, sPut] using
                (lsim_def.lsim_supdate_tgt
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := ps0) (pt := true) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventUnit.{g})
                  (run := fun _ : lstateT.{g} (GRAUR «Σ») =>
                    ((PartialMap.insert st_tgt k (some v'), mr_tgt'),
                      PUnit.unit))
                  (i_src := ModTr.trans _ itr_src0)
                  (k_tgt := fun _ : EventUnit.{g} =>
                    ModTr.trans _ (k_tgt PUnit.unit))
                  (hunfold_l
                    (K fmr2 (Discrete.CMRA.valid_op_left VALID2) CUR2
                      st_src (PartialMap.insert st_tgt k (some v')) ctx_next
                      mr_src' mr_tgt' state_res2 NODS' NODTins CTXLE' WF'
                      FMR2 STATE2)))))
    | msim_sget_src _ _ _ _ FMR0 k_src _ k v CUR K =>
        have LOOK : PartialMap.get? st_src k = some (some v) := by
          apply Own_bupd_pure_soundness wffmrstate
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Hpt, _⟩
          imod STATE' $$ Hstate with ⟨HSIS, _⟩
          ihave Hlook := (SI_src_lookup st_src k v) $$ HSIS
          ihave Hlook := Hlook $$ Hpt
          imodintro
          iexact Hlook
        unfold msim_sget_src
        rw [Red.bind, Red.pg]
        simp [ModTr.handle_pgE, ModTr.get_kv,
          itreeV_itree, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_src, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_src
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
              ModTr.trans _ (k_src
                (match PartialMap.get? x.1 k with
                | some (some v) => v
                | _ => Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))))
            (i_tgt := ModTr.trans _ itr_tgt0)
            (by
              simpa [LOOK] using!
                (hunfold_l
                  (K fmr1 wffmr1 CUR st_src st_tgt ctx_next mr_src'
                    mr_tgt' state_res NODS' NODT' CTXLE' WF' FMR1
                    STATE'))))
    | msim_sget_tgt _ _ _ _ FMR0 _ k_tgt k v CUR K =>
        have LOOK : PartialMap.get? st_tgt k = some (some v) := by
          apply Own_bupd_pure_soundness wffmrstate
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Hpt, _⟩
          imod STATE' $$ Hstate with ⟨_, HSIT⟩
          ihave Hlook := (SI_tgt_lookup st_tgt k v) $$ HSIT
          ihave Hlook := Hlook $$ Hpt
          imodintro
          iexact Hlook
        unfold msim_sget_tgt
        rw [Red.bind, Red.pg]
        simp [ModTr.handle_pgE, ModTr.get_kv,
          itreeV_itree, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_tgt, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_tgt
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (i_src := ModTr.trans _ itr_src0)
            (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
              ModTr.trans _ (k_tgt
                (match PartialMap.get? x.1 k with
                | some (some v) => v
                | _ => Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))))
            (by
              simpa [LOOK] using!
                (hunfold_l
                  (K fmr1 wffmr1 CUR st_src st_tgt ctx_next mr_src'
                    mr_tgt' state_res NODS' NODT' CTXLE' WF' FMR1
                    STATE'))))
    | msim_sput_src_uninit _ _ _ _ FMR0 k_src _ k v' CUR K =>
        have LOOK : PartialMap.get? st_src k = none := by
          apply map_Forall_is_Some_mjoin_None st_src k NODS'
          apply Own_bupd_pure_soundness wffmrstate
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Huninit, _⟩
          imod STATE' $$ Hstate with ⟨HSIS, _⟩
          ihave Hlook := (SI_src_uninit_lookup st_src k) $$ HSIS
          ihave Hlook := Hlook $$ Huninit
          imodintro
          iexact Hlook
        have UPD_STATE :
            (Own (Discrete.CMRA.op fmr1 state_res) : iProp «Σ») ⊢ iprop(|==>
              (((k ↦src v') ∗ FMR0) ∗
                (SI_src (PartialMap.insert st_src k (some v')) ∗
                  SI_tgt st_tgt))) := by
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Huninit, HFMRown⟩
          imod STATE' $$ Hstate with ⟨HSIS, HSIT⟩
          ihave Hupd := (SI_src_insert st_src k v' LOOK) $$ HSIS
          imod Hupd $$ Huninit with ⟨HSIS, Hpt⟩
          imodintro
          iframe
        rcases Own_bupd_split UPD_STATE wffmrstate with
          ⟨fmr2, state_res2, SPLIT, HFMR2, HSTATE2, VALID2⟩
        have NODSins : FinMap.map_Forall
            (fun _ (x : Option (Any.t.{g})) => x.isSome = true)
            (PartialMap.insert st_src k (some v')) := by
          intro k' x hx
          rw [Iris.Std.lookup_insert_Some] at hx
          rcases hx with ⟨rfl, rfl⟩ | ⟨_, hget⟩
          · rfl
          · exact NODS' k' x hget
        have FMR2 : (Own mr_src' : iProp «Σ») ⊢ iprop(|==>
            Own (Discrete.CMRA.op
              (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) fmr2) state_res2)
              mr_tgt')) :=
          msim_adequacy_state_split (ctx_sem ctx_next) mr_src' mr_tgt'
            fmr1 state_res fmr2 state_res2 FMR1 SPLIT
        have CUR2 : (Own fmr2 : iProp «Σ») ⊢
            iprop(|==> ((k ↦src v') ∗ FMR0)) := by
          iintro H
          imodintro
          iapply HFMR2
          iexact H
        have STATE2 : (Own state_res2 : iProp «Σ») ⊢ iprop(|==>
            (SI_src (PartialMap.insert st_src k (some v')) ∗
              SI_tgt st_tgt)) := by
          iintro H
          imodintro
          iapply HSTATE2
          iexact H
        unfold msim_sput_src
        rw [Red.bind, Red.pg]
        simp [ModTr.handle_pgE, ModTr.put_kv,
          itreeV_itree, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_src, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_src
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
              trigger (E := lstateE.{g} (GRAUR «Σ»))
                (F := lmodE.{g} (GRAUR «Σ»)) EventUnit.{g}
                (sPut (PartialMap.insert x.1 k (some v'), x.2)) ;;;
              ModTr.trans _ (k_src PUnit.unit))
            (i_tgt := ModTr.trans _ itr_tgt0)
            (by
              apply _lsim._lsim_intro
              simpa [lsim_supdate_src, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l, sPut] using
                (lsim_def.lsim_supdate_src
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := true) (pt := pt0) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventUnit.{g})
                  (run := fun _ : lstateT.{g} (GRAUR «Σ») =>
                    ((PartialMap.insert st_src k (some v'), mr_src'),
                      PUnit.unit))
                  (k_src := fun _ : EventUnit.{g} =>
                    ModTr.trans _ (k_src PUnit.unit))
                  (i_tgt := ModTr.trans _ itr_tgt0)
                  (hunfold_l
                    (K fmr2 (Discrete.CMRA.valid_op_left VALID2) CUR2
                      (PartialMap.insert st_src k (some v')) st_tgt ctx_next
                      mr_src' mr_tgt' state_res2 NODSins NODT' CTXLE' WF'
                      FMR2 STATE2)))))
    | msim_sput_tgt_uninit _ _ _ _ FMR0 _ k_tgt k v' CUR K =>
        have LOOK : PartialMap.get? st_tgt k = none := by
          apply map_Forall_is_Some_mjoin_None st_tgt k NODT'
          apply Own_bupd_pure_soundness wffmrstate
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Huninit, _⟩
          imod STATE' $$ Hstate with ⟨_, HSIT⟩
          ihave Hlook := (SI_tgt_uninit_lookup st_tgt k) $$ HSIT
          ihave Hlook := Hlook $$ Huninit
          imodintro
          iexact Hlook
        have UPD_STATE :
            (Own (Discrete.CMRA.op fmr1 state_res) : iProp «Σ») ⊢ iprop(|==>
              (((k ↦tgt v') ∗ FMR0) ∗
                (SI_src st_src ∗
                  SI_tgt (PartialMap.insert st_tgt k (some v'))))) := by
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Huninit, HFMRown⟩
          imod STATE' $$ Hstate with ⟨HSIS, HSIT⟩
          ihave Hupd := (SI_tgt_insert st_tgt k v' LOOK) $$ HSIT
          imod Hupd $$ Huninit with ⟨HSIT, Hpt⟩
          imodintro
          iframe
        rcases Own_bupd_split UPD_STATE wffmrstate with
          ⟨fmr2, state_res2, SPLIT, HFMR2, HSTATE2, VALID2⟩
        have NODTins : FinMap.map_Forall
            (fun _ (x : Option (Any.t.{g})) => x.isSome = true)
            (PartialMap.insert st_tgt k (some v')) := by
          intro k' x hx
          rw [Iris.Std.lookup_insert_Some] at hx
          rcases hx with ⟨rfl, rfl⟩ | ⟨_, hget⟩
          · rfl
          · exact NODT' k' x hget
        have FMR2 : (Own mr_src' : iProp «Σ») ⊢ iprop(|==>
            Own (Discrete.CMRA.op
              (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) fmr2) state_res2)
              mr_tgt')) :=
          msim_adequacy_state_split (ctx_sem ctx_next) mr_src' mr_tgt'
            fmr1 state_res fmr2 state_res2 FMR1 SPLIT
        have CUR2 : (Own fmr2 : iProp «Σ») ⊢
            iprop(|==> ((k ↦tgt v') ∗ FMR0)) := by
          iintro H
          imodintro
          iapply HFMR2
          iexact H
        have STATE2 : (Own state_res2 : iProp «Σ») ⊢ iprop(|==>
            (SI_src st_src ∗
              SI_tgt (PartialMap.insert st_tgt k (some v')))) := by
          iintro H
          imodintro
          iapply HSTATE2
          iexact H
        unfold msim_sput_tgt
        rw [Red.bind, Red.pg]
        simp [ModTr.handle_pgE, ModTr.put_kv,
          itreeV_itree, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_tgt, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_tgt
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (i_src := ModTr.trans _ itr_src0)
            (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
              trigger (E := lstateE.{g} (GRAUR «Σ»))
                (F := lmodE.{g} (GRAUR «Σ»)) EventUnit.{g}
                (sPut (PartialMap.insert x.1 k (some v'), x.2)) ;;;
              ModTr.trans _ (k_tgt PUnit.unit))
            (by
              apply _lsim._lsim_intro
              simpa [lsim_supdate_tgt, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l, sPut] using
                (lsim_def.lsim_supdate_tgt
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := ps0) (pt := true) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventUnit.{g})
                  (run := fun _ : lstateT.{g} (GRAUR «Σ») =>
                    ((PartialMap.insert st_tgt k (some v'), mr_tgt'),
                      PUnit.unit))
                  (i_src := ModTr.trans _ itr_src0)
                  (k_tgt := fun _ : EventUnit.{g} =>
                    ModTr.trans _ (k_tgt PUnit.unit))
                  (hunfold_l
                    (K fmr2 (Discrete.CMRA.valid_op_left VALID2) CUR2
                      st_src (PartialMap.insert st_tgt k (some v')) ctx_next
                      mr_src' mr_tgt' state_res2 NODS' NODTins CTXLE' WF'
                      FMR2 STATE2)))))
    | msim_sget_src_uninit _ _ _ _ FMR0 k_src _ k CUR K =>
        have LOOK : PartialMap.get? st_src k = none := by
          apply map_Forall_is_Some_mjoin_None st_src k NODS'
          apply Own_bupd_pure_soundness wffmrstate
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Huninit, _⟩
          imod STATE' $$ Hstate with ⟨HSIS, _⟩
          ihave Hlook := (SI_src_uninit_lookup st_src k) $$ HSIS
          ihave Hlook := Hlook $$ Huninit
          imodintro
          iexact Hlook
        unfold msim_sget_src
        rw [Red.bind, Red.pg]
        simp [ModTr.handle_pgE, ModTr.get_kv,
          itreeV_itree, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_src, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_src
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
              ModTr.trans _ (k_src
                (match PartialMap.get? x.1 k with
                | some (some v) => v
                | _ => Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))))
            (i_tgt := ModTr.trans _ itr_tgt0)
            (by
              simpa [LOOK] using!
                (hunfold_l
                  (K fmr1 wffmr1 CUR st_src st_tgt ctx_next mr_src'
                    mr_tgt' state_res NODS' NODT' CTXLE' WF' FMR1
                    STATE'))))
    | msim_sget_tgt_uninit _ _ _ _ FMR0 _ k_tgt k CUR K =>
        have LOOK : PartialMap.get? st_tgt k = none := by
          apply map_Forall_is_Some_mjoin_None st_tgt k NODT'
          apply Own_bupd_pure_soundness wffmrstate
          rw [Own_op]
          iintro ⟨HFMRown, Hstate⟩
          imod CUR $$ HFMRown with ⟨Huninit, _⟩
          imod STATE' $$ Hstate with ⟨_, HSIT⟩
          ihave Hlook := (SI_tgt_uninit_lookup st_tgt k) $$ HSIT
          ihave Hlook := Hlook $$ Huninit
          imodintro
          iexact Hlook
        unfold msim_sget_tgt
        rw [Red.bind, Red.pg]
        simp [ModTr.handle_pgE, ModTr.get_kv,
          itreeV_itree, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_tgt, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_tgt
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (i_src := ModTr.trans _ itr_src0)
            (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
              ModTr.trans _ (k_tgt
                (match PartialMap.get? x.1 k with
                | some (some v) => v
                | _ => Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))))
            (by
              simpa [LOOK] using!
                (hunfold_l
                  (K fmr1 wffmr1 CUR st_src st_tgt ctx_next mr_src'
                    mr_tgt' state_res NODS' NODT' CTXLE' WF' FMR1
                    STATE'))))
    | msim_assume_res_src _ _ _ _ r0 k_src _ FMR0 CUR K =>
        unfold msim_assume_res_src
        rw [Red.bind, Red.AssumeRes]
        unfold ModTr.handle_AssumeRes ModTr.get_res itreeV_itree
        simp [ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_src, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_src
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
              (assume (E := lmodE.{g} (GRAUR «Σ»))
                (✓ (Discrete.CMRA.op r0 x.2)) ;;;
              ModTr.put_res (Discrete.CMRA.op r0 x.2)) ;;;
              ModTr.trans _ (k_src PUnit.unit))
            (i_tgt := ModTr.trans _ itr_tgt0)
            (by
              unfold assume
              simp [trigger, ITree.trigger, itreeS.bind_vis,
                itreeS.bind_ret_l]
              apply _lsim._lsim_intro
              simpa [lsim_take_src, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l] using
                (lsim_def.lsim_take_src
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := true) (pt := pt0) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventProp.{g} (✓ (Discrete.CMRA.op r0 mr_src')))
                  (k_src := fun _ : EventProp.{g}
                      (✓ (Discrete.CMRA.op r0 mr_src')) =>
                    ModTr.put_res (Discrete.CMRA.op r0 mr_src') ;;;
                    ModTr.trans _ (k_src PUnit.unit))
                  (i_tgt := ModTr.trans _ itr_tgt0)
                  (by
                    intro hvalid
                    unfold ModTr.put_res
                    simp [trigger, ITree.trigger, itreeS.bind_vis,
                      itreeS.bind_ret_l]
                    apply _lsim._lsim_intro
                    simpa [lsim_supdate_src, trigger, ITree.trigger,
                      itreeS.bind_vis, itreeS.bind_ret_l, sGet] using
                      (lsim_def.lsim_supdate_src
                        (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                        (lw := IstWorld Ist) (my_tid := my_tid)
                        (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                        (R_tgt := Rtgt) (RR := RRl)
                        (self := _lsim (fl_src := fl_src0)
                          (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                          (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                        (ps := true) (pt := pt0) (w := ctx_next)
                        (st_src := (st_src, mr_src'))
                        (st_tgt := (st_tgt, mr_tgt'))
                        (X := lstateT.{g} (GRAUR «Σ»))
                        (run := fun st : lstateT.{g} (GRAUR «Σ») =>
                          (st, st))
                        (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
                          trigger (E := lstateE.{g} (GRAUR «Σ»))
                            (F := lmodE.{g} (GRAUR «Σ»)) EventUnit.{g}
                            (sPut (x.1, Discrete.CMRA.op r0 mr_src')) ;;;
                          ModTr.trans _ (k_src PUnit.unit))
                        (i_tgt := ModTr.trans _ itr_tgt0)
                        (by
                          apply _lsim._lsim_intro
                          simpa [lsim_supdate_src, trigger, ITree.trigger,
                            itreeS.bind_vis, itreeS.bind_ret_l, sPut] using
                            (lsim_def.lsim_supdate_src
                              (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                              (lw := IstWorld Ist) (my_tid := my_tid)
                              (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                              (R_tgt := Rtgt) (RR := RRl)
                              (self := _lsim (fl_src := fl_src0)
                                (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                              (ps := true) (pt := pt0) (w := ctx_next)
                              (st_src := (st_src, mr_src'))
                              (st_tgt := (st_tgt, mr_tgt'))
                              (X := EventUnit.{g})
                              (run := fun _ : lstateT.{g} (GRAUR «Σ») =>
                                ((st_src, Discrete.CMRA.op r0 mr_src'), PUnit.unit))
                              (k_src := fun _ : EventUnit.{g} =>
                                ModTr.trans _ (k_src PUnit.unit))
                              (i_tgt := ModTr.trans _ itr_tgt0)
                              (by
                                have FMR2 :
                                    (Own (Discrete.CMRA.op r0 mr_src') : iProp «Σ») ⊢
                                      iprop(|==> Own (Discrete.CMRA.op
                                        (Discrete.CMRA.op
                                          (Discrete.CMRA.op (ctx_sem ctx_next)
                                            (Discrete.CMRA.op fmr1 r0)) state_res)
                                        mr_tgt')) :=
                                  msim_adequacy_assume_res_src_fmr
                                    (ctx_sem ctx_next) r0 mr_src' mr_tgt'
                                    fmr1 state_res FMR1
                                have VALIDall :=
                                  Own_wand_valid FMR2 hvalid.down.down
                                have VALIDfmr : ✓ (Discrete.CMRA.op fmr1 r0) :=
                                  Discrete.CMRA.valid_op_right
                                    (Discrete.CMRA.valid_op_left
                                      (Discrete.CMRA.valid_op_left VALIDall))
                                exact hunfold_l
                                  (K (Discrete.CMRA.op fmr1 r0) VALIDfmr
                                    (msim_adequacy_fmr_with_own
                                      fmr1 r0 FMR0 CUR)
                                    st_src st_tgt ctx_next
                                    (Discrete.CMRA.op r0 mr_src') mr_tgt' state_res
                                    NODS' NODT' CTXLE' hvalid.down.down
                                    FMR2 STATE')))))))))
    | msim_assume_res_tgt _ _ _ _ r0 _ k_tgt FMR0 CUR K =>
        rcases Own_bupd_split CUR wffmr1 with
          ⟨rOwn, rFMR, SPLIT, Hown, HFMR, VALIDsplit⟩
        let mrNew : GRAUR «Σ» := Discrete.CMRA.op r0 mr_tgt'
        have FMRcont : (Own mr_src' : iProp «Σ») ⊢ iprop(|==>
            Own (Discrete.CMRA.op
              (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) rFMR) state_res)
              mrNew)) :=
          msim_adequacy_tgt_from_fmr_split_map
            (ctx_sem ctx_next) mr_src' mr_tgt' fmr1 state_res
            rOwn rFMR r0 FMR1 SPLIT Hown
        have wf_all_new : ✓ (Discrete.CMRA.op
            (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) rFMR) state_res)
            mrNew) :=
          Own_wand_valid FMRcont WF'
        have WFnew : ✓ mrNew := Discrete.CMRA.valid_op_right wf_all_new
        have WFrFMR : ✓ rFMR := Discrete.CMRA.valid_op_right VALIDsplit
        have CUR2 : (Own rFMR : iProp «Σ») ⊢ iprop(|==> FMR0) := by
          iintro H
          imodintro
          iapply HFMR
          iexact H
        unfold msim_assume_res_tgt
        rw [Red.bind, Red.AssumeRes]
        unfold ModTr.handle_AssumeRes ModTr.get_res itreeV_itree
        simp [ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_tgt, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_tgt
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (i_src := ModTr.trans _ itr_src0)
            (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
              (assume (E := lmodE.{g} (GRAUR «Σ»))
                (✓ (Discrete.CMRA.op r0 x.2)) ;;;
              ModTr.put_res (Discrete.CMRA.op r0 x.2)) ;;;
              ModTr.trans _ (k_tgt PUnit.unit))
            (by
              unfold assume
              simp [trigger, ITree.trigger, itreeS.bind_vis,
                itreeS.bind_ret_l]
              apply _lsim._lsim_intro
              simpa [lsim_take_tgt, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l] using
                (lsim_def.lsim_take_tgt
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := ps0) (pt := true) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventProp.{g} (✓ mrNew))
                  (x := (ULift.up (PLift.up WFnew) :
                    EventProp.{g} (✓ mrNew)))
                  (i_src := ModTr.trans _ itr_src0)
                  (k_tgt := fun _ : EventProp.{g} (✓ mrNew) =>
                    ModTr.put_res mrNew ;;;
                    ModTr.trans _ (k_tgt PUnit.unit))
                  (by
                    unfold ModTr.put_res
                    simp [trigger, ITree.trigger, itreeS.bind_vis,
                      itreeS.bind_ret_l]
                    apply _lsim._lsim_intro
                    simpa [lsim_supdate_tgt, trigger, ITree.trigger,
                      itreeS.bind_vis, itreeS.bind_ret_l, sGet] using
                      (lsim_def.lsim_supdate_tgt
                        (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                        (lw := IstWorld Ist) (my_tid := my_tid)
                        (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                        (R_tgt := Rtgt) (RR := RRl)
                        (self := _lsim (fl_src := fl_src0)
                          (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                          (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                        (ps := ps0) (pt := true) (w := ctx_next)
                        (st_src := (st_src, mr_src'))
                        (st_tgt := (st_tgt, mr_tgt'))
                        (X := lstateT.{g} (GRAUR «Σ»))
                        (run := fun st : lstateT.{g} (GRAUR «Σ») =>
                          (st, st))
                        (i_src := ModTr.trans _ itr_src0)
                        (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
                          trigger (E := lstateE.{g} (GRAUR «Σ»))
                            (F := lmodE.{g} (GRAUR «Σ»)) EventUnit.{g}
                            (sPut (x.1, mrNew)) ;;;
                          ModTr.trans _ (k_tgt PUnit.unit))
                        (by
                          apply _lsim._lsim_intro
                          simpa [lsim_supdate_tgt, trigger, ITree.trigger,
                            itreeS.bind_vis, itreeS.bind_ret_l, sPut] using
                            (lsim_def.lsim_supdate_tgt
                              (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                              (lw := IstWorld Ist) (my_tid := my_tid)
                              (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                              (R_tgt := Rtgt) (RR := RRl)
                              (self := _lsim (fl_src := fl_src0)
                                (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                              (ps := ps0) (pt := true) (w := ctx_next)
                              (st_src := (st_src, mr_src'))
                              (st_tgt := (st_tgt, mr_tgt'))
                              (X := EventUnit.{g})
                              (run := fun _ : lstateT.{g} (GRAUR «Σ») =>
                                ((st_tgt, mrNew), PUnit.unit))
                              (i_src := ModTr.trans _ itr_src0)
                              (k_tgt := fun _ : EventUnit.{g} =>
                                ModTr.trans _ (k_tgt PUnit.unit))
                              (hunfold_l
                                (K rFMR WFrFMR CUR2 st_src st_tgt ctx_next
                                  mr_src' mrNew state_res NODS' NODT' CTXLE'
                                  WF' FMRcont STATE')))))))))
    | msim_assume_src _ _ _ _ iP k_src _ FMR0 CUR K =>
        unfold msim_assume_src
        rw [Red.bind, Red.Assume]
        unfold ModTr.handle_Assume ModTr.get_res itreeV_itree
        simp [ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_src, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_src
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
              (mrNew <- trigger (E := coreE.{g})
                (F := lmodE.{g} (GRAUR «Σ»))
                (EventResource.{g} «Σ»)
                (coreE.Take (EventResource.{g} «Σ»)) ;;
              assume (E := lmodE.{g} (GRAUR «Σ»))
                (✓ mrNew ∧ ((Own mrNew : iProp «Σ») ⊢
                  iprop(|==> (iP ∗ Own x.2)))) ;;;
              ModTr.put_res mrNew) ;;;
              ModTr.trans _ (k_src PUnit.unit))
            (i_tgt := ModTr.trans _ itr_tgt0)
            (by
              apply _lsim._lsim_intro
              simpa [lsim_take_src, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l] using
                (lsim_def.lsim_take_src
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := true) (pt := pt0) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventResource.{g} «Σ»)
                  (k_src := fun mrNew : EventResource.{g} «Σ» =>
                    (assume (E := lmodE.{g} (GRAUR «Σ»))
                      (✓ mrNew ∧ ((Own mrNew : iProp «Σ») ⊢
                        iprop(|==> (iP ∗ Own mr_src')))) ;;;
                    ModTr.put_res mrNew) ;;;
                    ModTr.trans _ (k_src PUnit.unit))
                  (i_tgt := ModTr.trans _ itr_tgt0)
                  (by
                    intro mrNew
                    unfold assume
                    simp [trigger, ITree.trigger, itreeS.bind_vis,
                      itreeS.bind_ret_l]
                    apply _lsim._lsim_intro
                    simpa [lsim_take_src, trigger, ITree.trigger,
                      itreeS.bind_vis, itreeS.bind_ret_l] using
                      (lsim_def.lsim_take_src
                        (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                        (lw := IstWorld Ist) (my_tid := my_tid)
                        (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                        (R_tgt := Rtgt) (RR := RRl)
                        (self := _lsim (fl_src := fl_src0)
                          (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                          (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                        (ps := true) (pt := pt0) (w := ctx_next)
                        (st_src := (st_src, mr_src'))
                        (st_tgt := (st_tgt, mr_tgt'))
                        (X := EventProp.{g}
                          (✓ mrNew ∧ ((Own mrNew : iProp «Σ») ⊢
                            iprop(|==> (iP ∗ Own mr_src')))))
                        (k_src := fun _ : EventProp.{g}
                            (✓ mrNew ∧ ((Own mrNew : iProp «Σ») ⊢
                              iprop(|==> (iP ∗ Own mr_src')))) =>
                          ModTr.put_res mrNew ;;;
                          ModTr.trans _ (k_src PUnit.unit))
                        (i_tgt := ModTr.trans _ itr_tgt0)
                        (by
                          intro hcond
                          unfold ModTr.put_res
                          simp [trigger, ITree.trigger, itreeS.bind_vis,
                            itreeS.bind_ret_l]
                          apply _lsim._lsim_intro
                          simpa [lsim_supdate_src, trigger, ITree.trigger,
                            itreeS.bind_vis, itreeS.bind_ret_l, sGet] using
                            (lsim_def.lsim_supdate_src
                              (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                              (lw := IstWorld Ist) (my_tid := my_tid)
                              (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                              (R_tgt := Rtgt) (RR := RRl)
                              (self := _lsim (fl_src := fl_src0)
                                (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                              (ps := true) (pt := pt0) (w := ctx_next)
                              (st_src := (st_src, mr_src'))
                              (st_tgt := (st_tgt, mr_tgt'))
                              (X := lstateT.{g} (GRAUR «Σ»))
                              (run := fun st : lstateT.{g} (GRAUR «Σ») =>
                                (st, st))
                              (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
                                trigger (E := lstateE.{g} (GRAUR «Σ»))
                                  (F := lmodE.{g} (GRAUR «Σ»))
                                  EventUnit.{g} (sPut (x.1, mrNew)) ;;;
                                ModTr.trans _ (k_src PUnit.unit))
                              (i_tgt := ModTr.trans _ itr_tgt0)
                              (by
                                apply _lsim._lsim_intro
                                simpa [lsim_supdate_src, trigger,
                                  ITree.trigger, itreeS.bind_vis,
                                  itreeS.bind_ret_l, sPut] using
                                  (lsim_def.lsim_supdate_src
                                    (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                                    (lw := IstWorld Ist) (my_tid := my_tid)
                                    (lsim := upaco8 gf_l rr)
                                    (R_src := Rsrc) (R_tgt := Rtgt) (RR := RRl)
                                    (self := _lsim (fl_src := fl_src0)
                                      (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                      (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                                    (ps := true) (pt := pt0) (w := ctx_next)
                                    (st_src := (st_src, mr_src'))
                                    (st_tgt := (st_tgt, mr_tgt'))
                                    (X := EventUnit.{g})
                                    (run := fun _ :
                                        lstateT.{g} (GRAUR «Σ») =>
                                      ((st_src, mrNew), PUnit.unit))
                                    (k_src := fun _ : EventUnit.{g} =>
                                      ModTr.trans _ (k_src PUnit.unit))
                                    (i_tgt := ModTr.trans _ itr_tgt0)
                                    (by
                                      have Hcond :
                                          (Own mrNew : iProp «Σ») ⊢
                                            iprop(|==> (iP ∗ Own mr_src')) :=
                                        hcond.down.down.2
                                      rcases Own_bupd_split Hcond
                                          hcond.down.down.1 with
                                        ⟨rP, rOld, SPLIT, HP, Hsrc, _⟩
                                      have FMR2 :
                                          (Own mrNew : iProp «Σ») ⊢ iprop(|==>
                                            Own (Discrete.CMRA.op
                                              (Discrete.CMRA.op
                                                (Discrete.CMRA.op (ctx_sem ctx_next)
                                                  (Discrete.CMRA.op fmr1 rP)) state_res)
                                              mr_tgt')) :=
                                        msim_adequacy_assume_src_fmr
                                          (ctx_sem ctx_next) mrNew rP rOld
                                          mr_src' mr_tgt' fmr1 state_res
                                          SPLIT Hsrc FMR1
                                      have VALIDall := Own_wand_valid FMR2
                                        hcond.down.down.1
                                      have VALIDfmr : ✓ (Discrete.CMRA.op fmr1 rP) :=
                                        Discrete.CMRA.valid_op_right
                                          (Discrete.CMRA.valid_op_left
                                            (Discrete.CMRA.valid_op_left VALIDall))
                                      exact hunfold_l
                                        (K (Discrete.CMRA.op fmr1 rP) VALIDfmr
                                          (msim_adequacy_fmr_with_prop
                                            fmr1 rP iP FMR0 CUR HP)
                                          st_src st_tgt ctx_next mrNew mr_tgt'
                                          state_res NODS' NODT' CTXLE'
                                          hcond.down.down.1 FMR2
                                          STATE')))))))))))
    | msim_assume_tgt _ _ _ _ iP _ k_tgt FMR0 CUR K =>
        rcases Own_bupd_split CUR wffmr1 with
          ⟨rP, rFMR, SPLIT, HP, HFMR, VALIDsplit⟩
        let mrNew : GRAUR «Σ» := Discrete.CMRA.op rP mr_tgt'
        have Cond : (Own mrNew : iProp «Σ») ⊢
            iprop(|==> (iP ∗ Own mr_tgt')) :=
          msim_adequacy_assume_tgt_cond rP mr_tgt' iP HP
        have FMRcont : (Own mr_src' : iProp «Σ») ⊢ iprop(|==>
            Own (Discrete.CMRA.op
              (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) rFMR) state_res)
              mrNew)) :=
          msim_adequacy_tgt_from_fmr_split
            (ctx_sem ctx_next) mr_src' mr_tgt' fmr1 state_res
            rP rFMR FMR1 SPLIT
        have wf_all_new : ✓ (Discrete.CMRA.op
            (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) rFMR) state_res)
            mrNew) := Own_wand_valid FMRcont WF'
        have WFnew : ✓ mrNew := Discrete.CMRA.valid_op_right wf_all_new
        have WFrFMR : ✓ rFMR := Discrete.CMRA.valid_op_right VALIDsplit
        have CUR2 : (Own rFMR : iProp «Σ») ⊢ iprop(|==> FMR0) := by
          iintro H
          imodintro
          iapply HFMR
          iexact H
        unfold msim_assume_tgt
        rw [Red.bind, Red.Assume]
        unfold ModTr.handle_Assume ModTr.get_res itreeV_itree
        simp [ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_tgt, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_tgt
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (i_src := ModTr.trans _ itr_src0)
            (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
              (mr <- trigger (E := coreE.{g})
                (F := lmodE.{g} (GRAUR «Σ»))
                (EventResource.{g} «Σ»)
                (coreE.Take (EventResource.{g} «Σ»)) ;;
              assume (E := lmodE.{g} (GRAUR «Σ»))
                (✓ mr ∧ ((Own mr : iProp «Σ») ⊢
                  iprop(|==> (iP ∗ Own x.2)))) ;;;
              ModTr.put_res mr) ;;;
              ModTr.trans _ (k_tgt PUnit.unit))
            (by
              apply _lsim._lsim_intro
              simpa [lsim_take_tgt, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l] using
                (lsim_def.lsim_take_tgt
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := ps0) (pt := true) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventResource.{g} «Σ») (x := mrNew)
                  (i_src := ModTr.trans _ itr_src0)
                  (k_tgt := fun mr : EventResource.{g} «Σ» =>
                    (assume (E := lmodE.{g} (GRAUR «Σ»))
                      (✓ mr ∧ ((Own mr : iProp «Σ») ⊢
                        iprop(|==> (iP ∗ Own mr_tgt')))) ;;;
                    ModTr.put_res mr) ;;;
                    ModTr.trans _ (k_tgt PUnit.unit))
                  (by
                    unfold assume
                    simp [trigger, ITree.trigger, itreeS.bind_vis,
                      itreeS.bind_ret_l]
                    apply _lsim._lsim_intro
                    simpa [lsim_take_tgt, trigger, ITree.trigger,
                      itreeS.bind_vis, itreeS.bind_ret_l] using
                      (lsim_def.lsim_take_tgt
                        (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                        (lw := IstWorld Ist) (my_tid := my_tid)
                        (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                        (R_tgt := Rtgt) (RR := RRl)
                        (self := _lsim (fl_src := fl_src0)
                          (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                          (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                        (ps := ps0) (pt := true) (w := ctx_next)
                        (st_src := (st_src, mr_src'))
                        (st_tgt := (st_tgt, mr_tgt'))
                        (X := EventProp.{g}
                          (✓ mrNew ∧ ((Own mrNew : iProp «Σ») ⊢
                            iprop(|==> (iP ∗ Own mr_tgt')))))
                        (x := (ULift.up (PLift.up ⟨WFnew, Cond⟩) :
                          EventProp.{g}
                            (✓ mrNew ∧ ((Own mrNew : iProp «Σ») ⊢
                              iprop(|==> (iP ∗ Own mr_tgt'))))))
                        (i_src := ModTr.trans _ itr_src0)
                        (k_tgt := fun _ : EventProp.{g}
                            (✓ mrNew ∧ ((Own mrNew : iProp «Σ») ⊢
                              iprop(|==> (iP ∗ Own mr_tgt')))) =>
                          ModTr.put_res mrNew ;;;
                          ModTr.trans _ (k_tgt PUnit.unit))
                        (by
                          unfold ModTr.put_res
                          simp [trigger, ITree.trigger, itreeS.bind_vis,
                            itreeS.bind_ret_l]
                          apply _lsim._lsim_intro
                          simpa [lsim_supdate_tgt, trigger, ITree.trigger,
                            itreeS.bind_vis, itreeS.bind_ret_l, sGet] using
                            (lsim_def.lsim_supdate_tgt
                              (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                              (lw := IstWorld Ist) (my_tid := my_tid)
                              (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                              (R_tgt := Rtgt) (RR := RRl)
                              (self := _lsim (fl_src := fl_src0)
                                (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                              (ps := ps0) (pt := true) (w := ctx_next)
                              (st_src := (st_src, mr_src'))
                              (st_tgt := (st_tgt, mr_tgt'))
                              (X := lstateT.{g} (GRAUR «Σ»))
                              (run := fun st : lstateT.{g} (GRAUR «Σ») =>
                                (st, st))
                              (i_src := ModTr.trans _ itr_src0)
                              (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
                                trigger (E := lstateE.{g} (GRAUR «Σ»))
                                  (F := lmodE.{g} (GRAUR «Σ»))
                                  EventUnit.{g} (sPut (x.1, mrNew)) ;;;
                                ModTr.trans _ (k_tgt PUnit.unit))
                              (by
                                apply _lsim._lsim_intro
                                simpa [lsim_supdate_tgt, trigger,
                                  ITree.trigger, itreeS.bind_vis,
                                  itreeS.bind_ret_l, sPut] using
                                  (lsim_def.lsim_supdate_tgt
                                    (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                                    (lw := IstWorld Ist) (my_tid := my_tid)
                                    (lsim := upaco8 gf_l rr)
                                    (R_src := Rsrc) (R_tgt := Rtgt) (RR := RRl)
                                    (self := _lsim (fl_src := fl_src0)
                                      (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                      (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                                    (ps := ps0) (pt := true) (w := ctx_next)
                                    (st_src := (st_src, mr_src'))
                                    (st_tgt := (st_tgt, mr_tgt'))
                                    (X := EventUnit.{g})
                                    (run := fun _ :
                                        lstateT.{g} (GRAUR «Σ») =>
                                      ((st_tgt, mrNew), PUnit.unit))
                                    (i_src := ModTr.trans _ itr_src0)
                                    (k_tgt := fun _ : EventUnit.{g} =>
                                      ModTr.trans _ (k_tgt PUnit.unit))
                                    (hunfold_l
                                      (K rFMR WFrFMR CUR2 st_src st_tgt
                                        ctx_next mr_src' mrNew state_res
                                        NODS' NODT' CTXLE' WF' FMRcont
                                        STATE')))))))))))
    | msim_guarantee_src _ _ _ _ iP k_src _ FMR0 CUR K =>
        rcases Own_bupd_split CUR wffmr1 with
          ⟨rP, rFMR, SPLIT, HP, HFMR, VALIDsplit⟩
        let mrNew : GRAUR «Σ» := Discrete.CMRA.op
          (Discrete.CMRA.op (Discrete.CMRA.op (ctx_sem ctx_next) rFMR) state_res) mr_tgt'
        have Cond : (Own mr_src' : iProp «Σ») ⊢
            iprop(|==> (iP ∗ Own mrNew)) :=
          msim_adequacy_src_split_new
            (ctx_sem ctx_next) mr_src' mr_tgt' fmr1 state_res
            rP rFMR iP FMR1 SPLIT HP
        have CondOwn : (Own mr_src' : iProp «Σ») ⊢
            iprop(|==> Own mrNew) := by
          iintro Hsrc
          imod Cond $$ Hsrc with ⟨_, Hnew⟩
          imodintro
          iexact Hnew
        have WFnew : ✓ mrNew := Own_wand_valid CondOwn WF'
        have WFrFMR : ✓ rFMR := Discrete.CMRA.valid_op_right VALIDsplit
        have CUR2 : (Own rFMR : iProp «Σ») ⊢ iprop(|==> FMR0) := by
          iintro H
          imodintro
          iapply HFMR
          iexact H
        unfold msim_guarantee_src
        rw [Red.bind, Red.Guarantee]
        unfold ModTr.handle_Guarantee ModTr.get_res itreeV_itree
        simp [ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_src, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_src
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
              (mr <- trigger (E := coreE.{g})
                (F := lmodE.{g} (GRAUR «Σ»))
                (EventResource.{g} «Σ»)
                (coreE.Choose (EventResource.{g} «Σ»)) ;;
              guarantee (E := lmodE.{g} (GRAUR «Σ»))
                (✓ mr ∧ ((Own x.2 : iProp «Σ») ⊢
                  iprop(|==> (iP ∗ Own mr)))) ;;;
              ModTr.put_res mr) ;;;
              ModTr.trans _ (k_src PUnit.unit))
            (i_tgt := ModTr.trans _ itr_tgt0)
            (by
              apply _lsim._lsim_intro
              simpa [lsim_choose_src, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l] using
                (lsim_def.lsim_choose_src
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := true) (pt := pt0) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventResource.{g} «Σ») (x := mrNew)
                  (k_src := fun mr : EventResource.{g} «Σ» =>
                    (guarantee (E := lmodE.{g} (GRAUR «Σ»))
                      (✓ mr ∧ ((Own mr_src' : iProp «Σ») ⊢
                        iprop(|==> (iP ∗ Own mr)))) ;;;
                    ModTr.put_res mr) ;;;
                    ModTr.trans _ (k_src PUnit.unit))
                  (i_tgt := ModTr.trans _ itr_tgt0)
                  (by
                    unfold guarantee
                    simp [trigger, ITree.trigger, itreeS.bind_vis,
                      itreeS.bind_ret_l]
                    apply _lsim._lsim_intro
                    simpa [lsim_choose_src, trigger, ITree.trigger,
                      itreeS.bind_vis, itreeS.bind_ret_l] using
                      (lsim_def.lsim_choose_src
                        (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                        (lw := IstWorld Ist) (my_tid := my_tid)
                        (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                        (R_tgt := Rtgt) (RR := RRl)
                        (self := _lsim (fl_src := fl_src0)
                          (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                          (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                        (ps := true) (pt := pt0) (w := ctx_next)
                        (st_src := (st_src, mr_src'))
                        (st_tgt := (st_tgt, mr_tgt'))
                        (X := EventProp.{g}
                          (✓ mrNew ∧ ((Own mr_src' : iProp «Σ») ⊢
                            iprop(|==> (iP ∗ Own mrNew)))))
                        (x := (ULift.up (PLift.up ⟨WFnew, Cond⟩) :
                          EventProp.{g}
                            (✓ mrNew ∧ ((Own mr_src' : iProp «Σ») ⊢
                              iprop(|==> (iP ∗ Own mrNew))))))
                        (k_src := fun _ : EventProp.{g}
                            (✓ mrNew ∧ ((Own mr_src' : iProp «Σ») ⊢
                              iprop(|==> (iP ∗ Own mrNew)))) =>
                          ModTr.put_res mrNew ;;;
                          ModTr.trans _ (k_src PUnit.unit))
                        (i_tgt := ModTr.trans _ itr_tgt0)
                        (by
                          unfold ModTr.put_res
                          simp [trigger, ITree.trigger, itreeS.bind_vis,
                            itreeS.bind_ret_l]
                          apply _lsim._lsim_intro
                          simpa [lsim_supdate_src, trigger, ITree.trigger,
                            itreeS.bind_vis, itreeS.bind_ret_l, sGet] using
                            (lsim_def.lsim_supdate_src
                              (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                              (lw := IstWorld Ist) (my_tid := my_tid)
                              (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                              (R_tgt := Rtgt) (RR := RRl)
                              (self := _lsim (fl_src := fl_src0)
                                (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                              (ps := true) (pt := pt0) (w := ctx_next)
                              (st_src := (st_src, mr_src'))
                              (st_tgt := (st_tgt, mr_tgt'))
                              (X := lstateT.{g} (GRAUR «Σ»))
                              (run := fun st : lstateT.{g} (GRAUR «Σ») =>
                                (st, st))
                              (k_src := fun x : lstateT.{g} (GRAUR «Σ») =>
                                trigger (E := lstateE.{g} (GRAUR «Σ»))
                                  (F := lmodE.{g} (GRAUR «Σ»))
                                  EventUnit.{g} (sPut (x.1, mrNew)) ;;;
                                ModTr.trans _ (k_src PUnit.unit))
                              (i_tgt := ModTr.trans _ itr_tgt0)
                              (by
                                apply _lsim._lsim_intro
                                simpa [lsim_supdate_src, trigger,
                                  ITree.trigger, itreeS.bind_vis,
                                  itreeS.bind_ret_l, sPut] using
                                  (lsim_def.lsim_supdate_src
                                    (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                                    (lw := IstWorld Ist) (my_tid := my_tid)
                                    (lsim := upaco8 gf_l rr)
                                    (R_src := Rsrc) (R_tgt := Rtgt) (RR := RRl)
                                    (self := _lsim (fl_src := fl_src0)
                                      (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                      (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                                    (ps := true) (pt := pt0) (w := ctx_next)
                                    (st_src := (st_src, mr_src'))
                                    (st_tgt := (st_tgt, mr_tgt'))
                                    (X := EventUnit.{g})
                                    (run := fun _ :
                                        lstateT.{g} (GRAUR «Σ») =>
                                      ((st_src, mrNew), PUnit.unit))
                                    (k_src := fun _ : EventUnit.{g} =>
                                      ModTr.trans _ (k_src PUnit.unit))
                                    (i_tgt := ModTr.trans _ itr_tgt0)
                                    (hunfold_l
                                      (K rFMR WFrFMR CUR2 st_src st_tgt
                                        ctx_next mrNew mr_tgt' state_res
                                        NODS' NODT' CTXLE' WFnew
                                        (msim_adequacy_exact_fmr
                                          (ctx_sem ctx_next) rFMR state_res
                                          mr_tgt') STATE')))))))))))
    | msim_guarantee_tgt _ _ _ _ iP _ k_tgt FMR0 CUR K =>
        unfold msim_guarantee_tgt
        rw [Red.bind, Red.Guarantee]
        unfold ModTr.handle_Guarantee ModTr.get_res itreeV_itree
        simp [ITree.trigger, itreeS.bind_vis, itreeS.bind_ret_l]
        apply _lsim._lsim_intro
        simpa [lsim_supdate_tgt, trigger, ITree.trigger, itreeS.bind_vis,
          itreeS.bind_ret_l, sGet] using!
          (lsim_def.lsim_supdate_tgt
            (fl_src := fl_src0) (fl_tgt := fl_tgt0)
            (lw := IstWorld Ist) (my_tid := my_tid)
            (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
            (RR := RRl)
            (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
              (lw := IstWorld Ist) (my_tid := my_tid) (upaco8 gf_l rr) RRl)
            (ps := ps0) (pt := pt0) (w := ctx_next)
            (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
            (X := lstateT.{g} (GRAUR «Σ»))
            (run := fun st : lstateT.{g} (GRAUR «Σ») => (st, st))
            (i_src := ModTr.trans _ itr_src0)
            (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
              (mrNew <- trigger (E := coreE.{g})
                (F := lmodE.{g} (GRAUR «Σ»))
                (EventResource.{g} «Σ»)
                (coreE.Choose (EventResource.{g} «Σ»)) ;;
              guarantee (E := lmodE.{g} (GRAUR «Σ»))
                (✓ mrNew ∧ ((Own x.2 : iProp «Σ») ⊢
                  iprop(|==> (iP ∗ Own mrNew)))) ;;;
              ModTr.put_res mrNew) ;;;
              ModTr.trans _ (k_tgt PUnit.unit))
            (by
              apply _lsim._lsim_intro
              simpa [lsim_choose_tgt, trigger, ITree.trigger,
                itreeS.bind_vis, itreeS.bind_ret_l] using
                (lsim_def.lsim_choose_tgt
                  (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                  (lw := IstWorld Ist) (my_tid := my_tid)
                  (lsim := upaco8 gf_l rr) (R_src := Rsrc) (R_tgt := Rtgt)
                  (RR := RRl)
                  (self := _lsim (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                    (lw := IstWorld Ist) (my_tid := my_tid)
                    (upaco8 gf_l rr) RRl)
                  (ps := ps0) (pt := true) (w := ctx_next)
                  (st_src := (st_src, mr_src'))
                  (st_tgt := (st_tgt, mr_tgt'))
                  (X := EventResource.{g} «Σ»)
                  (i_src := ModTr.trans _ itr_src0)
                  (k_tgt := fun mrNew : EventResource.{g} «Σ» =>
                    (guarantee (E := lmodE.{g} (GRAUR «Σ»))
                      (✓ mrNew ∧ ((Own mr_tgt' : iProp «Σ») ⊢
                        iprop(|==> (iP ∗ Own mrNew)))) ;;;
                    ModTr.put_res mrNew) ;;;
                    ModTr.trans _ (k_tgt PUnit.unit))
                  (by
                    intro mrNew
                    unfold guarantee
                    simp [trigger, ITree.trigger, itreeS.bind_vis,
                      itreeS.bind_ret_l]
                    apply _lsim._lsim_intro
                    simpa [lsim_choose_tgt, trigger, ITree.trigger,
                      itreeS.bind_vis, itreeS.bind_ret_l] using
                      (lsim_def.lsim_choose_tgt
                        (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                        (lw := IstWorld Ist) (my_tid := my_tid)
                        (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                        (R_tgt := Rtgt) (RR := RRl)
                        (self := _lsim (fl_src := fl_src0)
                          (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                          (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                        (ps := ps0) (pt := true) (w := ctx_next)
                        (st_src := (st_src, mr_src'))
                        (st_tgt := (st_tgt, mr_tgt'))
                        (X := EventProp.{g}
                          (✓ mrNew ∧ ((Own mr_tgt' : iProp «Σ») ⊢
                            iprop(|==> (iP ∗ Own mrNew)))))
                        (i_src := ModTr.trans _ itr_src0)
                        (k_tgt := fun _ : EventProp.{g}
                            (✓ mrNew ∧ ((Own mr_tgt' : iProp «Σ») ⊢
                              iprop(|==> (iP ∗ Own mrNew)))) =>
                          ModTr.put_res mrNew ;;;
                          ModTr.trans _ (k_tgt PUnit.unit))
                        (by
                          intro hcond
                          unfold ModTr.put_res
                          simp [trigger, ITree.trigger, itreeS.bind_vis,
                            itreeS.bind_ret_l]
                          apply _lsim._lsim_intro
                          simpa [lsim_supdate_tgt, trigger, ITree.trigger,
                            itreeS.bind_vis, itreeS.bind_ret_l, sGet] using
                            (lsim_def.lsim_supdate_tgt
                              (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                              (lw := IstWorld Ist) (my_tid := my_tid)
                              (lsim := upaco8 gf_l rr) (R_src := Rsrc)
                              (R_tgt := Rtgt) (RR := RRl)
                              (self := _lsim (fl_src := fl_src0)
                                (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                              (ps := ps0) (pt := true) (w := ctx_next)
                              (st_src := (st_src, mr_src'))
                              (st_tgt := (st_tgt, mr_tgt'))
                              (X := lstateT.{g} (GRAUR «Σ»))
                              (run := fun st : lstateT.{g} (GRAUR «Σ») =>
                                (st, st))
                              (i_src := ModTr.trans _ itr_src0)
                              (k_tgt := fun x : lstateT.{g} (GRAUR «Σ») =>
                                trigger (E := lstateE.{g} (GRAUR «Σ»))
                                  (F := lmodE.{g} (GRAUR «Σ»))
                                  EventUnit.{g} (sPut (x.1, mrNew)) ;;;
                                ModTr.trans _ (k_tgt PUnit.unit))
                              (by
                                apply _lsim._lsim_intro
                                simpa [lsim_supdate_tgt, trigger,
                                  ITree.trigger, itreeS.bind_vis,
                                  itreeS.bind_ret_l, sPut] using
                                  (lsim_def.lsim_supdate_tgt
                                    (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                                    (lw := IstWorld Ist) (my_tid := my_tid)
                                    (lsim := upaco8 gf_l rr)
                                    (R_src := Rsrc) (R_tgt := Rtgt) (RR := RRl)
                                    (self := _lsim (fl_src := fl_src0)
                                      (fl_tgt := fl_tgt0) (lw := IstWorld Ist)
                                      (my_tid := my_tid) (upaco8 gf_l rr) RRl)
                                    (ps := ps0) (pt := true) (w := ctx_next)
                                    (st_src := (st_src, mr_src'))
                                    (st_tgt := (st_tgt, mr_tgt'))
                                    (X := EventUnit.{g})
                                    (run := fun _ :
                                        lstateT.{g} (GRAUR «Σ») =>
                                      ((st_tgt, mrNew), PUnit.unit))
                                    (i_src := ModTr.trans _ itr_src0)
                                    (k_tgt := fun _ : EventUnit.{g} =>
                                      ModTr.trans _ (k_tgt PUnit.unit))
                                    (by
                                      have wf_all : ✓ (Discrete.CMRA.op
                                          (Discrete.CMRA.op
                                            (Discrete.CMRA.op (ctx_sem ctx_next) fmr1)
                                            state_res) mr_tgt') :=
                                        Own_wand_valid FMR1 WF'
                                      have wftgt : ✓ mr_tgt' :=
                                        Discrete.CMRA.valid_op_right wf_all
                                      have Hcond :
                                          (Own mr_tgt' : iProp «Σ») ⊢ iprop(|==>
                                            (iP ∗ Own mrNew)) :=
                                        hcond.down.down.2
                                      rcases Own_bupd_split Hcond wftgt with
                                        ⟨rP, rRest, SPLIT, HP, Hnew, _⟩
                                      have FMR2 :
                                          (Own mr_src' : iProp «Σ») ⊢ iprop(|==>
                                            Own (Discrete.CMRA.op
                                              (Discrete.CMRA.op
                                                (Discrete.CMRA.op (ctx_sem ctx_next)
                                                  (Discrete.CMRA.op fmr1 rP)) state_res)
                                              mrNew)) :=
                                        msim_adequacy_tgt_split_fmr
                                          (ctx_sem ctx_next) mr_src' mr_tgt'
                                          mrNew rP rRest fmr1 state_res
                                          FMR1 SPLIT Hnew
                                      have VALIDall := Own_wand_valid FMR2 WF'
                                      have VALIDfmr : ✓ (Discrete.CMRA.op fmr1 rP) :=
                                        Discrete.CMRA.valid_op_right
                                          (Discrete.CMRA.valid_op_left
                                            (Discrete.CMRA.valid_op_left VALIDall))
                                      exact hunfold_l
                                        (K (Discrete.CMRA.op fmr1 rP) VALIDfmr
                                          (msim_adequacy_fmr_with_prop
                                            fmr1 rP iP FMR0 CUR HP)
                                          st_src st_tgt ctx_next mr_src' mrNew
                                          state_res NODS' NODT' CTXLE' WF'
                                          FMR2 STATE')))))))))))
    | msim_spawn _ _ _ _ fn arg k_src k_tgt K =>
        unfold msim_spawn_src msim_spawn_tgt
        rw [Red.bind, Red.bind]
        rw [Red.spawn]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_spawn
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (fn := fn) (varg := arg)
          (k_src := fun tid => ModTr.trans _ (k_src (ULift.up tid)))
          (k_tgt := fun tid => ModTr.trans _ (k_tgt (ULift.up tid)))
        intro tid
        have Hctx :
            ctx_sem (ctx_next ++ [(Discrete.CMRA.unit : GRAUR «Σ»)]) =
              ctx_sem ctx_next := by
          unfold ctx_sem
          rw [Iris.Algebra.BigOpL.bigOpL_snoc_eq]
          exact Discrete.CMRA.unit_right_id _
        have CTXLEapp : le_mine (IstWorld Ist) my_tid ctx0
            (ctx_next ++ [(Discrete.CMRA.unit : GRAUR «Σ»)]) := by
          constructor
          · exact Nat.le_trans CTXLE'.1
              (List.Sublist.length_le
                (List.sublist_append_left ctx_next
                  [(Discrete.CMRA.unit : GRAUR «Σ»)]))
          · intro wi Hwi
            rcases CTXLE'.2 wi Hwi with ⟨wi', Hwi', Heq⟩
            exact ⟨wi', Iris.Std.List.lookup_app_l_Some
              (l2 := [(Discrete.CMRA.unit : GRAUR «Σ»)]) Hwi', Heq⟩
        have FMRapp : (Own mr_src' : iProp «Σ») ⊢ iprop(|==>
            Own (Discrete.CMRA.op
              (Discrete.CMRA.op
                (Discrete.CMRA.op
                  (ctx_sem (ctx_next ++ [(Discrete.CMRA.unit : GRAUR «Σ»)]))
                  fmr1) state_res) mr_tgt')) := by
          rw [Hctx]
          exact FMR1
        exact hunfold_l
          (K (ULift.up tid) st_src st_tgt
            (ctx_next ++ [(Discrete.CMRA.unit : GRAUR «Σ»)])
            mr_src' mr_tgt' state_res NODS' NODT' CTXLEapp WF'
            FMRapp STATE')
    | msim_yield _ _ _ _ tid k_src k_tgt FR INV K =>
        rcases Own_bupd_split INV wffmr1 with
          ⟨ist, frame, UPDinv, Hist, Hframe, _⟩
        have INnext : my_tid < ctx_next.length :=
          le_mine_in my_tid ctx0 ctx_next CTXLE' «TID»
        unfold msim_yield_src msim_yield_tgt
        rw [Red.bind, Red.bind]
        rw [Red.yield]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_yield (w0 := ctx_add my_tid ctx_next frame)
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (tid := tid)
          (k_src := fun _ => ModTr.trans _ (k_src PUnit.unit))
          (k_tgt := fun _ => ModTr.trans _ (k_tgt PUnit.unit))
        · exact ctx_set_le_others my_tid ctx_next
            (Discrete.CMRA.op (ctx_next[my_tid]?.getD Discrete.CMRA.unit) frame)
        · exact interp_inv.interp_inv_intro
            (ctx_add my_tid ctx_next frame) mr_src' mr_tgt'
            st_src st_tgt ist state_res WF'
            (msim_adequacy_call_entry my_tid ctx_next mr_src' mr_tgt'
              fmr1 ist frame state_res INnext FMR1 UPDinv)
            (by
              iintro H
              imodintro
              iapply Hist
              iexact H)
            STATE' NODS' NODT'
        · intro w1 st_src0 st_tgt0 WLE WF0
          cases WF0 with
          | interp_inv_intro mr_src0 mr_tgt0 st_src1 st_tgt1 mr0 state_res0
              WFsrc MRS MR STATE0 NODS0 NODT0 =>
              have CTXLEcont : le_mine (IstWorld Ist) my_tid ctx0
                  (ctx_set my_tid w1 (ctx_next[my_tid]?.getD Discrete.CMRA.unit)) :=
                ctx_add_restore_le_mine my_tid ctx0 ctx_next w1 frame
                  CTXLE' «TID» WLE
              have FMRcont : (Own mr_src0 : iProp «Σ») ⊢ iprop(|==>
                  Own (Discrete.CMRA.op
                    (Discrete.CMRA.op
                      (Discrete.CMRA.op
                        (ctx_sem (ctx_set my_tid w1
                          (ctx_next[my_tid]?.getD Discrete.CMRA.unit)))
                        (Discrete.CMRA.op frame mr0))
                      state_res0)
                    mr_tgt0)) :=
                msim_adequacy_call_exit my_tid ctx_next w1 mr_src0 mr_tgt0
                  mr0 frame state_res0 INnext WLE MRS
              have VALIDall := Own_wand_valid FMRcont WFsrc
              have VALIDframe : ✓ (Discrete.CMRA.op frame mr0) :=
                Discrete.CMRA.valid_op_right
                  (Discrete.CMRA.valid_op_left (Discrete.CMRA.valid_op_left VALIDall))
              have MRcont : (Own (Discrete.CMRA.op frame mr0) : iProp «Σ») ⊢
                  iprop(|==> (Ist ∗ FR)) := by
                rw [Own_op]
                iintro ⟨HframeOwn, Hmr⟩
                imod MR $$ Hmr with HIst
                ihave HFR := Hframe $$ HframeOwn
                imodintro
                iframe
              have SIMrest := hunfold_l
                (K (Discrete.CMRA.op frame mr0) VALIDframe MRcont
                  st_src1 st_tgt1
                  (ctx_set my_tid w1 (ctx_next[my_tid]?.getD Discrete.CMRA.unit))
                  mr_src0 mr_tgt0 state_res0 NODS0 NODT0 CTXLEcont WFsrc
                  FMRcont STATE0)
              exact lsim_wmon (fl_src := fl_src0) (fl_tgt := fl_tgt0)
                (lw := IstWorld Ist) (my_tid := my_tid)
                (self := upaco8 gf_l rr) RRl w1
                (ctx_set my_tid w1 (ctx_next[my_tid]?.getD Discrete.CMRA.unit))
                true true
                ((st_src1, mr_src0), ModTr.trans _ (k_src PUnit.unit))
                ((st_tgt1, mr_tgt0), ModTr.trans _ (k_tgt PUnit.unit))
                SIMrest
                (ctx_set_le_others my_tid w1
                  (ctx_next[my_tid]?.getD Discrete.CMRA.unit))
    | msim_gettid _ _ _ _ k_src k_tgt K =>
        unfold msim_gettid_src msim_gettid_tgt
        rw [Red.bind, Red.bind]
        rw [Red.call]
        apply _lsim._lsim_intro
        apply lsim_def.lsim_gettid
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (k_src := fun tid => ModTr.trans _ (k_src (ULift.up tid)))
          (k_tgt := fun tid => ModTr.trans _ (k_tgt (ULift.up tid)))
        intro tid
        exact hunfold_l
          (K (ULift.up tid) st_src st_tgt ctx_next mr_src' mr_tgt' state_res
            NODS' NODT' CTXLE' WF' FMR1 STATE')
    | msim_call_none _ _ _ _ fn varg k_src _ CLOSED FUN =>
        unfold msim_call_src
        rw [Red.bind, Red.call]
        have FUN0 : PartialMap.get? fl_src0 (fname.funid fn) = none := by
          rw [FLS]
          change (Std.ExtTreeMap.map (fun x f => ModTr.trans_fnsem f)
            (omap_id fl_src))[fname.funid fn]? = none
          rw [Std.ExtTreeMap.getElem?_map]
          change Option.map (fun f => ModTr.trans_fnsem f)
            (PartialMap.get? (omap_id fl_src) (fname.funid fn)) = none
          rw [lookup_omap_id]
          cases Hlookup : PartialMap.get? fl_src (fname.funid fn) with
          | none => rfl
          | some ov =>
              cases ov with
              | none => rfl
              | some f => simp [Hlookup] at FUN
        apply _lsim._lsim_intro
        apply lsim_def.lsim_call_none
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (fn := fn) (varg := varg)
          (k_src := fun x => ModTr.trans _ (k_src x))
          (i_tgt := ModTr.trans _ itr_tgt0)
        exact FUN0
    | msim_spawn_none _ _ _ _ fn varg k_src _ CLOSED FUN =>
        unfold msim_spawn_src
        rw [Red.bind, Red.spawn]
        have FUN0 : PartialMap.get? fl_src0 (fname.funid fn) = none := by
          rw [FLS]
          change (Std.ExtTreeMap.map (fun x f => ModTr.trans_fnsem f)
            (omap_id fl_src))[fname.funid fn]? = none
          rw [Std.ExtTreeMap.getElem?_map]
          change Option.map (fun f => ModTr.trans_fnsem f)
            (PartialMap.get? (omap_id fl_src) (fname.funid fn)) = none
          rw [lookup_omap_id]
          cases Hlookup : PartialMap.get? fl_src (fname.funid fn) with
          | none => rfl
          | some ov =>
              cases ov with
              | none => rfl
              | some f => simp [Hlookup] at FUN
        apply _lsim._lsim_intro
        apply lsim_def.lsim_spawn_none
          (st_src := (st_src, mr_src')) (st_tgt := (st_tgt, mr_tgt'))
          (fn := fn) (varg := varg)
          (k_src := fun tid => ModTr.trans _ (k_src (ULift.up tid)))
          (i_tgt := ModTr.trans _ itr_tgt0)
        exact FUN0
    | msim_progress _ itr_src' itr_tgt' _ SIM0 =>
        apply _lsim._lsim_intro
        apply lsim_def.lsim_progress (w0 := ctx_next)
        · exact le_others_refl (IstWorld Ist) my_tid ctx_next
        · rcases SIM0 with hp | hbot
          · exact Or.inr
              (CIH Rsrc Rtgt RRl false false ctx_next
                ((st_src, mr_src'), ModTr.trans _ itr_src0)
                ((st_tgt, mr_tgt'), ModTr.trans _ itr_tgt0)
                ⟨rfl, rfl, HEq.rfl, st_src, st_tgt, itr_src0, itr_tgt0,
                  mr_src', mr_tgt', fmr1, state_res, HEq.rfl, HEq.rfl,
                  hp, NODS', NODT', CTXLE', WF', FMR1, STATE'⟩)
          · exact False.elim hbot
  · exact ⟨rfl, rfl, HEq.rfl, st_src, st_tgt, itr_src, itr_tgt,
      mr_src, mr_tgt, fmr, state_res, HEq.rfl, HEq.rfl, SIM,
      NODUPS, NODUPT, CTXLE, WF, FMR, STATE⟩

end MSIM_ADEQUACY_DEFINITIONS

end CRIS
