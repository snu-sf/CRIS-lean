/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.MInline
public import CRIS.Simulations.CtxRefine.ClosedAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Module inlining elimination

Lean port of `theories/cancellation/MInlineElim.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

attribute [local instance_reducible] IstEq MInline.inline inline_fsem

universe g u

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [α : GAT.t.{g+1}]
variable [β : GATIntp.t (iProp «Σ») α]
variable {τ : TypG.t.{g+1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

private theorem msim_choose_src_raw_eq_inline_elim
    {X : Type (g+1)} {R : Type r}
    (k : X → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Choose X)) k =
      msim_choose_src («Σ» := «Σ») (X := X) k := by
  rfl

private theorem msim_choose_tgt_raw_eq_inline_elim
    {X : Type (g+1)} {R : Type r}
    (k : X → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Choose X)) k =
      msim_choose_tgt («Σ» := «Σ») (X := X) k := by
  rfl

private theorem msim_take_src_raw_eq_inline_elim
    {X : Type (g+1)} {R : Type r}
    (k : X → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Take X)) k =
      msim_take_src («Σ» := «Σ») (X := X) k := by
  rfl

private theorem msim_take_tgt_raw_eq_inline_elim
    {X : Type (g+1)} {R : Type r}
    (k : X → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          X (coreE.Take X)) k =
      msim_take_tgt («Σ» := «Σ») (X := X) k := by
  rfl

private theorem msim_take_src_vis_empty_eq_inline_elim
    {R : Type r}
    (k : EventProp.{g} False → itree (crisE.{g} «Σ») R) :
    (Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
        (fun x : EventProp.{g} False => k x)) =
      msim_take_src («Σ» := «Σ») (X := EventProp.{g} False) k := by
  unfold msim_take_src itreeS.trigger ITree.trigger
  simp only [itreeS.bind_vis, itreeS.bind_ret_l]

private theorem msim_take_src_vis_empty_bind_elim_eq_inline_elim
    {A : Type u} {R : Type r} (K : A → itree (crisE.{g} «Σ») R) :
    (Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (EventProp.{g} False) (coreE.Take (EventProp.{g} False)))
        (fun x : EventProp.{g} False =>
          ITree.bind (False.elim x.down.down : itree (crisE.{g} «Σ») A)
            K)) =
      msim_take_src («Σ» := «Σ») (X := EventProp.{g} False)
        (fun x : EventProp.{g} False =>
          (False.elim x.down.down : itree (crisE.{g} «Σ») R)) := by
  unfold msim_take_src itreeS.trigger ITree.trigger
  simp only [itreeS.bind_vis, itreeS.bind_ret_l]
  congr with x
  exact False.elim x.down.down

private theorem msim_call_src_raw_eq_inline_elim
    {R : Type r} (fn : String) (arg : Any.t.{g})
    (k : Any.t.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (Any.t.{g}) (callE.Call fn arg)) k =
      msim_call_src («Σ» := «Σ») (fn := fn) (varg := arg) k := by
  rfl

private theorem msim_spawn_src_raw_eq_inline_elim
    {R : Type r} (fn : String) (arg : Any.t.{g})
    (k : EventNat.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) (callE.Spawn fn arg)) k =
      msim_spawn_src («Σ» := «Σ») (fn := fn) (varg := arg)
        k := by
  unfold msim_spawn_src
  congr with x

private theorem msim_spawn_tgt_raw_eq_inline_elim
    {R : Type r} (fn : String) (arg : Any.t.{g})
    (k : EventNat.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) (callE.Spawn fn arg)) k =
      msim_spawn_tgt («Σ» := «Σ») (fn := fn) (varg := arg)
        k := by
  unfold msim_spawn_tgt
  congr with x

private theorem msim_yield_src_raw_eq_inline_elim
    {R : Type r} (tid : Nat)
    (k : EventUnit.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (callE.Yield tid)) k =
      msim_yield_src («Σ» := «Σ») tid
        k := by
  unfold msim_yield_src
  congr with x

private theorem msim_yield_tgt_raw_eq_inline_elim
    {R : Type r} (tid : Nat)
    (k : EventUnit.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (callE.Yield tid)) k =
      msim_yield_tgt («Σ» := «Σ») tid
        k := by
  unfold msim_yield_tgt
  congr with x

private theorem msim_gettid_src_raw_eq_inline_elim
    {R : Type r}
    (k : EventNat.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) callE.GetTid) k =
      msim_gettid_src («Σ» := «Σ»)
        k := by
  unfold msim_gettid_src
  congr with x

private theorem msim_gettid_tgt_raw_eq_inline_elim
    {R : Type r}
    (k : EventNat.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) callE.GetTid) k =
      msim_gettid_tgt («Σ» := «Σ»)
        k := by
  unfold msim_gettid_tgt
  congr with x

private theorem msim_sput_src_raw_eq_inline_elim
    {R : Type r} (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (pgE.SPut k v)) ktr =
      msim_sput_src («Σ» := «Σ») k v
        ktr := by
  unfold msim_sput_src
  congr with x

private theorem msim_sput_tgt_raw_eq_inline_elim
    {R : Type r} (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (pgE.SPut k v)) ktr =
      msim_sput_tgt («Σ» := «Σ») k v
        ktr := by
  unfold msim_sput_tgt
  congr with x

private theorem msim_sget_src_raw_eq_inline_elim
    {R : Type r} (k : key)
    (ktr : Any.t.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          (Any.t.{g}) (pgE.SGet k)) ktr =
      msim_sget_src («Σ» := «Σ») k ktr := by
  rfl

private theorem msim_sget_tgt_raw_eq_inline_elim
    {R : Type r} (k : key)
    (ktr : Any.t.{g} →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
          (Any.t.{g}) (pgE.SGet k)) ktr =
      msim_sget_tgt («Σ» := «Σ») k ktr := by
  rfl

private theorem msim_io_src_raw_eq_inline_elim
    {O I : Type (g+1)} {R : Type r} (fn : String) (arg : O)
    (ktr : I →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          (I) (coreE.IO (O := O) (I := I) fn arg)) ktr =
      msim_io_src («Σ» := «Σ») (fn := fn) (varg := arg) ktr := by
  rfl

private theorem msim_io_tgt_raw_eq_inline_elim
    {O I : Type (g+1)} {R : Type r} (fn : String) (arg : O)
    (ktr : I →
      itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
          (I) (coreE.IO (O := O) (I := I) fn arg)) ktr =
      msim_io_tgt («Σ» := «Σ») (fn := fn) (varg := arg) ktr := by
  rfl

private theorem msim_assume_src_raw_eq
    {R : Type r} (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) ktr =
      msim_assume_src («Σ» := «Σ») P ktr := by
  unfold msim_assume_src
  congr with x

private theorem msim_assume_tgt_raw_eq
    {R : Type r} (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Assume P)) ktr =
      msim_assume_tgt («Σ» := «Σ») P ktr := by
  unfold msim_assume_tgt
  congr with x

private theorem msim_assume_res_src_raw_eq
    {R : Type r} (res : GRAUR «Σ»)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes res)) ktr =
      msim_assume_res_src («Σ» := «Σ») res ktr := by
  unfold msim_assume_res_src
  congr with x

private theorem msim_assume_res_tgt_raw_eq
    {R : Type r} (res : GRAUR «Σ»)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.AssumeRes res)) ktr =
      msim_assume_res_tgt («Σ» := «Σ») res ktr := by
  unfold msim_assume_res_tgt
  congr with x

private theorem msim_guarantee_src_raw_eq
    {R : Type r} (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) ktr =
      msim_guarantee_src («Σ» := «Σ») P ktr := by
  unfold msim_guarantee_src
  congr with x

private theorem msim_guarantee_tgt_raw_eq
    {R : Type r} (P : iProp «Σ») (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
          EventUnit.{g} (agE.Guarantee P)) ktr =
      msim_guarantee_tgt («Σ» := «Σ») P ktr := by
  unfold msim_guarantee_tgt
  congr with x

private theorem inlineElim_sandbox_trigger_id {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    (msk : emask.{g} «Σ») {X : Type (g+1)} (ev : E X)
    (h :
      (msk X (subevent (E := E) (F := crisE.{g} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g} «Σ») X ev)) = true) :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g} «Σ») X ev) =
      trigger (E := E) (F := crisE.{g} «Σ») X ev := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  simp [h, SBRed.ret]

private theorem msk_sub_of_well_scoped_inline_elim
    (md : Mod.t.{g} «Σ») {fn : fname} {msk : emask.{g} «Σ»}
    {bd : fbody.{g} «Σ»}
    (hlookup : PartialMap.get? (omap_id (Mod.fnsems md)) fn = some (msk, bd)) :
    msk_sub msk (msk_scp (Mod.scopes md) msk_true) := by
  have hscope := Mod.well_scoped_fns md fn (msk, bd) hlookup
  intro X ev hmsk
  unfold msk_scp
  rcases ev with ag | rest
  · cases ag <;> rfl
  · rcases rest with call | rest
    · cases call <;> rfl
    · rcases rest with pg | core
      · cases pg with
        | SPut k v =>
            simp
            exact (bool_decide_eq_true _).mpr (hscope.1 k v hmsk)
        | SGet k =>
            simp
            exact (bool_decide_eq_true _).mpr (hscope.2 k hmsk)
      · cases core <;> rfl

private theorem inlineElim_inline_vis_ag {X : Type (g+1)}
    (prog : String → fbody.{g} «Σ») (ev : agE.{g} «Σ» X)
    (k : X → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})) :
    inline_body prog
        (Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev) k) =
      Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev)
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ev k) =
    itreeS.vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ev
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ev k)]
  rw [MIRed.ag]
  exact bind_trigger_vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ev
    (fun x => Tau (inline_body prog (k x)))

private theorem inlineElim_inline_vis_pg {X : Type (g+1)}
    (prog : String → fbody.{g} «Σ») (ev : pgE.{g} X)
    (k : X → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})) :
    inline_body prog
        (Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev) k) =
      Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := pgE.{g}) (F := crisE.{g} «Σ») ev k) =
    itreeS.vis (E := pgE.{g}) (F := crisE.{g} «Σ») ev
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := pgE.{g}) (F := crisE.{g} «Σ») ev k)]
  rw [MIRed.pg]
  exact bind_trigger_vis (E := pgE.{g}) (F := crisE.{g} «Σ») ev
    (fun x => Tau (inline_body prog (k x)))

private theorem inlineElim_inline_vis_core {X : Type (g+1)}
    (prog : String → fbody.{g} «Σ») (ev : coreE.{g} X)
    (k : X → Citree.{g} (crisE.{g} «Σ») (Any.t.{g})) :
    inline_body prog
        (Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev) k) =
      Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ») ev k) =
    itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ») ev
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := coreE.{g}) (F := crisE.{g} «Σ») ev k)]
  rw [MIRed.core]
  exact bind_trigger_vis (E := coreE.{g}) (F := crisE.{g} «Σ») ev
    (fun x => Tau (inline_body prog (k x)))

private theorem inlineElim_inline_vis_spawn
    (prog : String → fbody.{g} «Σ») (fn : String) (args : Any.t.{g})
    (k : EventNat.{g} →
      Citree.{g} (crisE.{g} «Σ») (Any.t.{g})) :
    inline_body prog
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) (callE.Spawn fn args)) k) =
      Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) (callE.Spawn fn args))
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Spawn fn args) k) =
    itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Spawn fn args)
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Spawn fn args) k)]
  rw [MIRed.spawn]
  exact bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Spawn fn args) (fun x => Tau (inline_body prog (k x)))

private theorem inlineElim_inline_vis_yield
    (prog : String → fbody.{g} «Σ») (tid : Nat)
    (k : EventUnit.{g} →
      Citree.{g} (crisE.{g} «Σ») (Any.t.{g})) :
    inline_body prog
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (callE.Yield tid)) k) =
      Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventUnit.{g}) (callE.Yield tid))
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Yield tid) k) =
    itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Yield tid)
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Yield tid) k)]
  rw [MIRed.yield]
  exact bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Yield tid) (fun x => Tau (inline_body prog (k x)))

private theorem inlineElim_inline_vis_gettid
    (prog : String → fbody.{g} «Σ»)
    (k : EventNat.{g} →
      Citree.{g} (crisE.{g} «Σ») (Any.t.{g})) :
    inline_body prog
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) callE.GetTid) k) =
      Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          (EventNat.{g}) callE.GetTid)
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») callE.GetTid k) =
    itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») callE.GetTid
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ») callE.GetTid k)]
  rw [MIRed.gettid]
  exact bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ») callE.GetTid
    (fun x => Tau (inline_body prog (k x)))

private theorem inlineElim_inline_vis_call
    (prog : String → fbody.{g} «Σ») (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} →
      Citree.{g} (crisE.{g} «Σ») (Any.t.{g})) :
    inline_body prog
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          (Any.t.{g}) (callE.Call fn args)) k) =
      Tau (inline_body prog
        (ITree.bind
          (prog fn args)
          (fun x : Any.t.{g} => Tau (k x)))) := by
  change inline_body prog
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Call fn args) k) =
    Tau (inline_body prog
      (ITree.bind
        (prog fn args)
        (fun x : Any.t.{g} => Tau (k x))))
  rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Call fn args) k)]
  rw [MIRed.call]

private structure inlineElimPack
    (md : Mod.t.{g} «Σ») where
  ps : Bool
  pt : Bool
  msk : emask.{g} «Σ»
  scp : msk_sub msk (msk_scp (Mod.scopes md) msk_true)
  it : Citree.{g} (crisE.{g} «Σ») (Any.t.{g})

private theorem inline_elim_body [STATE : stateGS «Σ»]
    (md : Mod.t.{g} «Σ») (WF : Mod.wf md)
    (msk : emask.{g} «Σ») (SCP : msk_sub msk (msk_scp (Mod.scopes md) msk_true))
    (ps pt : Bool)
    (it : Citree.{g} (crisE.{g} «Σ») (Any.t.{g})) :
    iprop(IstEq (STATE := STATE) md ∗
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (((∅ : CoPset), (∅ : CoPset)) : CoPset × CoPset)) ⊢
      isim (ctx := contextuality.closed)
        (fl_src := sandbox_fnsemmap (Mod.fnsems md))
        (fl_tgt := sandbox_fnsemmap (Mod.fnsems (MInline.inline md)))
        (Ist := IstEq (STATE := STATE) md) (ibot («Σ» := «Σ»))
        (ist_with_eq (IstEq (STATE := STATE) md))
        ps pt
        (SB.sandbox msk it)
        (SB.sandbox (msk_scp (Mod.scopes md) msk_true)
          (inline_body (sandboxed_prog md)
            (SB.sandbox msk it))) := by
  let P : inlineElimPack (md := md) → iProp «Σ» :=
    fun _ => iprop(IstEq (STATE := STATE) md ∗
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (((∅ : CoPset), (∅ : CoPset)) : CoPset × CoPset))
  let srcA : (a : inlineElimPack (md := md)) →
      itree (crisE.{g} «Σ») (Any.t.{g}) :=
    fun a => SB.sandbox a.msk a.it
  let tgtA : (a : inlineElimPack (md := md)) →
      itree (crisE.{g} «Σ») (Any.t.{g}) :=
    fun a =>
      SB.sandbox (msk_scp (Mod.scopes md) msk_true)
        (inline_body (sandboxed_prog md)
          (SB.sandbox a.msk a.it))
  let init : inlineElimPack (md := md) :=
    { ps := ps, pt := pt, msk := msk, scp := SCP, it := it }
  refine (isim_coind (ctx := contextuality.closed)
    (fl_src := sandbox_fnsemmap (Mod.fnsems md))
    (fl_tgt := sandbox_fnsemmap (Mod.fnsems (MInline.inline md)))
    (Ist := IstEq (STATE := STATE) md) (grel := ibot («Σ» := «Σ»))
    (A := inlineElimPack (md := md)) (P := P)
    (RsA := fun _ => Any.t.{g})
    (RtA := fun _ => Any.t.{g})
    (RRA := fun _ => ist_with_eq (IstEq (STATE := STATE) md))
    (psA := fun a => a.ps) (ptA := fun a => a.pt)
    (srcA := srcA) (tgtA := tgtA)
    ?_ init)
  intro g0 LE CIH a
  rcases a with ⟨ps, pt, msk, SCP, it⟩
  dsimp [P, srcA, tgtA]
  iintro Hctx
  icases Hctx with ⟨HIST, Hwinv⟩
  rcases case_itrH (R := Any.t.{g}) it with
    ⟨v, Hit⟩ | ⟨it_tau, Hit⟩ | Hrest
  · subst it
    rw [SBRed.ret, MIRed.ret, SBRed.ret]
    cStep
    iunfold ist_with_eq
    isplit
    · ipure_intro
      rfl
    · iexact HIST
  · subst it
    rw [SBRed.tau, MIRed.tau, SBRed.tau, SBRed.tau]
    cStepsS
    cStepsT
    iapply isim_progress
    let next : inlineElimPack (md := md) :=
      { ps := false, pt := false, msk := msk, scp := SCP, it := it_tau }
    iapply (CIH next)
    isplitl [HIST]
    · iexact HIST
    · iexact Hwinv
  · rcases Hrest with ⟨P0, it', Hit⟩ | Hrest
    · rw [Hit]
      by_cases Hmask :
          msk (EventUnit.{g})
            (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
              (EventUnit.{g}) (agE.Assume P0)) = true
      · rw [SBRed.bind]
        rw [inlineElim_sandbox_trigger_id msk (agE.Assume P0) (by simp [Hmask])]
        rw [MIRed.ag
          (prog := sandboxed_prog md)
          (ev := agE.Assume P0)
          (ktr := fun _ : EventUnit.{g} =>
            SB.sandbox msk it')]
        rw [SBRed.bind]
        rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true) (agE.Assume P0)
          (by rfl)]
        try simp [SBRed.ret, itreeS.bind_bind, itreeS.bind_ret_l]
        rw [msim_assume_src_raw_eq]
        rw [msim_assume_tgt_raw_eq]
        cStepS
        iapply isim_assume_tgt
        isplitl [ASM]
        · iexact ASM
        · cStepT
          iapply isim_progress
          let next : inlineElimPack (md := md) :=
            { ps := false, pt := false, msk := msk, scp := SCP, it := it' }
          iapply (CIH next)
          isplitl [HIST]
          · iexact HIST
          · iexact Hwinv
      · have HmaskFalse :
          msk (EventUnit.{g})
            (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
              (EventUnit.{g}) (agE.Assume P0)) = false := by
          exact Bool.eq_false_iff.mpr Hmask
        simp only [subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq, SB.msk_default] at HmaskFalse
        rw [SBRed.bind]
        simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
        simp [HmaskFalse, SB.msk_default, subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq]
        unfold itreeS.vis
        rw [itreeS.bind_vis]
        rw [msim_take_src_vis_empty_bind_elim_eq_inline_elim]
        istep_s
        exact False.elim _q.down.down
    · rcases Hrest with ⟨res, ktr, Hit⟩ | Hrest
      · rw [Hit]
        rw [SBRed.bind]
        rw [inlineElim_sandbox_trigger_id msk (agE.AssumeRes res)
          (by simp [SB.msk_default, subevent_ag_cris_eq])]
        rw [MIRed.ag
          (prog := sandboxed_prog md)
          (ev := agE.AssumeRes res)
          (ktr := fun x : EventUnit.{g} =>
            SB.sandbox msk (ktr x))]
        rw [SBRed.bind]
        rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true)
          (agE.AssumeRes res) (by simp [SB.msk_default, subevent_ag_cris_eq])]
        try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
        rw [msim_assume_res_src_raw_eq]
        rw [msim_assume_res_tgt_raw_eq]
        cStepS
        iapply isim_assume_res_tgt
        isplitl [ASM]
        · iexact ASM
        · cStepT
          iapply isim_progress
          let next : inlineElimPack (md := md) :=
            { ps := false, pt := false, msk := msk, scp := SCP,
              it := ktr PUnit.unit }
          iapply (CIH next)
          isplitl [HIST]
          · iexact HIST
          · iexact Hwinv
      · rcases Hrest with ⟨P1, it'', Hit⟩ | Hrest
        · rw [Hit]
          rw [SBRed.bind]
          rw [inlineElim_sandbox_trigger_id msk (agE.Guarantee P1)
            (by simp [SB.msk_default, subevent_ag_cris_eq])]
          rw [MIRed.ag
            (prog := sandboxed_prog md)
            (ev := agE.Guarantee P1)
            (ktr := fun _ : EventUnit.{g} =>
              SB.sandbox msk it'')]
          rw [SBRed.bind]
          rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true)
            (agE.Guarantee P1) (by simp [SB.msk_default, subevent_ag_cris_eq])]
          try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
          rw [msim_guarantee_src_raw_eq]
          rw [msim_guarantee_tgt_raw_eq]
          cStepT
          iapply isim_guarantee_src
          isplitl [GRT]
          · iexact GRT
          · cStepT
            iapply isim_progress
            let next : inlineElimPack (md := md) :=
              { ps := false, pt := false, msk := msk, scp := SCP, it := it'' }
            iapply (CIH next)
            isplitl [HIST]
            · iexact HIST
            · iexact Hwinv
        · rcases Hrest with ⟨V, c, ktr, Hit⟩ | Hrest
          · cases c with
            | Call fn arg =>
                rw [Hit]
                by_cases Hmask :
                    msk (Any.t.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (Any.t.{g}) (callE.Call fn arg)) = true
                · rw [SBRed.bind]
                  rw [inlineElim_sandbox_trigger_id msk (callE.Call fn arg) (by simp [Hmask])]
                  rw [MIRed.call
                    (prog := sandboxed_prog md)
                    (fn := fn) (arg := arg)
                    (ktr := fun x : Any.t.{g} =>
                      SB.sandbox msk
                        (ktr x))]
                  rw [SBRed.tau]
                  cStepT
                  rw [msim_call_src_raw_eq_inline_elim]
                  cases hfind : PartialMap.get? (Mod.fnsems md) (fname.funid fn) with
                  | none =>
                      iapply (isim_call_none
                        (ctx := contextuality.closed)
                        (fl_src := sandbox_fnsemmap (Mod.fnsems md))
                        (fl_tgt := sandbox_fnsemmap (Mod.fnsems (MInline.inline md)))
                        (Ist := IstEq (STATE := STATE) md)
                        (grel := g0)
                        (RR := ist_with_eq (IstEq (STATE := STATE) md))
                        (fn := fn) (varg := arg)
                        (CLOSED := rfl)
                        (FIND := by
                          rw [sandbox_fnsemmap_lookup, hfind]
                          rfl))
                  | some opt =>
                      cases opt with
                      | none =>
                          iapply (isim_call_none
                            (ctx := contextuality.closed)
                            (fl_src := sandbox_fnsemmap (Mod.fnsems md))
                            (fl_tgt := sandbox_fnsemmap (Mod.fnsems (MInline.inline md)))
                            (Ist := IstEq (STATE := STATE) md)
                            (grel := g0)
                            (RR := ist_with_eq (IstEq (STATE := STATE) md))
                            (fn := fn) (varg := arg)
                            (CLOSED := rfl)
                            (FIND := by
                              rw [sandbox_fnsemmap_lookup, hfind]
                              rfl))
                      | some kb =>
                          rcases kb with ⟨msk0, bd0⟩
                          iapply (isim_inline_src
                            (ctx := contextuality.closed)
                            (fl_src := sandbox_fnsemmap (Mod.fnsems md))
                            (fl_tgt := sandbox_fnsemmap (Mod.fnsems (MInline.inline md)))
                            (Ist := IstEq (STATE := STATE) md)
                            (grel := g0)
                            (RR := ist_with_eq (IstEq (STATE := STATE) md))
                            (f := SB.sandbox_body (msk0, bd0))
                            (fn := fn) (varg := arg)
                            (FIND := by
                              rw [sandbox_fnsemmap_lookup, hfind]
                              rfl))
                          have hsandboxed : sandboxed_prog md fn arg =
                              SB.sandbox_body (msk0, bd0) arg := by
                            unfold sandboxed_prog
                            rw [lookup_omap_id, hfind]
                            simp [unwrapU, itreeS.bind_ret_l]
                          rw [hsandboxed]
                          unfold SB.sandbox_body
                          dsimp
                          rw [MIRed.bind]
                          rw [SBRed.bind]
                          ihave ⟨HwinvCall, HwinvCont⟩ :=
                            winv_split_empty (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                              (((∅ : CoPset), (∅ : CoPset)) : CoPset × CoPset) $$ Hwinv
                          iapply (isim_bind (ctx := contextuality.closed)
                            (fl_src := sandbox_fnsemmap (Mod.fnsems md))
                            (fl_tgt := sandbox_fnsemmap (Mod.fnsems (MInline.inline md)))
                            (Ist := IstEq (STATE := STATE) md)
                            (grel := g0)
                            (RR := ist_with_eq (IstEq (STATE := STATE) md))
                            (QQ := ist_with_eq (IstEq (STATE := STATE) md)))
                          isplitl [HIST HwinvCall]
                          · have hlookup_omap :
                                PartialMap.get? (omap_id (Mod.fnsems md)) (fname.funid fn) =
                                  some (msk0, bd0) := by
                              rw [lookup_omap_id, hfind]
                              rfl
                            have SCP0 : msk_sub msk0 (msk_scp (Mod.scopes md) msk_true) := by
                              exact msk_sub_of_well_scoped_inline_elim (md := md) hlookup_omap
                            iapply isim_progress
                            let next : inlineElimPack (md := md) :=
                              { ps := false, pt := false,
                                msk := msk0, scp := SCP0,
                                it := bd0 arg }
                            iapply (CIH next)
                            isplitl [HIST]
                            · iexact HIST
                            · iexact HwinvCall
                          · iintro %ret_src %ret_tgt HRET
                            iunfold ist_with_eq in HRET
                            icases HRET with ⟨%HEQ, HIST0⟩
                            subst ret_tgt
                            rw [MIRed.tau]
                            rw [SBRed.tau]
                            cStepS
                            cStepT
                            cStepT
                            iapply isim_progress
                            let arg0 : Any.t.{g} := ret_src
                            let next : inlineElimPack (md := md) :=
                              { ps := false, pt := false,
                                msk := msk, scp := SCP,
                                it := ktr arg0 }
                            iapply (CIH next)
                            isplitl [HIST0]
                            · iexact HIST0
                            · iexact HwinvCont
                · have HmaskFalse :
                    msk (Any.t.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (Any.t.{g}) (callE.Call fn arg)) = false := by
                    exact Bool.eq_false_iff.mpr Hmask
                  simp only [subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq, SB.msk_default] at HmaskFalse
                  rw [SBRed.bind]
                  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
                  simp [HmaskFalse, SB.msk_default, subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq]
                  unfold itreeS.vis
                  rw [itreeS.bind_vis]
                  rw [msim_take_src_vis_empty_bind_elim_eq_inline_elim]
                  istep_s
                  exact False.elim _q.down.down
            | Spawn fn arg =>
                rw [Hit]
                by_cases Hmask :
                    msk (EventNat.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventNat.{g}) (callE.Spawn fn arg)) = true
                · rw [SBRed.bind]
                  rw [inlineElim_sandbox_trigger_id msk (callE.Spawn fn arg) (by simp [Hmask])]
                  rw [MIRed.spawn
                    (prog := sandboxed_prog md)
                    (fn := fn) (args := arg)
                    (ktr := fun x : EventNat.{g} =>
                      SB.sandbox msk
                        (ktr x))]
                  rw [SBRed.bind]
                  rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true)
                    (callE.Spawn fn arg) (by rfl)]
                  try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
                  rw [msim_spawn_src_raw_eq_inline_elim]
                  rw [msim_spawn_tgt_raw_eq_inline_elim]
                  cStep as (tid)
                  cStepT
                  iapply isim_progress
                  let next : inlineElimPack (md := md) :=
                    { ps := false, pt := false, msk := msk, scp := SCP,
                      it := ktr tid }
                  iapply (CIH next)
                  isplitl [HIST]
                  · iexact HIST
                  · iexact Hwinv
                · have HmaskFalse :
                    msk (EventNat.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventNat.{g}) (callE.Spawn fn arg)) = false := by
                    exact Bool.eq_false_iff.mpr Hmask
                  simp only [subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq, SB.msk_default] at HmaskFalse
                  rw [SBRed.bind]
                  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
                  simp [HmaskFalse, SB.msk_default, subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq]
                  unfold itreeS.vis
                  rw [itreeS.bind_vis]
                  rw [msim_take_src_vis_empty_bind_elim_eq_inline_elim]
                  istep_s
                  exact False.elim _q.down.down
            | Yield tid =>
                rw [Hit]
                by_cases Hmask :
                    msk (EventUnit.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventUnit.{g}) (callE.Yield tid)) = true
                · rw [SBRed.bind]
                  rw [inlineElim_sandbox_trigger_id msk (callE.Yield tid) (by simp [Hmask])]
                  rw [MIRed.yield
                    (prog := sandboxed_prog md)
                    (tid := tid)
                    (ktr := fun x : EventUnit.{g} =>
                      SB.sandbox msk
                        (ktr x))]
                  rw [SBRed.bind]
                  rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true)
                    (callE.Yield tid) (by rfl)]
                  try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
                  rw [msim_yield_src_raw_eq_inline_elim]
                  rw [msim_yield_tgt_raw_eq_inline_elim]
                  iapply isim_yield
                  isplitl [HIST]
                  · iexact HIST
                  · iintro HIST
                    cStepT
                    iapply isim_progress
                    let next : inlineElimPack (md := md) :=
                      { ps := false, pt := false, msk := msk, scp := SCP,
                        it := ktr PUnit.unit }
                    iapply (CIH next)
                    isplitl [HIST]
                    · iexact HIST
                    · iexact Hwinv
                · have HmaskFalse :
                    msk (EventUnit.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventUnit.{g}) (callE.Yield tid)) = false := by
                    exact Bool.eq_false_iff.mpr Hmask
                  simp only [subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq, SB.msk_default] at HmaskFalse
                  rw [SBRed.bind]
                  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
                  simp [HmaskFalse, SB.msk_default, subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq]
                  unfold itreeS.vis
                  rw [itreeS.bind_vis]
                  rw [msim_take_src_vis_empty_bind_elim_eq_inline_elim]
                  istep_s
                  exact False.elim _q.down.down
            | GetTid =>
                rw [Hit]
                by_cases Hmask :
                    msk (EventNat.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventNat.{g}) callE.GetTid) = true
                · rw [SBRed.bind]
                  rw [inlineElim_sandbox_trigger_id msk callE.GetTid (by simp [Hmask])]
                  rw [MIRed.gettid
                    (prog := sandboxed_prog md)
                    (ktr := fun x : EventNat.{g} =>
                      SB.sandbox msk
                        (ktr x))]
                  rw [SBRed.bind]
                  rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true)
                    callE.GetTid (by rfl)]
                  try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
                  rw [msim_gettid_src_raw_eq_inline_elim]
                  rw [msim_gettid_tgt_raw_eq_inline_elim]
                  cStep as (tid')
                  cStepT
                  iapply isim_progress
                  let next : inlineElimPack (md := md) :=
                    { ps := false, pt := false, msk := msk, scp := SCP,
                      it := ktr tid' }
                  iapply (CIH next)
                  isplitl [HIST]
                  · iexact HIST
                  · iexact Hwinv
                · have HmaskFalse :
                    msk (EventNat.{g})
                      (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (EventNat.{g}) callE.GetTid) = false := by
                    exact Bool.eq_false_iff.mpr Hmask
                  simp only [subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq, SB.msk_default] at HmaskFalse
                  rw [SBRed.bind]
                  simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
                  simp [HmaskFalse, SB.msk_default, subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq]
                  unfold itreeS.vis
                  rw [itreeS.bind_vis]
                  rw [msim_take_src_vis_empty_bind_elim_eq_inline_elim]
                  istep_s
                  exact False.elim _q.down.down
          · rcases Hrest with ⟨V, s, ktr, Hit⟩ | Hrest
            · cases s with
              | SPut k v =>
                  rw [Hit]
                  by_cases Hmask :
                      msk (EventUnit.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (EventUnit.{g}) (pgE.SPut k v)) = true
                  · rw [SBRed.bind]
                    rw [inlineElim_sandbox_trigger_id msk (pgE.SPut k v) (by simp [Hmask])]
                    rw [MIRed.pg
                      (prog := sandboxed_prog md)
                      (ev := pgE.SPut k v)
                      (ktr := fun x : EventUnit.{g} =>
                        SB.sandbox msk
                          (ktr x))]
                    rw [SBRed.bind]
                    have Htop :
                        (msk_scp (Mod.scopes md) msk_true)
                            (EventUnit.{g})
                            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                              (EventUnit.{g}) (pgE.SPut k v)) = true := by
                      exact SCP _ _ Hmask
                    rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true) (pgE.SPut k v)
                      (by simp [Htop])]
                    try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
                    rw [msim_sput_src_raw_eq_inline_elim]
                    rw [msim_sput_tgt_raw_eq_inline_elim]
                    unfold msim_sput_src msim_sput_tgt
                    iapply (isim_sput_eq
                      (STATE := STATE)
                      (ctx := contextuality.closed)
                      (fl_s := sandbox_fnsemmap (Mod.fnsems md))
                      (fl_t := sandbox_fnsemmap
                        (Mod.fnsems (MInline.inline md)))
                      (S := LawfulSet.ofList (Mod.scopes md))
                      (g := g0)
                      (RR := ist_with_eq (IstEq (STATE := STATE) md))
                      (ps := ps) (pt := pt) (k := k) (v' := v)
                      (k_s := fun u : EventUnit.{g} =>
                        SB.sandbox msk (ktr u))
                      (k_t := fun u : EventUnit.{g} =>
                        Tau (SB.sandbox
                          (msk_scp (Mod.scopes md) msk_true)
                          (inline_body (sandboxed_prog md)
                            (SB.sandbox msk (ktr u))))))
                    · simp [msk_scp, subevent_pg_cris_eq] at Htop
                      rw [← LawfulSet.mem_ofList]
                      exact (bool_decide_eq_true _).mp Htop
                    · isplitl [HIST]
                      · iexact HIST
                      · iintro HIST
                        cStepT
                        iapply isim_progress
                        let next : inlineElimPack (md := md) :=
                          { ps := false, pt := false,
                            msk := msk, scp := SCP,
                            it := ktr PUnit.unit }
                        iapply (CIH next)
                        isplitl [HIST]
                        · iexact HIST
                        · iexact Hwinv
                  · have HmaskFalse :
                      msk (EventUnit.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (EventUnit.{g}) (pgE.SPut k v)) = false := by
                      exact Bool.eq_false_iff.mpr Hmask
                    simp only [subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq, SB.msk_default] at HmaskFalse
                    rw [SBRed.bind]
                    simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
                    simp [HmaskFalse, SB.msk_default, subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq]
                    unfold itreeS.vis
                    rw [itreeS.bind_vis]
                    rw [msim_take_src_vis_empty_bind_elim_eq_inline_elim]
                    istep_s
                    exact False.elim _q.down.down
              | SGet k =>
                  rw [Hit]
                  by_cases Hmask :
                      msk (Any.t.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (Any.t.{g}) (pgE.SGet k)) = true
                  · rw [SBRed.bind]
                    rw [inlineElim_sandbox_trigger_id msk (pgE.SGet k) (by simp [Hmask])]
                    rw [MIRed.pg
                      (prog := sandboxed_prog md)
                      (ev := pgE.SGet k)
                      (ktr := fun x : Any.t.{g} =>
                        SB.sandbox msk
                          (ktr x))]
                    rw [SBRed.bind]
                    have Htop :
                        (msk_scp (Mod.scopes md) msk_true)
                            (Any.t.{g})
                            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                              (Any.t.{g}) (pgE.SGet k)) = true := by
                      exact SCP _ _ Hmask
                    rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true) (pgE.SGet k)
                      (by simp [Htop])]
                    try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
                    rw [msim_sget_src_raw_eq_inline_elim]
                    rw [msim_sget_tgt_raw_eq_inline_elim]
                    unfold msim_sget_src msim_sget_tgt
                    iapply (isim_sget_eq _ _ _
                      (S := LawfulSet.ofList (Mod.scopes md)))
                    · simp [msk_scp, subevent_pg_cris_eq] at Htop
                      rw [← LawfulSet.mem_ofList]
                      exact (bool_decide_eq_true _).mp Htop
                    · isplitl [HIST]
                      · iexact HIST
                      · iintro %vret HIST
                        cStepT
                        iapply isim_progress
                        let next : inlineElimPack (md := md) :=
                          { ps := false, pt := false,
                            msk := msk, scp := SCP,
                            it := ktr vret }
                        iapply (CIH next)
                        isplitl [HIST]
                        · iexact HIST
                        · iexact Hwinv
                  · have HmaskFalse :
                      msk (Any.t.{g})
                        (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
                          (Any.t.{g}) (pgE.SGet k)) = false := by
                      exact Bool.eq_false_iff.mpr Hmask
                    simp only [subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq, SB.msk_default] at HmaskFalse
                    rw [SBRed.bind]
                    simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
                    simp [HmaskFalse, SB.msk_default, subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq]
                    unfold itreeS.vis
                    rw [itreeS.bind_vis]
                    rw [msim_take_src_vis_empty_bind_elim_eq_inline_elim]
                    istep_s
                    exact False.elim _q.down.down
            · rcases Hrest with ⟨V, ev, ktr, Hit⟩
              cases ev with
              | Choose =>
                  rw [Hit]
                  rw [SBRed.bind]
                  rw [inlineElim_sandbox_trigger_id msk (coreE.Choose V)
                    (by simp [SB.msk_default, subevent_core_cris_eq])]
                  rw [MIRed.core
                    (prog := sandboxed_prog md)
                    (ev := coreE.Choose V)
                    (ktr := fun x : V =>
                      SB.sandbox msk
                        (ktr x))]
                  rw [SBRed.bind]
                  rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true)
                    (coreE.Choose V) (by simp [SB.msk_default, subevent_core_cris_eq])]
                  try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
                  rw [msim_choose_src_raw_eq_inline_elim]
                  rw [msim_choose_tgt_raw_eq_inline_elim]
                  istep_t
                  iforce_s _q
                  cStepT
                  iapply isim_progress
                  let next : inlineElimPack (md := md) :=
                    { ps := false, pt := false, msk := msk, scp := SCP,
                      it := ktr _q }
                  iapply (CIH next)
                  isplitl [HIST]
                  · iexact HIST
                  · iexact Hwinv
              | Take =>
                  rw [Hit]
                  by_cases Hpass :
                      (msk V (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                        (coreE.Take V)) ||
                        SB.msk_default V
                          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                            (coreE.Take V))) = true
                  · rw [SBRed.bind]
                    rw [inlineElim_sandbox_trigger_id msk (coreE.Take V) Hpass]
                    rw [MIRed.core
                      (prog := sandboxed_prog md)
                      (ev := coreE.Take V)
                      (ktr := fun x : V =>
                        SB.sandbox msk
                          (ktr x))]
                    rw [SBRed.bind]
                    have Htop :
                        (msk_scp (Mod.scopes md) msk_true) V
                          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                            (coreE.Take V)) = true := by
                      rfl
                    rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true)
                      (coreE.Take V) (by simp [Htop])]
                    try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
                    rw [msim_take_src_raw_eq_inline_elim]
                    rw [msim_take_tgt_raw_eq_inline_elim]
                    istep_s
                    iforce_t _q
                    cStepT
                    iapply isim_progress
                    let next : inlineElimPack (md := md) :=
                      { ps := false, pt := false, msk := msk, scp := SCP,
                        it := ktr _q }
                    iapply (CIH next)
                    isplitl [HIST]
                    · iexact HIST
                    · iexact Hwinv
                  · rw [SBRed.bind]
                    unfold itreeS.trigger ITree.trigger
                    rw [SBRed.vis]
                    have Hpass' :
                        (msk V
                            (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                              (coreE.Take V)) ||
                          SB.msk_default V
                            (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                              (coreE.Take V))) = false :=
                      Bool.eq_false_iff.mpr Hpass
                    simp only [Hpass', Bool.false_eq_true, ite_false]
                    unfold itreeS.vis
                    simp
                    rw [itreeS.bind_vis]
                    rw [msim_take_src_vis_empty_bind_elim_eq_inline_elim]
                    istep_s
                    exact False.elim _q.down.down
              | IO fn arg =>
                  rw [Hit]
                  by_cases Hmask :
                      msk V
                        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                          (coreE.IO fn arg)) = true
                  · rw [SBRed.bind]
                    rw [inlineElim_sandbox_trigger_id msk (coreE.IO fn arg)
                      (by simp [Hmask])]
                    rw [MIRed.core
                      (prog := sandboxed_prog md)
                      (ev := coreE.IO fn arg)
                      (ktr := fun x : V =>
                        SB.sandbox msk
                          (ktr x))]
                    rw [SBRed.bind]
                    rw [inlineElim_sandbox_trigger_id (msk_scp (Mod.scopes md) msk_true)
                      (coreE.IO fn arg) (by rfl)]
                    try simp [SBRed.tau, itreeS.bind_bind, itreeS.bind_ret_l]
                    rw [msim_io_src_raw_eq_inline_elim]
                    rw [msim_io_tgt_raw_eq_inline_elim]
                    istep as (ret)
                    cStepT
                    iapply isim_progress
                    let next : inlineElimPack (md := md) :=
                      { ps := false, pt := false, msk := msk, scp := SCP,
                        it := ktr ret }
                    iapply (CIH next)
                    isplitl [HIST]
                    · iexact HIST
                    · iexact Hwinv
                  · have HmaskFalse :
                      msk V
                        (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») V
                          (coreE.IO fn arg)) =
                        false := by
                      exact Bool.eq_false_iff.mpr Hmask
                    simp only [subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq, SB.msk_default] at HmaskFalse
                    rw [SBRed.bind]
                    simp only [itreeS.trigger, ITree.trigger, SBRed.vis]
                    simp [HmaskFalse, SB.msk_default, subevent_ag_cris_eq, subevent_call_cris_eq, subevent_pg_cris_eq, subevent_core_cris_eq]
                    unfold itreeS.vis
                    rw [itreeS.bind_vis]
                    rw [msim_take_src_vis_empty_bind_elim_eq_inline_elim]
                    istep_s
                    exact False.elim _q.down.down

private theorem inline_elim_fsem [STATE : stateGS «Σ»]
    (md : Mod.t.{g} «Σ») (msk : emask.{g} «Σ») (bd : fbody.{g} «Σ»)
    (WF : Mod.wf md) (SCP : msk_sub msk (msk_scp (Mod.scopes md) msk_true)) :
    ⊢@{iProp «Σ»} isim_fsem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.closed)
      (fl_src := sandbox_fnsemmap (Mod.fnsems md))
      (fl_tgt := sandbox_fnsemmap (Mod.fnsems (MInline.inline md)))
      (Ist := IstEq (STATE := STATE) md)
      (SB.sandbox_body (msk, bd))
      (SB.sandbox_body (inline_fsem md (msk, bd))) := by
  iunfold isim_fsem
  iintro !# %arg HIST Hwinv
  unfold inline_fsem SB.sandbox_body
  dsimp
  iapply (inline_elim_body (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (STATE := STATE)
    (md := md) (WF := WF) (msk := msk) (SCP := SCP)
    (ps := false) (pt := false) (it := bd arg))
  isplitl [HIST]
  · iexact HIST
  · iexact Hwinv

@[rocq_alias inline_elim]
theorem inline_elim (md : Mod.t.{g} «Σ») :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.closed md (MInline.inline md) := by
  iunfold ISim.t
  iintro %STATE
  iexists (IstEq (STATE := STATE) md)
  isplitl []
  · iunfold ISim.init_ist
    iintro %WF
    isplitl []
    · ipure_intro
      exact List.Subperm.refl (Mod.scopes md)
    · iintro SRC TGT
      ihave EQ := (state_eq_init_same (STATE := STATE)
        (LawfulSet.ofList (Mod.scopes md)) (Mod.initial_st md)) $$ SRC TGT
      iexact EQ
  · iunfold ISim.sim_funs
    iintro %WF
    isplitl []
    · ipure_intro
      constructor
      · intro fn value Hlookup
        cases value with
        | none =>
            have Hbad :
                (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
              WF.wf_fns fn none (by
                simpa [MInline.inline, Mod.fnsems, PartialMap.get?,
                  Std.ExtTreeMap.getElem?_map] using Hlookup)
            simp at Hbad
        | some _ => rfl
      · intro fn Hfn
        rw [elem_of_dom] at Hfn ⊢
        simpa [MInline.inline, Mod.fnsems, PartialMap.get?,
          Std.ExtTreeMap.getElem?_map] using Hfn
    · iintro %fn %Hfn
      iunfold ISim.sim_fun
      iintro %WFS %WFT %fs %Hfs
      rw [sandbox_fnsemmap_lookup] at Hfs
      change Option.map (Option.map SB.sandbox_body)
        ((Mod.fnsems md)[fn]?) = some (some fs) at Hfs
      cases Hfind : (Mod.fnsems md)[fn]? with
      | none => simp [Hfind] at Hfs
      | some opt =>
          cases opt with
          | none => simp [Hfind] at Hfs
          | some f =>
              rcases f with ⟨msk, body⟩
              simp [Hfind] at Hfs
              subst fs
              iexists SB.sandbox_body (inline_fsem md (msk, body))
              isplitl []
              · ipure_intro
                rw [sandbox_fnsemmap_lookup]
                change Option.map (Option.map SB.sandbox_body)
                  ((Mod.fnsems (MInline.inline md))[fn]?) =
                    some (some (SB.sandbox_body
                      (inline_fsem md (msk, body))))
                unfold MInline.inline Mod.fnsems
                rw [Std.ExtTreeMap.getElem?_map, Hfind]
                rfl
              · have Hlookup :
                    PartialMap.get? (omap_id (Mod.fnsems md)) fn =
                      some (msk, body) := by
                  rw [lookup_omap_id]
                  change ((Mod.fnsems md)[fn]?).bind id = some (msk, body)
                  rw [Hfind]
                  rfl
                have SCP :=
                  msk_sub_of_well_scoped_inline_elim (md := md) Hlookup
                iapply (inline_elim_fsem (Γ := Γ) (α := α) (β := β)
                  (STATE := STATE) md msk body WFS SCP)

end

end CRIS
