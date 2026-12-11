/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.Mod
public import CRIS.Modules.FSpec
public import CRIS.Modules.Sp
public import CRIS.Common.ConcRA
public import CRIS.ProofMode.HNormClasses
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Structural-module transformer (CRIS port)

Lean port of `theories/modules/SModTr.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

/- function semantics - maybe move to Mod.v? -/

@[rocq_alias fnsem]
abbrev fnsem.{g} («Σ» : GRA.{g+1}) : Type (g+2) :=
  emask.{g} «Σ» × (Option (fspec_rel.{g} «Σ») × fbody.{g} «Σ»)

namespace SModTr

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

def triggerAssume (P : iProp «Σ») : itree (crisE.{g} «Σ») Unit :=
  ITree.bind
    (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
      EventUnit.{g} (agE.Assume P))
    (fun _ : EventUnit.{g} => Ret ())

def triggerGuarantee (P : iProp «Σ») : itree (crisE.{g} «Σ») Unit :=
  ITree.bind
    (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
      EventUnit.{g} (agE.Guarantee P))
    (fun _ : EventUnit.{g} => Ret ())

def chooseAny : Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    Any.t.{g} (coreE.Choose Any.t.{g})

def takeAny : Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    Any.t.{g} (coreE.Take Any.t.{g})

def chooseNat : Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    EventNat.{g} (coreE.Choose EventNat.{g})

def triggerCall (fn : String) (args : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    Any.t.{g} (callE.Call fn args)

def triggerSpawn (fn : String) (args : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    EventNat.{g} (callE.Spawn fn args)

def triggerYield (tid : Nat) : Citree.{g} (crisE.{g} «Σ») EventUnit.{g} :=
  trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    EventUnit.{g} (callE.Yield tid)

def triggerGetTid : Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    EventNat.{g} callE.GetTid

def chooseFSpec (fsp : fspec_rel.{g} «Σ») :
    Citree.{g} (crisE.{g} «Σ») (FSpec.{g} «Σ» fsp) :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    (FSpec.{g} «Σ» fsp) (coreE.Choose (FSpec.{g} «Σ» fsp))

def takeFSpec (fsp : fspec_rel.{g} «Σ») :
    Citree.{g} (crisE.{g} «Σ») (FSpec.{g} «Σ» fsp) :=
  trigger (E := coreE.{g}) (F := crisE.{g} «Σ»)
    (FSpec.{g} «Σ» fsp) (coreE.Take (FSpec.{g} «Σ» fsp))

@[rocq_alias SModTr.HoareFun]
def HoareFun (fspo : Option (fspec_rel.{g} «Σ»)) (body : fbody.{g} «Σ») :
    fbody.{g} «Σ» :=
  match fspo with
  | some fsp =>
      fun arg =>
        ITree.bind (takeFSpec fsp) (fun PQ =>
        ITree.bind takeAny (fun varg =>
        ITree.bind (triggerAssume (PQ.Precond varg arg)) (fun _ =>
        ITree.bind (body varg) (fun vret =>
        ITree.bind chooseAny (fun ret =>
        ITree.bind (triggerGuarantee (PQ.Postcond vret ret)) (fun _ =>
        Ret (E := crisE.{g} «Σ») (R := Any.t.{g}) ret))))))
  | none => fun arg => Tau (body arg)

@[rocq_alias SModTr.omask_check]
def omask_check {T : Type (g+1)} (omsk : Option (emask.{g} «Σ»))
    (ev : crisE.{g} «Σ» T) : Bool :=
  match omsk with
  | none => true
  | some msk => msk T ev

@[rocq_alias SModTr.HoareCall]
def HoareCall (fspo : Option (fspec_rel.{g} «Σ»)) (omsk : Option (emask.{g} «Σ»))
    (fn : String) (varg : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  match fspo with
  | some fsp =>
      let callSpec : fspec_rel.{g} «Σ» :=
        if omask_check omsk
            (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
              Any.t.{g} (callE.Call fn varg))
        then fsp else fspec_to_rel fspec_trivial
      ITree.bind (chooseFSpec callSpec) (fun PQ =>
      ITree.bind chooseAny (fun arg =>
      ITree.bind (triggerGuarantee (PQ.Precond varg arg)) (fun _ =>
      ITree.bind (triggerCall fn arg) (fun ret =>
      ITree.bind takeAny (fun vret =>
      ITree.bind (triggerAssume (PQ.Postcond vret ret)) (fun _ =>
      Ret (E := crisE.{g} «Σ») (R := Any.t.{g}) vret))))))
  | none =>
      triggerCall fn varg

@[rocq_alias SModTr.HoareSpawn]
def HoareSpawn (fspo : Option (fspec_rel.{g} «Σ»)) (imgconc : Bool)
    (fn : String) (varg : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  if imgconc then
    ITree.bind chooseAny (fun arg =>
    ITree.bind (triggerSpawn fn arg) (fun tid =>
    ITree.bind (triggerAssume (YIELD tid.down)) (fun _ =>
    ITree.bind (chooseFSpec (or_else fspo (fspec_to_rel fspec_trivial))) (fun PQ =>
    ITree.bind
      (triggerGuarantee (iprop(
        (YIELD tid.down) -∗ (TID tid.down) -∗
          (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))) -∗
          (PQ.Precond varg arg))))
      (fun _ =>
    Ret (E := crisE.{g} «Σ») (R := EventNat.{g}) tid)))))
  else
    triggerSpawn fn varg

@[rocq_alias SModTr.HoareYield]
def HoareYield (imgconc : Bool) (omsk : Option (emask.{g} «Σ»)) (ntid : Nat) :
    Citree.{g} (crisE.{g} «Σ») EventUnit.{g} :=
  if imgconc then
    ITree.bind chooseNat (fun stid =>
    ITree.bind
      (triggerGuarantee
        (if omask_check omsk
            (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
              EventUnit.{g} (callE.Yield ntid))
        then iprop((TID stid.down) ∗ (YIELD ntid) ∗
          (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))))
        else iprop(emp)))
      (fun _ =>
    ITree.bind (triggerYield ntid) (fun _ =>
    ITree.bind
      (triggerAssume (iprop((TID stid.down) ∗ (YIELD stid.down) ∗
        (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset)))))
      )
      (fun _ =>
    Ret (E := crisE.{g} «Σ») (R := EventUnit.{g}) PUnit.unit))))
  else
    triggerYield ntid

@[rocq_alias SModTr.HoareGetTid]
def HoareGetTid (imgconc : Bool) (omsk : Option (emask.{g} «Σ»)) :
    Citree.{g} (crisE.{g} «Σ») EventNat.{g} :=
  if imgconc then
    ITree.bind chooseNat (fun stid =>
    ITree.bind
      (triggerGuarantee
        (if omask_check omsk
            (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
              EventNat.{g} callE.GetTid)
        then iprop((TID stid.down)) else iprop(emp)))
      (fun _ =>
    ITree.bind triggerGetTid (fun tid =>
    ITree.bind (triggerAssume (iprop(⌜tid.down = stid.down⌝ ∗ (TID stid.down)))) (fun _ =>
    Ret (E := crisE.{g} «Σ») (R := EventNat.{g}) tid))))
  else
    triggerGetTid

@[rocq_alias SModTr.handle]
def handle (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»)) :
    crisE.{g} «Σ» ~> itreeV (crisE.{g} «Σ») :=
  fun T ev =>
    match ev with
    | sum1.inl1 ag =>
        itreeV_vis
          (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») T ag)
          (fun v : T => Ret (E := crisE.{g} «Σ») v)
    | sum1.inr1 (sum1.inl1 c) =>
        match c with
        | callE.Call fn args =>
            itreeV_nvis (HoareCall (PartialMap.get? sp.1 (fname.funid fn)) omsk fn args)
        | callE.Spawn fn args =>
            itreeV_nvis (HoareSpawn (Γ := Γ) (α := α) (β := β)
              (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn args)
        | callE.Yield tid =>
            itreeV_nvis (HoareYield (Γ := Γ) (α := α) (β := β) sp.2 omsk tid)
        | callE.GetTid =>
            itreeV_nvis (HoareGetTid sp.2 omsk)
    | sum1.inr1 (sum1.inr1 (sum1.inl1 pg)) =>
        itreeV_vis
          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») T pg)
          (fun v : T => Ret (E := crisE.{g} «Σ») v)
    | sum1.inr1 (sum1.inr1 (sum1.inr1 c)) =>
        itreeV_vis
          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») T c)
          (fun v : T => Ret (E := crisE.{g} «Σ») v)

@[rocq_alias SModTr._trans]
def _trans (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (itr : itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  interpV (handle (Γ := Γ) (α := α) (β := β) sp omsk) R itr

@[rocq_alias SModTr.trans]
def trans (sp : specmap.{g} «Σ») {R : Type r}
    (itr : itree (crisE.{g} «Σ») R) : itree (crisE.{g} «Σ») R :=
  _trans (Γ := Γ) (α := α) (β := β) sp none itr

@[rocq_alias SModTr.trans_fnsem]
def trans_fnsem (sp : specmap.{g} «Σ»)
    (sem : Option (fspec_rel.{g} «Σ») × fbody.{g} «Σ») : fbody.{g} «Σ» :=
  let (fspo, fbd) := sem
  HoareFun fspo (fun arg => trans (Γ := Γ) (α := α) (β := β) sp (fbd arg))

@[rocq_alias SModTr.trans_cancel]
def trans_cancel (sp : specmap.{g} «Σ») (sem : fnsem.{g} «Σ») :
    fbody.{g} «Σ» :=
  let (msk, fsem) := sem
  let (fspo, fbd) := fsem
  HoareFun fspo
    (fun arg => _trans (Γ := Γ) (α := α) (β := β) sp (some msk) (fbd arg))

end SModTr

syntax:59 "↧ " term:60 : term

@[app_unexpander SModTr.trans]
meta def unexpandSModTrTrans : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $it) => `(↧ $it)
  | _ => throw ()

syntax:max "⇓smod(" term ")" : term
macro_rules
  | `(⇓smod($sp)) => `(SModTr.trans $sp)

namespace SRed

open SModTr

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

omit [concGS «Σ»] in
private theorem forward_vis {E : CRIS.iEvent.{g}} [E -< crisE.{g} «Σ»]
    {X : Type (g+1)} (ev : E X) :
    itreeV_itree
        (itreeV_vis
          (subevent (E := E) (F := crisE.{g} «Σ») X ev)
          (fun r : X => Ret (E := crisE.{g} «Σ») r)) =
      trigger (E := E) (F := crisE.{g} «Σ») X ev := by
  unfold itreeV_itree itreeS.trigger
  simp [ITree.trigger, itreeS.bind_ret_r]

@[rocq_alias SRed._bind]
theorem _bind (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} {S : Type s} (s : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») S) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk (s >>= k) =
      ITree.bind (_trans (Γ := Γ) (α := α) (β := β) sp omsk s)
        (fun st => _trans (Γ := Γ) (α := α) (β := β) sp omsk (k st)) := by
  unfold SModTr._trans
  rw [interpV_bind]

@[rocq_alias SRed._tau]
theorem _tau (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (t : itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk (Tau t) =
      Tau (_trans (Γ := Γ) (α := α) (β := β) sp omsk t) := by
  unfold SModTr._trans
  rw [interpV_tau]

@[rocq_alias SRed._ret]
theorem _ret (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (t : R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (Ret t : itree (crisE.{g} «Σ») R) = Ret t := by
  unfold SModTr._trans
  rw [interpV_ret]

@[rocq_alias SRed._vis_agE]
theorem _vis_agE (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {X : Type (g+1)} {R : Type r} (ev : agE.{g} «Σ» X)
    (ktr : X → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev) ktr) =
      Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev)
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) := by
  unfold SModTr._trans
  rw [interpV_vis]
  unfold SModTr.handle
  change
    ITree.bind
        (itreeV_itree
          (itreeV_vis
            (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev)
            (fun v : X => Ret (E := crisE.{g} «Σ») v)))
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) =
      Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev)
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x))
  rw [forward_vis (E := agE.{g} «Σ») ev]
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]

@[rocq_alias SRed._vis_pgE]
theorem _vis_pgE (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {X : Type (g+1)} {R : Type r} (ev : pgE.{g} X)
    (ktr : X → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev) ktr) =
      Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) := by
  unfold SModTr._trans
  rw [interpV_vis]
  unfold SModTr.handle
  change
    ITree.bind
        (itreeV_itree
          (itreeV_vis
            (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)
            (fun v : X => Ret (E := crisE.{g} «Σ») v)))
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) =
      Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x))
  rw [forward_vis (E := pgE.{g}) ev]
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]

@[rocq_alias SRed._vis_coreE]
theorem _vis_coreE (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {X : Type (g+1)} {R : Type r} (ev : coreE.{g} X)
    (ktr : X → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev) ktr) =
      Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) := by
  unfold SModTr._trans
  rw [interpV_vis]
  unfold SModTr.handle
  change
    ITree.bind
        (itreeV_itree
          (itreeV_vis
            (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev)
            (fun v : X => Ret (E := crisE.{g} «Σ») v)))
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) =
      Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x))
  rw [forward_vis (E := coreE.{g}) ev]
  unfold itreeS.trigger ITree.trigger
  rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]

@[rocq_alias SRed._vis_call]
theorem _vis_call (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (fn : String) (args : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn args)) ktr) =
      Tau (ITree.bind (HoareCall (PartialMap.get? sp.1 (fname.funid fn)) omsk fn args)
        (fun r => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr r))) := by
  unfold SModTr._trans
  rw [interpV_vis]
  rw [subevent_call_cris_eq]
  change
    (itreeV_itree
        (itreeV_nvis (HoareCall (PartialMap.get? sp.1 (fname.funid fn)) omsk fn args)) >>=
      fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) =
    Tau (ITree.bind (HoareCall (PartialMap.get? sp.1 (fname.funid fn)) omsk fn args)
      (fun r => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr r)))
  unfold itreeV_itree
  rw [itreeS.bind_tau]

@[rocq_alias SRed._vis_spawn]
theorem _vis_spawn (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (fn : String) (args : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn args)) ktr) =
      Tau (ITree.bind (HoareSpawn (Γ := Γ) (α := α) (β := β)
        (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn args)
        (fun r => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr r))) := by
  unfold SModTr._trans
  rw [interpV_vis]
  rw [subevent_call_cris_eq]
  change
    (itreeV_itree
        (itreeV_nvis (HoareSpawn (Γ := Γ) (α := α) (β := β)
          (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn args)) >>=
      fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) =
    Tau (ITree.bind (HoareSpawn (Γ := Γ) (α := α) (β := β)
      (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn args)
      (fun r => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr r)))
  unfold itreeV_itree
  rw [itreeS.bind_tau]

@[rocq_alias SRed._vis_yield]
theorem _vis_yield (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) ktr) =
      Tau (ITree.bind (HoareYield (Γ := Γ) (α := α) (β := β) sp.2 omsk tid)
        (fun r => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr r))) := by
  unfold SModTr._trans
  rw [interpV_vis]
  rw [subevent_call_cris_eq]
  change
    (itreeV_itree
        (itreeV_nvis (HoareYield (Γ := Γ) (α := α) (β := β) sp.2 omsk tid)) >>=
      fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) =
    Tau (ITree.bind (HoareYield (Γ := Γ) (α := α) (β := β) sp.2 omsk tid)
      (fun r => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr r)))
  unfold itreeV_itree
  rw [itreeS.bind_tau]

@[rocq_alias SRed._vis_gettid]
theorem _vis_gettid (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) ktr) =
      Tau (ITree.bind (HoareGetTid sp.2 omsk)
        (fun r => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr r))) := by
  unfold SModTr._trans
  rw [interpV_vis]
  rw [subevent_call_cris_eq]
  change
    (itreeV_itree (itreeV_nvis (HoareGetTid sp.2 omsk)) >>=
      fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) =
    Tau (ITree.bind (HoareGetTid sp.2 omsk)
      (fun r => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr r)))
  unfold itreeV_itree
  rw [itreeS.bind_tau]

@[rocq_alias SRed._pg]
theorem _pg (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type (g+1)} (ev : pgE.{g} R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») R ev) =
      (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») R ev) := by
  unfold SModTr._trans itreeS.trigger
  rw [interpV_trigger]
  unfold SModTr.handle
  exact forward_vis (E := pgE.{g}) ev

@[rocq_alias SRed._core]
theorem _core (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type (g+1)} (ev : coreE.{g} R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») R ev) =
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») R ev) := by
  unfold SModTr._trans itreeS.trigger
  rw [interpV_trigger]
  unfold SModTr.handle
  exact forward_vis (E := coreE.{g}) ev

@[rocq_alias SRed._ag]
theorem _ag (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type (g+1)} (ev : agE.{g} «Σ» R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») R ev) =
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») R ev) := by
  unfold SModTr._trans itreeS.trigger
  rw [interpV_trigger]
  unfold SModTr.handle
  exact forward_vis (E := agE.{g} «Σ») ev

@[rocq_alias SRed._assumeK]
theorem _assumeK (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (P : Prop) (itr : itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (assumeK (E := crisE.{g} «Σ») P itr) =
      assumeK (E := crisE.{g} «Σ») P
        (_trans (Γ := Γ) (α := α) (β := β) sp omsk itr) := by
  unfold assumeK itreeS.vis
  rw [_vis_coreE]

@[rocq_alias SRed._guaranteeK]
theorem _guaranteeK (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (P : Prop) (itr : itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (guaranteeK (E := crisE.{g} «Σ») P itr) =
      guaranteeK (E := crisE.{g} «Σ») P
        (_trans (Γ := Γ) (α := α) (β := β) sp omsk itr) := by
  unfold guaranteeK itreeS.vis
  rw [_vis_coreE]

@[rocq_alias SRed._unwrapUK]
theorem _unwrapUK (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {X : Type u} {R : Type r} (x : Option X)
    (ktr : X → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (unwrapUK (E := crisE.{g} «Σ») x ktr) =
      unwrapUK (E := crisE.{g} «Σ») x
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) := by
  cases x with
  | some _ => rfl
  | none =>
      unfold unwrapUK impossibleU
      rw [_bind, _core]
      apply congrArg
      funext h
      exact False.elim h.down.down

@[rocq_alias SRed._unwrapNK]
theorem _unwrapNK (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {X : Type u} {R : Type r} (x : Option X)
    (ktr : X → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (unwrapNK (E := crisE.{g} «Σ») x ktr) =
      unwrapNK (E := crisE.{g} «Σ») x
        (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (ktr x)) := by
  cases x with
  | some _ => rfl
  | none =>
      unfold unwrapNK impossibleN
      rw [_bind, _core]
      apply congrArg
      funext h
      exact False.elim h.down.down

@[rocq_alias SRed._yield]
theorem _yield (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»)) (tid : Nat) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) =
      Tau (HoareYield (Γ := Γ) (α := α) (β := β) sp.2 omsk tid) := by
  unfold SModTr._trans itreeS.trigger
  rw [interpV_trigger]
  rfl

@[rocq_alias SRed._spawn]
theorem _spawn (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    (fn : String) (args : Any.t.{g}) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn args)) =
      Tau (HoareSpawn (Γ := Γ) (α := α) (β := β)
        (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn args) := by
  unfold SModTr._trans itreeS.trigger
  rw [interpV_trigger]
  rfl

@[rocq_alias SRed._gettid]
theorem _gettid (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»)) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) =
      Tau (HoareGetTid sp.2 omsk) := by
  unfold SModTr._trans itreeS.trigger
  rw [interpV_trigger]
  rfl

@[rocq_alias SRed._call]
theorem _call (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    (fn : String) (args : Any.t.{g}) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn args)) =
      Tau (HoareCall (PartialMap.get? sp.1 (fname.funid fn)) omsk fn args) := by
  unfold SModTr._trans itreeS.trigger
  rw [interpV_trigger]
  rfl

@[rocq_alias SRed._ru]
theorem _ru (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    (pp : iProp «Σ» → iProp «Σ» → Prop) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk (RealUpdate («Σ» := «Σ») pp) =
      RealUpdate («Σ» := «Σ») pp := by
  unfold RealUpdate
  rw [CRIS.Seal.sealing_eq]
  rw [_bind, _core]
  apply congrArg
  funext pr
  rw [_bind, _ag]
  apply congrArg
  funext _
  rw [_bind, _ag]
  apply congrArg
  funext _
  rw [_ret]

@[rocq_alias SRed._ruK]
theorem _ruK (sp : specmap.{g} «Σ») (omsk : Option (emask.{g} «Σ»))
    {R : Type r} (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k : Unit → itree (crisE.{g} «Σ») R) :
    _trans (Γ := Γ) (α := α) (β := β) sp omsk (RealUpdateK pp k) =
      RealUpdateK pp (fun x => _trans (Γ := Γ) (α := α) (β := β) sp omsk (k x)) := by
  unfold RealUpdateK
  rw [_bind, _ru]

@[rocq_alias SRed.bind]
theorem bind (sp : specmap.{g} «Σ») {R : Type r} {S : Type s}
    (s : itree (crisE.{g} «Σ») R) (k : R → itree (crisE.{g} «Σ») S) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp (s >>= k) =
      ITree.bind (SModTr.trans (Γ := Γ) (α := α) (β := β) sp s)
        (fun st => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k st)) :=
  _bind (Γ := Γ) (α := α) (β := β) sp none s k

@[rocq_alias SRed.tau]
theorem tau (sp : specmap.{g} «Σ») {R : Type r}
    (t : itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp (Tau t) =
      Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) sp t) :=
  _tau (Γ := Γ) (α := α) (β := β) sp none t

@[rocq_alias SRed.ret]
theorem ret (sp : specmap.{g} «Σ») {R : Type r} (t : R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Ret t : itree (crisE.{g} «Σ») R) = Ret t :=
  _ret (Γ := Γ) (α := α) (β := β) sp none t

@[rocq_alias SRed.vis_agE]
theorem vis_agE (sp : specmap.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : agE.{g} «Σ» X) (ktr : X → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev) ktr) =
      Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev)
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)) :=
  _vis_agE (Γ := Γ) (α := α) (β := β) sp none ev ktr

@[rocq_alias SRed.vis_pgE]
theorem vis_pgE (sp : specmap.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : pgE.{g} X) (ktr : X → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev) ktr) =
      Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)) :=
  _vis_pgE (Γ := Γ) (α := α) (β := β) sp none ev ktr

@[rocq_alias SRed.vis_coreE]
theorem vis_coreE (sp : specmap.{g} «Σ») {X : Type (g+1)} {R : Type r}
    (ev : coreE.{g} X) (ktr : X → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev) ktr) =
      Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)) :=
  _vis_coreE (Γ := Γ) (α := α) (β := β) sp none ev ktr

@[rocq_alias SRed.vis_call]
theorem vis_call (sp : specmap.{g} «Σ») {R : Type r} (fn : String) (args : Any.t.{g})
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn args)) ktr) =
      Tau (ITree.bind (HoareCall (PartialMap.get? sp.1 (fname.funid fn)) none fn args)
        (fun r => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) :=
  _vis_call (Γ := Γ) (α := α) (β := β) sp none fn args ktr

@[rocq_alias SRed.vis_spawn]
theorem vis_spawn (sp : specmap.{g} «Σ») {R : Type r} (fn : String) (args : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn args)) ktr) =
      Tau (ITree.bind (HoareSpawn (Γ := Γ) (α := α) (β := β)
        (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn args)
        (fun r => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) :=
  _vis_spawn (Γ := Γ) (α := α) (β := β) sp none fn args ktr

@[rocq_alias SRed.vis_yield]
theorem vis_yield (sp : specmap.{g} «Σ») {R : Type r} (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) ktr) =
      Tau (ITree.bind (HoareYield (Γ := Γ) (α := α) (β := β) sp.2 none tid)
        (fun r => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) :=
  _vis_yield (Γ := Γ) (α := α) (β := β) sp none tid ktr

@[rocq_alias SRed.vis_gettid]
theorem vis_gettid (sp : specmap.{g} «Σ») {R : Type r}
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) ktr) =
      Tau (ITree.bind (HoareGetTid sp.2 none)
        (fun r => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr r))) :=
  _vis_gettid (Γ := Γ) (α := α) (β := β) sp none ktr

@[rocq_alias SRed.assumeK]
theorem assumeK (sp : specmap.{g} «Σ») {R : Type r} (P : Prop)
    (itr : itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (CRIS.assumeK (E := crisE.{g} «Σ») P itr) =
      CRIS.assumeK (E := crisE.{g} «Σ») P
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr) :=
  _assumeK (Γ := Γ) (α := α) (β := β) sp none P itr

@[rocq_alias SRed.guaranteeK]
theorem guaranteeK (sp : specmap.{g} «Σ») {R : Type r} (P : Prop)
    (itr : itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (CRIS.guaranteeK (E := crisE.{g} «Σ») P itr) =
      CRIS.guaranteeK (E := crisE.{g} «Σ») P
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr) :=
  _guaranteeK (Γ := Γ) (α := α) (β := β) sp none P itr

@[rocq_alias SRed.unwrapUK]
theorem unwrapUK (sp : specmap.{g} «Σ») {X : Type u} {R : Type r} (x : Option X)
    (ktr : X → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (CRIS.unwrapUK (E := crisE.{g} «Σ») x ktr) =
      CRIS.unwrapUK (E := crisE.{g} «Σ») x
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)) :=
  _unwrapUK (Γ := Γ) (α := α) (β := β) sp none x ktr

@[rocq_alias SRed.unwrapNK]
theorem unwrapNK (sp : specmap.{g} «Σ») {X : Type u} {R : Type r} (x : Option X)
    (ktr : X → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (CRIS.unwrapNK (E := crisE.{g} «Σ») x ktr) =
      CRIS.unwrapNK (E := crisE.{g} «Σ») x
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)) :=
  _unwrapNK (Γ := Γ) (α := α) (β := β) sp none x ktr

@[rocq_alias SRed.yield]
theorem yield (sp : specmap.{g} «Σ») (tid : Nat) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) =
      Tau (HoareYield (Γ := Γ) (α := α) (β := β) sp.2 none tid) :=
  _yield (Γ := Γ) (α := α) (β := β) sp none tid

@[rocq_alias SRed.spawn]
theorem spawn (sp : specmap.{g} «Σ») (fn : String) (args : Any.t.{g}) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn args)) =
      Tau (HoareSpawn (Γ := Γ) (α := α) (β := β)
        (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn args) :=
  _spawn (Γ := Γ) (α := α) (β := β) sp none fn args

@[rocq_alias SRed.gettid]
theorem gettid (sp : specmap.{g} «Σ») :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) =
      Tau (HoareGetTid sp.2 none) :=
  _gettid (Γ := Γ) (α := α) (β := β) sp none

@[rocq_alias SRed.call]
theorem call (sp : specmap.{g} «Σ») (fn : String) (args : Any.t.{g}) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn args)) =
      Tau (HoareCall (PartialMap.get? sp.1 (fname.funid fn)) none fn args) :=
  _call (Γ := Γ) (α := α) (β := β) sp none fn args

@[rocq_alias SRed.pg]
theorem pg (sp : specmap.{g} «Σ») {R : Type (g+1)} (ev : pgE.{g} R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») R ev) =
      (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») R ev) :=
  _pg (Γ := Γ) (α := α) (β := β) sp none ev

@[rocq_alias SRed.core]
theorem core (sp : specmap.{g} «Σ») {R : Type (g+1)} (ev : coreE.{g} R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») R ev) =
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») R ev) :=
  _core (Γ := Γ) (α := α) (β := β) sp none ev

@[rocq_alias SRed.ag]
theorem ag (sp : specmap.{g} «Σ») {R : Type (g+1)} (ev : agE.{g} «Σ» R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») R ev) =
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») R ev) :=
  _ag (Γ := Γ) (α := α) (β := β) sp none ev

@[rocq_alias SRed.ru]
theorem ru (sp : specmap.{g} «Σ») (pp : iProp «Σ» → iProp «Σ» → Prop) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp (RealUpdate («Σ» := «Σ») pp) =
      RealUpdate («Σ» := «Σ») pp :=
  _ru (Γ := Γ) (α := α) (β := β) sp none pp

@[rocq_alias SRed.ruK]
theorem ruK (sp : specmap.{g} «Σ») {R : Type r}
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k : Unit → itree (crisE.{g} «Σ») R) :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp (RealUpdateK pp k) =
      RealUpdateK pp (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x)) :=
  _ruK (Γ := Γ) (α := α) (β := β) sp none pp k

end SRed

section INSTANCES

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias HNormContext_SModTr_trans]
instance {R : Type r} (sp : specmap.{g} «Σ»)
    (itr : itree (crisE.{g} «Σ») R) :
    HNormContext
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr)
      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp) itr where
  HNormContext_equal := rfl

@[rocq_alias HNormReduce_S_ret]
instance (priority := default - 10) {A : Type a} (sp : specmap.{g} «Σ») (x : A) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (Ret x) (Ret x) false where
  HNormReduce_equal := SRed.ret sp x

@[rocq_alias HNormReduce_S_tau]
instance (priority := default - 10) {A : Type a} (sp : specmap.{g} «Σ»)
    (t : itree (crisE.{g} «Σ») A) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (Tau t) (Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) sp t)) false where
  HNormReduce_equal := SRed.tau sp t

@[rocq_alias HNormReduce_S_vis_agE]
instance (priority := default - 5) {X : Type (g+1)} {R : Type r}
    (sp : specmap.{g} «Σ») (e : agE.{g} «Σ» X)
    (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (itreeS.vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») e k)
      (itreeS.vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») e
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_agE sp e k

instance (priority := default - 10) hNormReduce_S_vis_agE_raw
    {X : Type (g+1)} {R : Type r} (sp : specmap.{g} «Σ»)
    (e : agE.{g} «Σ» X) (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (Vis (sum1.inl1 e) k)
      (Vis (sum1.inl1 e)
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_agE sp e k

@[rocq_alias HNormReduce_S_vis_spawn]
instance (priority := default - 5) {R : Type r} (sp : specmap.{g} «Σ»)
    (fn : String) (args : Any.t.{g})
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ»)
        (callE.Spawn fn args) k)
      (Tau
        (r <- SModTr.HoareSpawn (Γ := Γ) (α := α) (β := β)
            (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn args ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k r))) false where
  HNormReduce_equal := SRed.vis_spawn sp fn args k

instance (priority := default - 10) hNormReduce_S_vis_spawn_raw
    {R : Type r} (sp : specmap.{g} «Σ») (fn : String) (args : Any.t.{g})
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (Vis (sum1.inr1 (sum1.inl1 (callE.Spawn fn args))) k)
      (Tau
        (r <- SModTr.HoareSpawn (Γ := Γ) (α := α) (β := β)
            (PartialMap.get? sp.1 (fname.funid fn)) sp.2 fn args ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k r))) false where
  HNormReduce_equal := SRed.vis_spawn sp fn args k

@[rocq_alias HNormReduce_S_vis_yield]
instance (priority := default - 5) {R : Type r} (sp : specmap.{g} «Σ»)
    (tid : Nat) (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ»)
        (callE.Yield tid) k)
      (Tau
        (x <- SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sp.2 none tid ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_yield sp tid k

instance (priority := default - 10) hNormReduce_S_vis_yield_raw
    {R : Type r} (sp : specmap.{g} «Σ») (tid : Nat)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (Vis (sum1.inr1 (sum1.inl1 (callE.Yield tid))) k)
      (Tau
        (x <- SModTr.HoareYield (Γ := Γ) (α := α) (β := β) sp.2 none tid ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_yield sp tid k

@[rocq_alias HNormReduce_S_vis_gettid]
instance (priority := default - 5) {R : Type r} (sp : specmap.{g} «Σ»)
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») callE.GetTid k)
      (Tau
        (x <- SModTr.HoareGetTid sp.2 none ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_gettid sp k

instance (priority := default - 10) hNormReduce_S_vis_gettid_raw
    {R : Type r} (sp : specmap.{g} «Σ»)
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (Vis (sum1.inr1 (sum1.inl1 callE.GetTid)) k)
      (Tau
        (x <- SModTr.HoareGetTid sp.2 none ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_gettid sp k

@[rocq_alias HNormReduce_S_vis_call]
instance (priority := default - 5) {R : Type r} (sp : specmap.{g} «Σ»)
    (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ»)
        (callE.Call fn args) k)
      (Tau
        (r <- SModTr.HoareCall
            (PartialMap.get? sp.1 (fname.funid fn)) none fn args ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k r))) false where
  HNormReduce_equal := SRed.vis_call sp fn args k

instance (priority := default - 10) hNormReduce_S_vis_call_raw
    {R : Type r} (sp : specmap.{g} «Σ») (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (Vis (sum1.inr1 (sum1.inl1 (callE.Call fn args))) k)
      (Tau
        (r <- SModTr.HoareCall
            (PartialMap.get? sp.1 (fname.funid fn)) none fn args ;;
          SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k r))) false where
  HNormReduce_equal := SRed.vis_call sp fn args k

@[rocq_alias HNormReduce_S_vis_pgE]
instance (priority := default - 5) {X : Type (g+1)} {R : Type r}
    (sp : specmap.{g} «Σ») (e : pgE.{g} X)
    (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (itreeS.vis (E := pgE.{g}) (F := crisE.{g} «Σ») e k)
      (itreeS.vis (E := pgE.{g}) (F := crisE.{g} «Σ») e
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_pgE sp e k

instance (priority := default - 10) hNormReduce_S_vis_pgE_raw
    {X : Type (g+1)} {R : Type r} (sp : specmap.{g} «Σ»)
    (e : pgE.{g} X) (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (Vis (sum1.inr1 (sum1.inr1 (sum1.inl1 e))) k)
      (Vis (sum1.inr1 (sum1.inr1 (sum1.inl1 e)))
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_pgE sp e k

@[rocq_alias HNormReduce_S_vis_coreE]
instance (priority := default - 5) {X : Type (g+1)} {R : Type r}
    (sp : specmap.{g} «Σ») (e : coreE.{g} X)
    (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ») e k)
      (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ») e
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_coreE sp e k

instance (priority := default - 10) hNormReduce_S_vis_coreE_raw
    {X : Type (g+1)} {R : Type r} (sp : specmap.{g} «Σ»)
    (e : coreE.{g} X) (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (Vis (sum1.inr1 (sum1.inr1 (sum1.inr1 e))) k)
      (Vis (sum1.inr1 (sum1.inr1 (sum1.inr1 e)))
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.vis_coreE sp e k

@[rocq_alias HNormReduce_S_assumeK]
instance (priority := default - 5) {R : Type r} (sp : specmap.{g} «Σ»)
    (P : Prop) (t : itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (assumeK P t)
      (assumeK P (SModTr.trans (Γ := Γ) (α := α) (β := β) sp t)) false where
  HNormReduce_equal := SRed.assumeK sp P t

@[rocq_alias HNormReduce_S_guaranteeK]
instance (priority := default - 5) {R : Type r} (sp : specmap.{g} «Σ»)
    (P : Prop) (t : itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (guaranteeK P t)
      (guaranteeK P (SModTr.trans (Γ := Γ) (α := α) (β := β) sp t)) false where
  HNormReduce_equal := SRed.guaranteeK sp P t

@[rocq_alias HNormReduce_S_unwrapUK]
instance (priority := default - 15) {X : Type x} {R : Type r}
    (sp : specmap.{g} «Σ») (x : Option X)
    (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (unwrapUK x k)
      (unwrapUK x
        (fun y => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k y))) false where
  HNormReduce_equal := SRed.unwrapUK sp x k

@[rocq_alias HNormReduce_S_unwrapNK]
instance (priority := default - 15) {X : Type x} {R : Type r}
    (sp : specmap.{g} «Σ») (x : Option X)
    (k : X → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (unwrapNK x k)
      (unwrapNK x
        (fun y => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k y))) false where
  HNormReduce_equal := SRed.unwrapNK sp x k

@[rocq_alias HNormReduce_S_RealUpdateK]
instance (priority := default - 5) {R : Type r} (sp : specmap.{g} «Σ»)
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k : Unit → itree (crisE.{g} «Σ») R) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp)
      (RealUpdateK pp k)
      (RealUpdateK pp
        (fun x => SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x))) false where
  HNormReduce_equal := SRed.ruK sp pp k

@[rocq_alias HNormReduce_S_bind]
instance (priority := default - 30) {A : Type a} {B : Type b}
    (sp : specmap.{g} «Σ») (t : itree (crisE.{g} «Σ») A)
    (k : A → itree (crisE.{g} «Σ») B) :
    HNormReduce (SModTr.trans (Γ := Γ) (α := α) (β := β) sp) (t >>= k)
      (x <- SModTr.trans (Γ := Γ) (α := α) (β := β) sp t ;;
        SModTr.trans (Γ := Γ) (α := α) (β := β) sp (k x)) false where
  HNormReduce_equal := SRed.bind sp t k

end INSTANCES

end

end CRIS
