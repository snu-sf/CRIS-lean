/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingResource
public import CRIS.IrisSystem.Lib.GhostMap
public import Iris.BI.BigOp
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping erasure protocol resources

Lean port of `library/helping/HelpingOnOffResource.v`.
-/

namespace CRIS

open Iris hiding Qp DFrac Agree
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped PartialMap

set_option linter.unusedVariables false

noncomputable section

namespace HelpingResources

variable {«Σ» : GRA.{g+2}} [hhelp : helpingGS.{g} «Σ»]

include hhelp

def helpAuthR (reqmap : GMap Nat help_state.{g}) : helpingRA.{g} :=
  ((none : Option OwnERA.{g+2}),
    some (ULift.up
      (GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
        (Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g})) reqmap) :
          GMapView.GMapViewUR Qp Nat (Agree help_state.{g}))))

@[rocq_alias HelpAuth]
def HelpAuth (reqmap : GMap Nat help_state.{g}) : iProp «Σ» :=
  let _ : inG helpingRA.{g} «Σ» :=
    (inferInstance : helpingGS.{g} «Σ»).tohelpingGpreS.helping_inG
  own (inferInstance : helpingGS.{g} «Σ»).help_name (helpAuthR reqmap)

@[rocq_alias help_erasure_init_cond]
def help_erasure_init_cond : iProp «Σ» :=
  HelpAuth (hhelp := hhelp) ∅

private theorem HelpAuth_Help_sep (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (df : DFrac Qp) (st : help_state.{g}) :
    (iprop(HelpAuth (hhelp := hhelp) reqmap ∗ Help reqid df st) : iProp «Σ») ⊢
      iprop(⌜PartialMap.get? reqmap reqid = some st⌝ : iProp «Σ») := by
  unfold HelpAuth Help
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») (inferInstance : helpingGS.{g} «Σ»).help_name
      (helpAuthR reqmap) (helpFragR reqid df st)) ?_
  apply pure_mono
  intro hv
  have hvmap : ✓ (GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
        (Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g})) reqmap) •
      GMapView.frag (F := Qp) reqid df (Agree.toAgree st) :
        GMapView.GMapViewUR Qp Nat (Agree help_state.{g})) := by
    exact hv.2
  obtain ⟨v', _hdp, _hdq, hlookup, _hv', hincl⟩ :=
    GMapView.both_dfrac_valid_discrete_total
      (DFrac.own (1 : Qp))
      (Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g})) reqmap)
      reqid df (Agree.toAgree st) hvmap
  obtain ⟨w, hmw, hweq⟩ := GMapHelpers.lookup_map_eq_some hlookup
  subst hweq
  have hst : st = w := Agree.toAgree_included_L hincl
  rw [hst]
  exact hmw

@[rocq_alias HelpAuth_Help]
theorem HelpAuth_Help (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (df : DFrac Qp) (st : help_state.{g}) :
    ⊢@{iProp «Σ»} iprop(HelpAuth (hhelp := hhelp) reqmap -∗
      Help reqid df st -∗ ⌜PartialMap.get? reqmap reqid = some st⌝) := by
  iintro Hauth Hfrag
  iapply (HelpAuth_Help_sep (hhelp := hhelp) reqmap reqid df st)
  isplitl [Hauth]
  · iexact Hauth
  · iexact Hfrag

private theorem HelpAuth_issue_BI (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (N : Option Namespace) (arg : SAny.t.{g})
    (Hfresh : PartialMap.get? reqmap reqid = none) :
    (HelpAuth (hhelp := hhelp) reqmap : iProp «Σ») ⊢
      iprop(|==> (HelpAuth (hhelp := hhelp)
        (PartialMap.insert reqmap reqid (help_state.Pend N arg)) ∗
        HelpPend (hhelp := hhelp) reqid N arg)) := by
  unfold HelpAuth HelpPend Help
  have Hupd := own_update («Σ» := «Σ»)
    (inferInstance : helpingGS.{g} «Σ»).help_name
    (show
      helpAuthR reqmap ~~>₀
        helpAuthR (PartialMap.insert reqmap reqid (help_state.Pend N arg)) •
          helpFragR reqid (DFrac.own (1 : Qp)) (help_state.Pend N arg) from by
      unfold helpAuthR helpFragR
      rw [show Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g}))
            (PartialMap.insert reqmap reqid (help_state.Pend N arg)) =
          PartialMap.insert
            (Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g})) reqmap)
            reqid (Agree.toAgree (help_state.Pend N arg))
        from GMapHelpers.map_insert]
      apply Discrete.Update.prod
      · exact Discrete.Update.id
      · apply Discrete.Update.option
        exact ulift_update (GMapView.alloc (F := Qp)
          (m := Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g})) reqmap)
          (k := reqid) (dq := DFrac.own (1 : Qp))
          (v := Agree.toAgree (help_state.Pend N arg))
          (by
            rw [GMapHelpers.get?_map (Agree.toAgree (α := help_state.{g}))
              reqmap reqid, Hfresh]
            rfl)
          Discrete.DFrac.valid_own_one Iris.Agree.toAgree_valid))
  rw [own_op (inferInstance : helpingGS.{g} «Σ»).help_name
    (helpAuthR (PartialMap.insert reqmap reqid (help_state.Pend N arg)))
    (helpFragR reqid (DFrac.own (1 : Qp)) (help_state.Pend N arg))] at Hupd
  exact Hupd

@[rocq_alias HelpAuth_issue]
theorem HelpAuth_issue (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (N : Option Namespace) (arg : SAny.t.{g})
    (Hfresh : PartialMap.get? reqmap reqid = none) :
    ⊢@{iProp «Σ»} iprop(HelpAuth (hhelp := hhelp) reqmap ==∗
      (HelpAuth (hhelp := hhelp)
        (PartialMap.insert reqmap reqid (help_state.Pend N arg)) ∗
       HelpPend (hhelp := hhelp) reqid N arg)) := by
  iintro Hauth
  iapply (HelpAuth_issue_BI (hhelp := hhelp) reqmap reqid N arg Hfresh)
  iexact Hauth

private theorem HelpAuth_update_BI (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (st1 st2 : help_state.{g}) :
    (iprop(HelpAuth (hhelp := hhelp) reqmap ∗
      Help reqid (DFrac.own (1 : Qp)) st1) : iProp «Σ») ⊢
      iprop(|==> (HelpAuth (hhelp := hhelp) (PartialMap.insert reqmap reqid st2) ∗
        Help reqid (DFrac.own (1 : Qp)) st2)) := by
  unfold HelpAuth Help
  rw [← own_op (inferInstance : helpingGS.{g} «Σ»).help_name
    (helpAuthR reqmap) (helpFragR reqid (DFrac.own (1 : Qp)) st1)]
  have Hupd := own_update («Σ» := «Σ»)
    (inferInstance : helpingGS.{g} «Σ»).help_name
    (show
      helpAuthR reqmap • helpFragR reqid (DFrac.own (1 : Qp)) st1 ~~>₀
        helpAuthR (PartialMap.insert reqmap reqid st2) •
          helpFragR reqid (DFrac.own (1 : Qp)) st2 from by
      unfold helpAuthR helpFragR
      rw [show Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g}))
            (PartialMap.insert reqmap reqid st2) =
          PartialMap.insert
            (Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g})) reqmap)
            reqid (Agree.toAgree st2)
        from GMapHelpers.map_insert]
      apply Discrete.Update.prod
      · exact Discrete.Update.id
      · apply Discrete.Update.option
        exact ulift_update (GMapView.replace (F := Qp)
          (m := Iris.Std.PartialMap.map (Agree.toAgree (α := help_state.{g})) reqmap)
          (k := reqid) (v := Agree.toAgree st1) (v' := Agree.toAgree st2) Iris.Agree.toAgree_valid))
  rw [own_op (inferInstance : helpingGS.{g} «Σ»).help_name
    (helpAuthR (PartialMap.insert reqmap reqid st2))
    (helpFragR reqid (DFrac.own (1 : Qp)) st2)] at Hupd
  exact Hupd

@[rocq_alias HelpAuth_update]
theorem HelpAuth_update (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (st1 st2 : help_state.{g}) :
    ⊢@{iProp «Σ»} iprop(HelpAuth (hhelp := hhelp) reqmap -∗
      Help reqid (DFrac.own (1 : Qp)) st1 ==∗
      (HelpAuth (hhelp := hhelp) (PartialMap.insert reqmap reqid st2) ∗
       Help reqid (DFrac.own (1 : Qp)) st2)) := by
  iintro Hauth Hfrag
  iapply (HelpAuth_update_BI (hhelp := hhelp) reqmap reqid st1 st2)
  isplitl [Hauth]
  · iexact Hauth
  · iexact Hfrag

@[rocq_alias HelpAuth_claim]
theorem HelpAuth_claim (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (N : Option Namespace) (arg : SAny.t.{g}) :
    ⊢@{iProp «Σ»} iprop(HelpAuth (hhelp := hhelp) reqmap -∗
      HelpPend reqid N arg ==∗
      (HelpAuth (hhelp := hhelp)
          (PartialMap.insert reqmap reqid help_state.InProgress) ∗
        Help reqid (DFrac.own (1 : Qp)) help_state.InProgress)) := by
  exact HelpAuth_update (hhelp := hhelp) reqmap reqid
    (help_state.Pend N arg) help_state.InProgress

@[rocq_alias HelpAuth_publish]
theorem HelpAuth_publish (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (ret : SAny.t.{g}) :
    ⊢@{iProp «Σ»} iprop(HelpAuth (hhelp := hhelp) reqmap -∗
      Help reqid (DFrac.own (1 : Qp)) help_state.InProgress ==∗
      (HelpAuth (hhelp := hhelp)
          (PartialMap.insert reqmap reqid (help_state.Done ret)) ∗
        HelpDone reqid ret)) := by
  iintro Hauth Hfrag
  imod (HelpAuth_update (hhelp := hhelp) reqmap reqid
    help_state.InProgress (help_state.Done ret)) $$ Hauth Hfrag with
    ⟨Hauth, Hdone⟩
  imod (Help_persist (hhelp := hhelp) reqid (1 : Qp)
    (help_state.Done ret)) $$ Hdone with Hdone
  imodintro
  isplitl [Hauth]
  · iexact Hauth
  · iunfold HelpDone
    iexact Hdone

@[rocq_alias HelpAuth_observe_done]
theorem HelpAuth_observe_done (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (ret : SAny.t.{g}) :
    ⊢@{iProp «Σ»} iprop(HelpAuth (hhelp := hhelp) reqmap -∗
      HelpDone reqid ret -∗
      ⌜PartialMap.get? reqmap reqid = some (help_state.Done ret)⌝) := by
  exact HelpAuth_Help (hhelp := hhelp) reqmap reqid DFrac.discard
    (help_state.Done ret)

@[rocq_alias HelpRun]
def HelpRun (reqmap : GMap Nat help_state.{g}) : iProp «Σ» :=
  Iris.BI.bigSepM (fun reqid st =>
    match st with
    | help_state.InProgress =>
        Help (hhelp := hhelp) reqid (DFrac.own (1 : Qp)) help_state.InProgress
    | _ => (emp : iProp «Σ»)) reqmap

@[rocq_alias res_rel]
def res_rel (reqmap : GMap Nat help_state.{g}) (rt rs : GRAUR «Σ») : Prop :=
  ✓ rs ∧
    ((Own rs : iProp «Σ») ⊢
      iprop(|==> (Own rt ∗ HelpAuth (hhelp := hhelp) reqmap ∗
        HelpRun (hhelp := hhelp) reqmap)))

@[rocq_alias HelpRun_empty]
theorem HelpRun_empty :
    (HelpRun (hhelp := hhelp) (∅ : GMap Nat help_state.{g}) : iProp «Σ») ⊣⊢ emp := by
  unfold HelpRun
  exact Iris.BI.BigSepM.bigSepM_empty

@[rocq_alias HelpRun_lookup_acc]
theorem HelpRun_lookup_acc (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (st : help_state.{g})
    (Hlookup : PartialMap.get? reqmap reqid = some st) :
    ⊢@{iProp «Σ»} iprop(HelpRun (hhelp := hhelp) reqmap -∗
      ((match st with
        | help_state.InProgress =>
            Help reqid (DFrac.own (1 : Qp)) help_state.InProgress
        | _ => (emp : iProp «Σ»)) ∗
       ((match st with
         | help_state.InProgress =>
             Help reqid (DFrac.own (1 : Qp)) help_state.InProgress
         | _ => (emp : iProp «Σ»)) -∗ HelpRun reqmap))) := by
  cases st <;> simp only
  all_goals
    unfold HelpRun
    exact wand_intro_left (sep_emp.1.trans
      (Iris.BI.BigSepM.bigSepM_lookup_acc
      (i := reqid)
      (Φ := fun reqid st =>
        match st with
        | help_state.InProgress =>
            Help (hhelp := hhelp) reqid (DFrac.own (1 : Qp))
              help_state.InProgress
        | _ => (emp : iProp «Σ»)) Hlookup).1)

@[rocq_alias HelpRun_lookup_in_progress]
theorem HelpRun_lookup_in_progress (reqmap : GMap Nat help_state.{g})
    (reqid : Nat)
    (Hlookup : PartialMap.get? reqmap reqid = some help_state.InProgress) :
    ⊢@{iProp «Σ»} iprop(HelpRun (hhelp := hhelp) reqmap -∗
      (Help reqid (DFrac.own (1 : Qp)) help_state.InProgress ∗
       (Help reqid (DFrac.own (1 : Qp)) help_state.InProgress -∗
        HelpRun reqmap))) := by
  exact HelpRun_lookup_acc (hhelp := hhelp) reqmap reqid help_state.InProgress Hlookup

@[rocq_alias HelpRun_delete]
theorem HelpRun_delete (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (st : help_state.{g})
    (Hlookup : PartialMap.get? reqmap reqid = some st) :
    (HelpRun (hhelp := hhelp) reqmap : iProp «Σ») ⊣⊢
      iprop((match st with
        | help_state.InProgress =>
            Help reqid (DFrac.own (1 : Qp)) help_state.InProgress
        | _ => (emp : iProp «Σ»)) ∗
        HelpRun (PartialMap.delete reqmap reqid)) := by
  cases st with
  | Pend N arg =>
      unfold HelpRun
      exact Iris.BI.BigSepM.bigSepM_delete
        (M := GMap Nat) (i := reqid) (x := help_state.Pend N arg) Hlookup
  | InProgress =>
      unfold HelpRun
      exact Iris.BI.BigSepM.bigSepM_delete
        (M := GMap Nat) (i := reqid) (x := help_state.InProgress) Hlookup
  | Done ret =>
      unfold HelpRun
      exact Iris.BI.BigSepM.bigSepM_delete
        (M := GMap Nat) (i := reqid) (x := help_state.Done ret) Hlookup

@[rocq_alias HelpRun_insert]
theorem HelpRun_insert (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (st : help_state.{g}) :
    (HelpRun (hhelp := hhelp) (PartialMap.insert reqmap reqid st) : iProp «Σ») ⊣⊢
      iprop((match st with
        | help_state.InProgress =>
            Help reqid (DFrac.own (1 : Qp)) help_state.InProgress
        | _ => (emp : iProp «Σ»)) ∗
        HelpRun (PartialMap.delete reqmap reqid)) := by
  cases st with
  | Pend N arg =>
      unfold HelpRun
      exact Iris.BI.BigSepM.bigSepM_insert_delete
        (M := GMap Nat) (m := reqmap) (i := reqid) (x := help_state.Pend N arg)
  | InProgress =>
      unfold HelpRun
      exact Iris.BI.BigSepM.bigSepM_insert_delete
        (M := GMap Nat) (m := reqmap) (i := reqid) (x := help_state.InProgress)
  | Done ret =>
      unfold HelpRun
      exact Iris.BI.BigSepM.bigSepM_insert_delete
        (M := GMap Nat) (m := reqmap) (i := reqid) (x := help_state.Done ret)

@[rocq_alias res_rel_init]
theorem res_rel_init (rt rs : GRAUR «Σ»)
    (Hvalid : ✓ rs)
    (Hinit : (Own rs : iProp «Σ») ⊢
      iprop(|==> (Own rt ∗ help_erasure_init_cond (hhelp := hhelp)))) :
    res_rel (hhelp := hhelp) ∅ rt rs := by
  constructor
  · exact Hvalid
  · iintro Hrs
    imod Hinit $$ Hrs with ⟨Hrt, Hauth⟩
    imodintro
    isplitl [Hrt]
    · iexact Hrt
    · isplitl [Hauth]
      · iunfold help_erasure_init_cond at Hauth
        iexact Hauth
      · iapply (HelpRun_empty (hhelp := hhelp)).2
        iemp_intro

@[rocq_alias HelpRun_claim]
theorem HelpRun_claim (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (N : Option Namespace) (arg : SAny.t.{g}) :
    ⊢@{iProp «Σ»} iprop(HelpAuth (hhelp := hhelp) reqmap -∗
      HelpRun reqmap -∗ HelpPend reqid N arg ==∗
      (HelpAuth (hhelp := hhelp)
          (PartialMap.insert reqmap reqid help_state.InProgress) ∗
       HelpRun (PartialMap.insert reqmap reqid help_state.InProgress))) := by
  iintro Hauth Hrun Hpend
  iunfold HelpPend at Hpend
  ihave %Hlookup := HelpAuth_Help (hhelp := hhelp) reqmap reqid
    (DFrac.own (1 : Qp)) (help_state.Pend N arg) $$ Hauth Hpend
  ihave HrunParts := (HelpRun_delete (hhelp := hhelp) reqmap reqid
    (help_state.Pend N arg) Hlookup).1 $$ Hrun
  icases HrunParts with ⟨_, Hrun⟩
  ihave Hclaim := (HelpAuth_claim (hhelp := hhelp) reqmap reqid N arg) $$ Hauth
  iunfold HelpPend at Hclaim
  imod Hclaim $$ Hpend with ⟨Hauth, Htoken⟩
  imodintro
  isplitl [Hauth]
  · iexact Hauth
  · iapply (HelpRun_insert (hhelp := hhelp) reqmap reqid help_state.InProgress).2
    isplitl [Htoken]
    · iexact Htoken
    · iexact Hrun

@[rocq_alias HelpRun_publish]
theorem HelpRun_publish (reqmap : GMap Nat help_state.{g})
    (reqid : Nat) (ret : SAny.t.{g})
    (Hlookup : PartialMap.get? reqmap reqid = some help_state.InProgress) :
    ⊢@{iProp «Σ»} iprop(HelpAuth (hhelp := hhelp) reqmap -∗
      HelpRun reqmap ==∗
      (HelpAuth (hhelp := hhelp)
          (PartialMap.insert reqmap reqid (help_state.Done ret)) ∗
       HelpRun (PartialMap.insert reqmap reqid (help_state.Done ret)) ∗
       HelpDone reqid ret)) := by
  iintro Hauth Hrun
  ihave HrunParts := (HelpRun_delete (hhelp := hhelp) reqmap reqid
    help_state.InProgress Hlookup).1 $$ Hrun
  icases HrunParts with ⟨Htoken, Hrun⟩
  imod (HelpAuth_publish (hhelp := hhelp) reqmap reqid ret) $$
    Hauth Htoken with ⟨Hauth, Hdone⟩
  imodintro
  isplitl [Hauth]
  · iexact Hauth
  · isplitl [Hrun]
    · iapply (HelpRun_insert (hhelp := hhelp) reqmap reqid
        (help_state.Done ret)).2
      isplitl []
      · iemp_intro
      · iexact Hrun
    · iexact Hdone

@[rocq_alias res_rel_issue]
theorem res_rel_issue (reqmap : GMap Nat help_state.{g})
    (rt rs : GRAUR «Σ») (reqid : Nat) (N : Option Namespace)
    (arg : SAny.t.{g})
    (Hfresh : PartialMap.get? reqmap reqid = none)
    (Hres_rel : res_rel (hhelp := hhelp) reqmap rt rs) :
    ∃ rt2 : GRAUR «Σ», ✓ rt2 ∧
      ((Own rt2 : iProp «Σ») ⊢
        iprop(|==> (HelpPend reqid N arg ∗ Own rt))) ∧
      res_rel (hhelp := hhelp)
        (PartialMap.insert reqmap reqid (help_state.Pend N arg)) rt2 rs := by
  rcases Hres_rel with ⟨Hvalid, Hrel⟩
  have Hissue :
      (Own rs : iProp «Σ») ⊢
        iprop(|==> ((HelpPend reqid N arg ∗ Own rt) ∗
          (HelpAuth (hhelp := hhelp)
              (PartialMap.insert reqmap reqid (help_state.Pend N arg)) ∗
            HelpRun (hhelp := hhelp)
              (PartialMap.insert reqmap reqid (help_state.Pend N arg))))) := by
    iintro Hrs
    imod Hrel $$ Hrs with ⟨Hrt, Hauth, Hrun⟩
    imod (HelpAuth_issue (hhelp := hhelp) reqmap reqid N arg Hfresh) $$
      Hauth with ⟨Hauth, Hpend⟩
    imodintro
    isplitl [Hpend Hrt]
    · isplitl [Hpend]
      · iexact Hpend
      · iexact Hrt
    · isplitl [Hauth]
      · iexact Hauth
      · iapply (HelpRun_insert (hhelp := hhelp) reqmap reqid
          (help_state.Pend N arg)).2
        simp only
        have Hdelete : PartialMap.delete reqmap reqid = reqmap := by
          exact Iris.Std.ExtensionalPartialMap.equiv_iff_eq.mp
            (Iris.Std.delete_notin Hfresh)
        rw [Hdelete]
        isplitl []
        · iemp_intro
        · iexact Hrun
  rcases Own_bupd_split Hissue Hvalid with
    ⟨rt2, rhidden, Hsplit, Hpublic, Hhidden, Hsplit_valid⟩
  refine ⟨rt2, Discrete.CMRA.valid_op_left Hsplit_valid, ?_, ?_⟩
  · iintro Hrt2
    ihave Hpublic' := Hpublic $$ Hrt2
    imodintro
    iexact Hpublic'
  · constructor
    · exact Hvalid
    · iintro Hrs
      imod Hsplit $$ Hrs with ⟨Hrt2, Hrhidden⟩
      ihave Hhidden' := Hhidden $$ Hrhidden
      icases Hhidden' with ⟨Hauth, Hrun⟩
      imodintro
      isplitl [Hrt2]
      · iexact Hrt2
      · isplitl [Hauth]
        · iexact Hauth
        · iexact Hrun

@[rocq_alias res_rel_claim]
theorem res_rel_claim (reqmap : GMap Nat help_state.{g})
    (rt rs : GRAUR «Σ») (reqid : Nat) (N : Option Namespace)
    (arg : SAny.t.{g}) (rt2 : GRAUR «Σ»)
    (Hres_rel : res_rel (hhelp := hhelp) reqmap rt rs)
    (Hclaim : (Own rt : iProp «Σ») ⊢
      iprop(|==> (HelpPend reqid N arg ∗ Own rt2))) :
    PartialMap.get? reqmap reqid = some (help_state.Pend N arg) ∧
      res_rel (hhelp := hhelp)
        (PartialMap.insert reqmap reqid help_state.InProgress) rt2 rs := by
  rcases Hres_rel with ⟨Hvalid, Hrel⟩
  have Hlookup :
      PartialMap.get? reqmap reqid = some (help_state.Pend N arg) := by
    apply Own_bupd_pure_soundness (a := rs) Hvalid
    iintro Hrs
    imod Hrel $$ Hrs with ⟨Hrt, Hauth, Hrun⟩
    imod Hclaim $$ Hrt with ⟨Hpend, Hrt2⟩
    iunfold HelpPend at Hpend
    ihave %Hlookup' := (HelpAuth_Help (hhelp := hhelp) reqmap reqid
      (DFrac.own (1 : Qp)) (help_state.Pend N arg)) $$ Hauth Hpend
    imodintro
    ipure_intro
    exact Hlookup'
  refine ⟨Hlookup, Hvalid, ?_⟩
  iintro Hrs
  imod Hrel $$ Hrs with ⟨Hrt, Hauth, Hrun⟩
  imod Hclaim $$ Hrt with ⟨Hpend, Hrt2⟩
  imod (HelpRun_claim (hhelp := hhelp) reqmap reqid N arg) $$
    Hauth Hrun Hpend with ⟨Hauth, Hrun⟩
  imodintro
  isplitl [Hrt2]
  · iexact Hrt2
  · isplitl [Hauth]
    · iexact Hauth
    · iexact Hrun

@[rocq_alias res_rel_publish]
theorem res_rel_publish (reqmap : GMap Nat help_state.{g})
    (rt rs : GRAUR «Σ») (reqid : Nat) (ret : SAny.t.{g})
    (Hlookup : PartialMap.get? reqmap reqid = some help_state.InProgress)
    (Hres_rel : res_rel (hhelp := hhelp) reqmap rt rs) :
    ∃ rt2 : GRAUR «Σ», ✓ rt2 ∧
      ((Own rt2 : iProp «Σ») ⊢
        iprop(|==> (HelpDone reqid ret ∗ Own rt))) ∧
      res_rel (hhelp := hhelp)
        (PartialMap.insert reqmap reqid (help_state.Done ret)) rt2 rs := by
  rcases Hres_rel with ⟨Hvalid, Hrel⟩
  have Hpublish :
      (Own rs : iProp «Σ») ⊢
        iprop(|==> ((HelpDone reqid ret ∗ Own rt) ∗
          (HelpAuth (hhelp := hhelp)
              (PartialMap.insert reqmap reqid (help_state.Done ret)) ∗
            HelpRun (hhelp := hhelp)
              (PartialMap.insert reqmap reqid (help_state.Done ret))))) := by
    iintro Hrs
    imod Hrel $$ Hrs with ⟨Hrt, Hauth, Hrun⟩
    imod (HelpRun_publish (hhelp := hhelp) reqmap reqid ret Hlookup) $$
      Hauth Hrun with ⟨Hauth, Hrun, Hdone⟩
    imodintro
    isplitl [Hdone Hrt]
    · isplitl [Hdone]
      · iexact Hdone
      · iexact Hrt
    · isplitl [Hauth]
      · iexact Hauth
      · iexact Hrun
  rcases Own_bupd_split Hpublish Hvalid with
    ⟨rt2, rhidden, Hsplit, Hpublic, Hhidden, Hsplit_valid⟩
  refine ⟨rt2, Discrete.CMRA.valid_op_left Hsplit_valid, ?_, ?_⟩
  · iintro Hrt2
    ihave Hpublic' := Hpublic $$ Hrt2
    imodintro
    iexact Hpublic'
  · constructor
    · exact Hvalid
    · iintro Hrs
      imod Hsplit $$ Hrs with ⟨Hrt2, Hrhidden⟩
      ihave Hhidden' := Hhidden $$ Hrhidden
      icases Hhidden' with ⟨Hauth, Hrun⟩
      imodintro
      isplitl [Hrt2]
      · iexact Hrt2
      · isplitl [Hauth]
        · iexact Hauth
        · iexact Hrun

@[rocq_alias res_rel_observe]
theorem res_rel_observe (reqmap : GMap Nat help_state.{g})
    (rt rs : GRAUR «Σ») (reqid : Nat) (ret : SAny.t.{g})
    (rt2 : GRAUR «Σ»)
    (Hres_rel : res_rel (hhelp := hhelp) reqmap rt rs)
    (Hobserve : (Own rt : iProp «Σ») ⊢
      iprop(|==> (HelpDone reqid ret ∗ Own rt2))) :
    PartialMap.get? reqmap reqid = some (help_state.Done ret) ∧
      res_rel (hhelp := hhelp) reqmap rt2 rs := by
  rcases Hres_rel with ⟨Hvalid, Hrel⟩
  have Hlookup :
      PartialMap.get? reqmap reqid = some (help_state.Done ret) := by
    apply Own_bupd_pure_soundness (a := rs) Hvalid
    iintro Hrs
    imod Hrel $$ Hrs with ⟨Hrt, Hauth, Hrun⟩
    imod Hobserve $$ Hrt with ⟨Hdone, Hrt2⟩
    ihave %Hlookup' := (HelpAuth_observe_done (hhelp := hhelp)
      reqmap reqid ret) $$ Hauth Hdone
    imodintro
    ipure_intro
    exact Hlookup'
  refine ⟨Hlookup, Hvalid, ?_⟩
  iintro Hrs
  imod Hrel $$ Hrs with ⟨Hrt, Hauth, Hrun⟩
  imod Hobserve $$ Hrt with ⟨Hdone, Hrt2⟩
  imodintro
  isplitl [Hrt2]
  · iexact Hrt2
  · isplitl [Hauth]
    · iexact Hauth
    · iexact Hrun

end HelpingResources

export HelpingResources
  (HelpAuth help_erasure_init_cond HelpAuth_Help HelpAuth_issue HelpAuth_update
   HelpAuth_claim HelpAuth_publish HelpAuth_observe_done HelpRun res_rel
   HelpRun_empty HelpRun_lookup_acc HelpRun_lookup_in_progress HelpRun_delete
   HelpRun_insert res_rel_init HelpRun_claim HelpRun_publish res_rel_issue
   res_rel_claim res_rel_publish res_rel_observe)

end
end CRIS
