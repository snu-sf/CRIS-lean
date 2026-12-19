/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffAux
public import CRIS.Library.Helping.HelpingOnOffResource
public import Std.Data.ExtTreeMap.Lemmas
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping thread roles -/

namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped CRIS
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace HelpingOnOff

universe g

variable {«Σ» : GRA.{g+2}}

@[rocq_alias HelpingOnOff.help_payload]
abbrev help_payload : Type (g+1) := Nat × SAny.t.{g} × Option Namespace

@[rocq_alias HelpingOnOff.client_roles]
abbrev client_roles : Type (g+1) := Option help_payload.{g} × Option help_payload.{g}

@[rocq_alias HelpingOnOff.owner_phase]
inductive owner_phase
  | OwnerActive
  | OwnerPrehelp
  | OwnerPrehelpResume

attribute [rocq_alias HelpingOnOff.OwnerActive] owner_phase.OwnerActive
attribute [rocq_alias HelpingOnOff.OwnerPrehelp] owner_phase.OwnerPrehelp
attribute [rocq_alias HelpingOnOff.OwnerPrehelpResume] owner_phase.OwnerPrehelpResume

@[rocq_alias HelpingOnOff.thread_role]
inductive thread_role : Type (g+1)
  | ThreadOwner (phase : owner_phase) (owner : Nat × help_state.{g} × client_roles.{g})
  | ThreadHelper (helper : Nat × (SAny.t.{g} × Option Namespace))

attribute [rocq_alias HelpingOnOff.ThreadOwner] thread_role.ThreadOwner
attribute [rocq_alias HelpingOnOff.ThreadHelper] thread_role.ThreadHelper

open owner_phase thread_role

abbrev HelpThreadTag : Type (g+1) := Option thread_role.{g}

@[rocq_alias HelpingOnOff.thread_role_wf]
def thread_role_wf (current : Nat) (ths : thpool.{g}) (i : Nat) :
    HelpThreadTag.{g} → Prop
  | some (ThreadOwner OwnerPrehelp _) => i = current ∧ True
  | some (ThreadOwner _ (_, help_state.Pend _ _, _))
  | some (ThreadOwner _ (_, help_state.InProgress, (some _, _))) =>
      ∃ (mtid_i : Nat) (ro_i : Option SAny.t.{g}), ths[mtid_i]? = some (i, ro_i)
  | _ => True

abbrev helpTagActive := @thread_role_wf.{g}

abbrev HelpThreadPair : Type (g+3) :=
  (Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} ×
      Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}) × HelpThreadTag.{g}

theorem helpThreadPair_map_set_src (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (stid : Nat)
    (src tgt : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tag : HelpThreadTag.{g}) :
    (tl.set stid ((src, tgt), tag)).map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)) =
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»))).set stid src := by
  apply List.ext_getElem?
  intro i
  simp [List.getElem?_map, List.getElem?_set]

theorem helpThreadPair_map_set_tgt (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (stid : Nat)
    (src tgt : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1})
    (tag : HelpThreadTag.{g}) :
    (tl.set stid ((src, tgt), tag)).map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)) =
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»))).set stid tgt := by
  apply List.ext_getElem?
  intro i
  simp [List.getElem?_map, List.getElem?_set]

theorem list_set_eq_self_of_getElem?_eq_some {A : Type u}
    (l : List A) (i : Nat) (x : A) (h : l[i]? = some x) :
    l.set i x = l := by
  induction l generalizing i with
  | nil =>
      cases i <;> simp at h
  | cons y ys IH =>
      cases i with
      | zero =>
          simp at h
          cases h
          simp [List.set]
      | succ i =>
          simp [List.set]
          exact IH i (by simpa using h)

theorem list_set_comm_of_ne {A : Type u} (l : List A)
    {i j : Nat} (a b : A) (h : i ≠ j) :
    (l.set i a).set j b = (l.set j b).set i a := by
  apply List.ext_getElem?
  intro k
  by_cases hk_i : k = i
  · subst k
    have hji : j ≠ i := fun h' => h h'.symm
    simp [List.getElem?_set, hji]
  · by_cases hk_j : k = j
    · subst k
      simp [List.getElem?_set, h]
    · have hki : i ≠ k := fun h' => hk_i h'.symm
      have hkj : j ≠ k := fun h' => hk_j h'.symm
      simp [hki, hkj]

theorem list_set_left_overwritten_of_ne {A : Type u} (l : List A)
    {i j : Nat} (a b c : A) (h : i ≠ j) :
    ((l.set i a).set j b).set i c = (l.set j b).set i c := by
  rw [list_set_comm_of_ne (l := l) (i := i) (j := j) a b h]
  rw [List.set_set]

end HelpingOnOff

end
end CRIS
