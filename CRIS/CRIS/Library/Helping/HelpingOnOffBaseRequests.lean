/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffBaseRoles
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping protocol and request map

Lean port of `library/helping/HelpingOnOffBase.v`.
-/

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

open owner_phase thread_role

@[rocq_alias HelpingOnOff.thread_role_wf_switch]
theorem thread_role_wf_switch (current current' : Nat) (ths : thpool.{g}) (i : Nat)
    (role : HelpThreadTag.{g}) :
    i ≠ current → thread_role_wf current ths i role → thread_role_wf current' ths i role := by
  intro hne hwf
  rcases role with _ | (⟨phase, rid, st, incoming, outgoing⟩ | _)
  · exact hwf
  · cases phase <;> cases st <;> cases incoming <;> first | exact hwf | exact False.elim (hne hwf.1)
  · exact hwf

private theorem thread_role_wf_mono (current : Nat) (ths ths' : thpool.{g}) (i : Nat)
    (role : HelpThreadTag.{g})
    (h : ∀ (mtid : Nat) ro, ths[mtid]? = some (i, ro) → ∃ ro', ths'[mtid]? = some (i, ro')) :
    thread_role_wf current ths i role → thread_role_wf current ths' i role := by
  intro hwf
  rcases role with _ | (⟨phase, rid, st, incoming, outgoing⟩ | _)
  · exact hwf
  · cases phase <;> cases st <;> cases incoming <;> try exact hwf
    all_goals
      obtain ⟨j, ro, hj⟩ := hwf
      exact ⟨j, h j ro hj⟩
  · exact hwf

@[rocq_alias HelpingOnOff.thread_role_wf_app]
theorem thread_role_wf_app (current : Nat) (ths ths' : thpool.{g}) (i : Nat)
    (role : HelpThreadTag.{g}) :
    thread_role_wf current ths i role → thread_role_wf current (ths ++ ths') i role :=
  thread_role_wf_mono _ _ _ _ _ fun _ ro hj => ⟨ro, Iris.Std.List.lookup_app_l_Some hj⟩

@[rocq_alias HelpingOnOff.thread_role_wf_update_result]
theorem thread_role_wf_update_result (current : Nat) (ths : thpool.{g}) (i : Nat)
    (role : HelpThreadTag.{g}) (mtid st : Nat) (ro ro' : Option SAny.t.{g}) :
    ths[mtid]? = some (st, ro) → thread_role_wf current ths i role →
    thread_role_wf current (ths.set mtid (st, ro')) i role := by
  intro hentry
  apply thread_role_wf_mono
  intro j v hj
  by_cases he : mtid = j
  · subst j
    rw [hentry] at hj
    cases hj
    exact ⟨ro', List.getElem?_set_self (List.getElem?_eq_some_iff.mp hentry).choose⟩
  · exact ⟨v, by rw [List.getElem?_set_ne he, hj]⟩

@[rocq_alias HelpingOnOff.thread_role_wf_owner_prehelp_nonpending]
theorem thread_role_wf_owner_prehelp_nonpending (current : Nat) (ths : thpool.{g})
    (i rid : Nat) (st : help_state.{g}) (roles : client_roles.{g}) :
    thread_role_wf current ths i (some (ThreadOwner OwnerPrehelp (rid, st, roles))) →
    (∀ arg, st ≠ help_state.Pend none arg) → i = current ∧ True := fun h _ => h

@[rocq_alias HelpingOnOff.thread_role_wf_owner_resume_to_prehelp]
theorem thread_role_wf_owner_resume_to_prehelp (current : Nat) (ths : thpool.{g})
    (i rid : Nat) (st : help_state.{g}) (roles : client_roles.{g}) :
    thread_role_wf current ths i (some (ThreadOwner OwnerPrehelpResume (rid, st, roles))) →
    (∀ arg, st ≠ help_state.Pend none arg) → i = current →
    thread_role_wf current ths i (some (ThreadOwner OwnerPrehelp (rid, st, roles))) :=
  fun _ _ h => ⟨h, trivial⟩

@[rocq_alias HelpingOnOff.thread_role_wf_owner_prehelp_not_pend]
theorem thread_role_wf_owner_prehelp_not_pend (current : Nat) (ths : thpool.{g})
    (i rid : Nat) (st : help_state.{g}) (roles : client_roles.{g}) :
    thread_role_wf current ths i (some (ThreadOwner OwnerPrehelp (rid, st, roles))) →
    (∀ arg, st ≠ help_state.Pend none arg) → ∀ arg, st ≠ help_state.Pend none arg :=
  fun _ h => h

@[rocq_alias HelpingOnOff.thread_role_wf_owner_done_nonprehelp]
theorem thread_role_wf_owner_done_nonprehelp (current : Nat) (ths : thpool.{g}) (i : Nat)
    (phase : owner_phase) (rid : Nat) (ret : SAny.t.{g}) (outgoing : Option help_payload.{g}) :
    phase ≠ OwnerPrehelp →
    thread_role_wf current ths i (some (ThreadOwner phase (rid, .Done ret, (none, outgoing)))) := by
  intro h
  cases phase <;> trivial

abbrev HelpTrees («Σ» : GRA.{g+2}) := lmodThread.{g+1} «Σ» × lmodThread.{g+1} «Σ»
abbrev HelpThreads («Σ» : GRA.{g+2}) := List (HelpThreadPair.{g} («Σ» := «Σ»))
abbrev HelpOwner := Nat × help_state.{g} × client_roles.{g}
abbrev HelpArg := SAny.t.{g} × Option Namespace

@[rocq_alias HelpingOnOff.role_owner]
def role_owner : HelpThreadTag.{g} → Option HelpOwner.{g}
  | some (ThreadOwner _ owner) => some owner
  | _ => none

@[rocq_alias HelpingOnOff.role_helper]
def role_helper : HelpThreadTag.{g} → Option (Nat × HelpArg.{g})
  | some (ThreadHelper helper) => some helper
  | some (ThreadOwner _ (_, _, (_, some (rid, arg, N)))) => some (rid, (arg, N))
  | _ => none

@[rocq_alias HelpingOnOff.owner_at]
def owner_at (tl : HelpThreads «Σ») (stid : Nat) : Option HelpOwner.{g} :=
  (tl.map Prod.snd)[stid]?.bind role_owner

@[rocq_alias HelpingOnOff.helper_at]
def helper_at (tl : HelpThreads «Σ») (stid : Nat) : Option (Nat × HelpArg.{g}) :=
  (tl.map Prod.snd)[stid]?.bind role_helper

@[rocq_alias HelpingOnOff.owner_at_Some_inv]
theorem owner_at_Some_inv (tl : HelpThreads «Σ») (stid : Nat) (owner : HelpOwner.{g}) :
    owner_at tl stid = some owner →
    ∃ es phase, tl[stid]? = some (es, some (ThreadOwner phase owner)) := by
  unfold owner_at
  rw [List.getElem?_map]
  cases h : tl[stid]? with
  | none => simp
  | some e =>
    rcases e with ⟨es, _ | (⟨phase, owner'⟩ | _)⟩
    · simp [role_owner]
    · simp [role_owner]
    · simp [role_owner]

@[rocq_alias HelpingOnOff.owner_at_lookup]
theorem owner_at_lookup (tl : HelpThreads «Σ») (stid : Nat) (es : HelpTrees «Σ»)
    (role : HelpThreadTag.{g}) :
    tl[stid]? = some (es, role) → owner_at tl stid = role_owner role := by
  intro h
  simp [owner_at, h]

@[rocq_alias HelpingOnOff.owner_at_insert_eq]
theorem owner_at_insert_eq (tl : HelpThreads «Σ») (stid : Nat) (es : HelpTrees «Σ»)
    (role : HelpThreadTag.{g}) :
    stid < tl.length → owner_at (tl.set stid (es, role)) stid = role_owner role :=
  fun h => owner_at_lookup _ _ _ _ (List.getElem?_set_self h)

@[rocq_alias HelpingOnOff.owner_at_insert_ne]
theorem owner_at_insert_ne (tl : HelpThreads «Σ») (i j : Nat) (es : HelpTrees «Σ»)
    (role : HelpThreadTag.{g}) :
    i ≠ j → owner_at (tl.set i (es, role)) j = owner_at tl j := by
  intro hne
  rw [owner_at, List.getElem?_map, List.getElem?_set_ne hne, owner_at, List.getElem?_map]

@[rocq_alias HelpingOnOff.owner_at_append_none]
theorem owner_at_append_none (tl : HelpThreads «Σ») (es : HelpTrees «Σ») (stid : Nat) :
    owner_at (tl ++ [(es, none)]) stid = owner_at tl stid := by
  unfold owner_at
  rw [List.getElem?_map, List.getElem?_map]
  by_cases h : stid < tl.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h), List.getElem?_eq_none (Nat.le_of_not_gt h)]
    cases stid - tl.length <;> rfl

@[rocq_alias HelpingOnOff.owner_at_fmap_snd]
theorem owner_at_fmap_snd (tl tl' : HelpThreads «Σ») (stid : Nat) :
    tl.map Prod.snd = tl'.map Prod.snd → owner_at tl stid = owner_at tl' stid := by
  intro h
  rw [owner_at, owner_at, h]

@[rocq_alias HelpingOnOff.helper_at_lookup]
theorem helper_at_lookup (tl : HelpThreads «Σ») (stid : Nat) (es : HelpTrees «Σ»)
    (role : HelpThreadTag.{g}) :
    tl[stid]? = some (es, role) → helper_at tl stid = role_helper role := by
  intro h
  simp [helper_at, h]

@[rocq_alias HelpingOnOff.helper_at_insert_eq]
theorem helper_at_insert_eq (tl : HelpThreads «Σ») (stid : Nat) (es : HelpTrees «Σ»)
    (role : HelpThreadTag.{g}) :
    stid < tl.length → helper_at (tl.set stid (es, role)) stid = role_helper role :=
  fun h => helper_at_lookup _ _ _ _ (List.getElem?_set_self h)

@[rocq_alias HelpingOnOff.helper_at_insert_ne]
theorem helper_at_insert_ne (tl : HelpThreads «Σ») (i j : Nat) (es : HelpTrees «Σ»)
    (role : HelpThreadTag.{g}) :
    i ≠ j → helper_at (tl.set i (es, role)) j = helper_at tl j := by
  intro hne
  rw [helper_at, List.getElem?_map, List.getElem?_set_ne hne, helper_at, List.getElem?_map]

@[rocq_alias HelpingOnOff.helper_at_append_none]
theorem helper_at_append_none (tl : HelpThreads «Σ») (es : HelpTrees «Σ») (stid : Nat) :
    helper_at (tl ++ [(es, none)]) stid = helper_at tl stid := by
  unfold helper_at
  rw [List.getElem?_map, List.getElem?_map]
  by_cases h : stid < tl.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h), List.getElem?_eq_none (Nat.le_of_not_gt h)]
    cases stid - tl.length <;> rfl

@[rocq_alias HelpingOnOff.helper_at_fmap_snd]
theorem helper_at_fmap_snd (tl tl' : HelpThreads «Σ») (stid : Nat) :
    tl.map Prod.snd = tl'.map Prod.snd → helper_at tl stid = helper_at tl' stid := by
  intro h
  rw [helper_at, helper_at, h]

@[rocq_alias HelpingOnOff.requests]
def requests (tl : HelpThreads «Σ») : List Nat :=
  tl.foldr (fun item acc =>
    match item.2 with
    | some (ThreadOwner _ (req, _, _)) => req :: acc
    | _ => acc) []

abbrev helper_matches (tl : HelpThreads «Σ») (f : Nat → Option Nat) :=
  ∀ (stid stid2 reqid : Nat) (arg : HelpArg.{g}), f stid = some stid2 →
    helper_at tl stid = some (reqid, arg) →
    ∃ outgoing, owner_at tl stid2 = some (reqid, help_state.InProgress,
      (some (reqid, arg.1, arg.2), outgoing))

abbrev helper_domain (tl : HelpThreads «Σ») (f : Nat → Option Nat) :=
  ∀ stid, (∃ stid2, f stid = some stid2) ↔ (∃ arg, helper_at tl stid = some arg)

abbrev helper_inj (f : Nat → Option Nat) :=
  ∀ ⦃x y⦄, (∃ z, f x = some z ∧ f y = some z) → x = y

@[rocq_alias HelpingOnOff.reqmap_rel]
def reqmap_rel (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g}) : Prop :=
  (requests tl).Nodup ∧
  (∃ f : Nat → Option Nat, helper_inj f ∧ helper_domain tl f ∧ helper_matches tl f) ∧
  (∀ stid rid st roles, owner_at tl stid = some (rid, st, roles) →
    PartialMap.get? reqmap rid = some st) ∧
  (∀ rid N arg, PartialMap.get? reqmap rid = some (help_state.Pend N arg) →
    ∃ stid incoming outgoing,
      owner_at tl stid = some (rid, help_state.Pend N arg, (incoming, outgoing)))

theorem reqmap_rel_of_map_equiv (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap0 reqmap1 : GMap Nat help_state.{g}) :
    reqmap1 ≡ₘ reqmap0 →
    reqmap_rel tl reqmap0 →
    reqmap_rel tl reqmap1 := by
  intro Heq Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  refine ⟨Hnodup, Hfrel, ?_, ?_⟩
  · intro stid rid st no Hstid
    rw [Heq rid]
    exact Hlookup stid rid st no Hstid
  · intro rid N arg Hreq
    rw [Heq rid] at Hreq
    exact Hpend rid N arg Hreq

@[rocq_alias HelpingOnOff.requests_app]
theorem requests_app (l1 l2 : HelpThreads «Σ») :
    requests (l1 ++ l2) = requests l1 ++ requests l2 := by
  induction l1 with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨es, _ | (⟨p, rid, st, rs⟩ | _)⟩ <;>
      simp [requests] at ih ⊢ <;> rw [ih]

private theorem requests_as_filterMap (tl : HelpThreads «Σ») :
    requests tl = (tl.map Prod.snd).filterMap (fun r => (role_owner r).map Prod.fst) := by
  induction tl with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨es, _ | (⟨p, rid, st, rs⟩ | _)⟩ <;>
      simp [requests, role_owner] at ih ⊢ <;> rw [ih]

@[rocq_alias HelpingOnOff.requests_fmap_snd]
theorem requests_fmap_snd (tl tl' : HelpThreads «Σ») :
    tl.map Prod.snd = tl'.map Prod.snd → requests tl = requests tl' := by
  intro h
  rw [requests_as_filterMap, requests_as_filterMap, h]

@[rocq_alias HelpingOnOff.requests_in]
theorem requests_in (rid : Nat) (l : HelpThreads «Σ») :
    rid ∈ requests l →
    ∃ stid : Nat, ∃ phase st roles,
      (l.map Prod.snd)[stid]? = some (some (ThreadOwner phase (rid, st, roles))) := by
  rw [requests_as_filterMap]
  intro h
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  rcases r with _ | (⟨p, r, s, rs⟩ | _) <;> simp [role_owner] at he
  subst r
  exact ⟨i, p, s, rs, hi⟩

private theorem owner_at_mem (tl : HelpThreads «Σ») (i rid : Nat) (st : help_state.{g})
    (roles : client_roles.{g}) (h : owner_at tl i = some (rid, st, roles)) :
    rid ∈ requests tl := by
  obtain ⟨es, p, he⟩ := owner_at_Some_inv _ _ _ h
  rw [requests_as_filterMap]
  apply List.mem_filterMap.mpr
  refine ⟨some (ThreadOwner p (rid, st, roles)), List.mem_iff_getElem?.mpr ⟨i, ?_⟩, rfl⟩
  simp [he]

private theorem requests_set_equiv (tl : HelpThreads «Σ») (i : Nat)
    (es es' : HelpTrees «Σ») (r r' : HelpThreadTag.{g}) (h : tl[i]? = some (es, r))
    (he : (role_owner r).map Prod.fst = (role_owner r').map Prod.fst) :
    requests (tl.set i (es', r')) = requests tl := by
  induction tl generalizing i with
  | nil => simp at h
  | cons e tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst e
      rw [requests_as_filterMap, requests_as_filterMap]
      simp only [List.set_cons_zero, List.map_cons, List.filterMap_cons, he]
    | succ i =>
      have ht := ih i h
      rcases e with ⟨es0, _ | (⟨p, rid, st, rs⟩ | _)⟩ <;>
        simp [requests] at ht ⊢ <;> rw [ht]

@[rocq_alias HelpingOnOff.requests_inr]
theorem requests_inr (stid : Nat) (es0 es1 : HelpTrees «Σ») (arg : Nat × HelpArg.{g})
    (tl : HelpThreads «Σ») :
    (tl[stid]? = some (es0, none) ∨
      ∃ arg0, tl[stid]? = some (es0, some (ThreadHelper arg0))) →
    requests (tl.set stid (es1, some (ThreadHelper arg))) = requests tl := by
  rintro (h | ⟨a, h⟩) <;> exact requests_set_equiv _ _ _ _ _ _ h rfl

@[rocq_alias HelpingOnOff.requests_owner_update]
theorem requests_owner_update (tl : HelpThreads «Σ») (stid : Nat) (es0 es1 : HelpTrees «Σ»)
    (phase0 phase1 : owner_phase) (rid : Nat) (st0 st1 : help_state.{g})
    (roles0 roles1 : client_roles.{g}) :
    tl[stid]? = some (es0, some (ThreadOwner phase0 (rid, st0, roles0))) →
    requests (tl.set stid (es1, some (ThreadOwner phase1 (rid, st1, roles1)))) = requests tl :=
  fun h => requests_set_equiv _ _ _ _ _ _ h rfl

private theorem requests_set_none_sublist (tl : HelpThreads «Σ») (stid : Nat)
    (es : HelpTrees «Σ») : (requests (tl.set stid (es, none))).Sublist (requests tl) := by
  induction tl generalizing stid with
  | nil => exact .slnil
  | cons e tl ih =>
    rcases e with ⟨es0, _ | (⟨p, rid, st, rs⟩ | _)⟩ <;> cases stid with
    | zero => first | exact List.Sublist.refl _ | exact .cons _ (.refl _)
    | succ i => first | exact ih i | exact .cons_cons _ (ih i)

@[rocq_alias HelpingOnOff.requests_id]
theorem requests_id (stid : Nat) (es1 : HelpTrees «Σ») (tl : HelpThreads «Σ») :
    (requests tl).Nodup → (requests (tl.set stid (es1, none))).Nodup :=
  fun h => h.sublist (requests_set_none_sublist _ _ _)

@[rocq_alias HelpingOnOff.reqmap_rel_fmap_snd]
theorem reqmap_rel_fmap_snd (tl tl' : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g}) :
    tl.map Prod.snd = tl'.map Prod.snd → reqmap_rel tl reqmap → reqmap_rel tl' reqmap := by
  intro he
  unfold reqmap_rel helper_domain helper_matches owner_at helper_at
  rw [requests_fmap_snd _ _ he, he]
  exact id

@[rocq_alias HelpingOnOff.reqmap_rel_id]
theorem reqmap_rel_id (stid : Nat) (es0 es1 : HelpTrees «Σ») (r : HelpThreadTag.{g})
    (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g}) :
    tl[stid]? = some (es0, r) → reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, r)) reqmap := by
  intro h
  apply reqmap_rel_fmap_snd
  apply List.ext_getElem?
  intro i
  by_cases he : stid = i
  · subst i
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).choose, h]
    rfl
  · rw [List.getElem?_map, List.getElem?_map, List.getElem?_set_ne he]

@[rocq_alias HelpingOnOff.reqmap_rel_owner_phase]
theorem reqmap_rel_owner_phase (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid : Nat) (es0 es1 : HelpTrees «Σ») (phase0 phase1 : owner_phase) (owner : HelpOwner.{g}) :
    tl[stid]? = some (es0, some (ThreadOwner phase0 owner)) → reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, some (ThreadOwner phase1 owner))) reqmap := by
  intro hin
  rcases owner with ⟨rid, st, roles⟩
  have hlen := (List.getElem?_eq_some_iff.mp hin).choose
  let tl' := tl.set stid (es1, some (ThreadOwner phase1 (rid, st, roles)))
  have ho : owner_at tl' = owner_at tl := by
    funext i
    by_cases h : stid = i
    · subst i
      rw [owner_at_insert_eq _ _ _ _ hlen, owner_at_lookup _ _ _ _ hin]
      rfl
    · exact owner_at_insert_ne _ _ _ _ _ h
  have hh : helper_at tl' = helper_at tl := by
    funext i
    by_cases h : stid = i
    · subst i
      rw [helper_at_insert_eq _ _ _ _ hlen, helper_at_lookup _ _ _ _ hin]
      rcases roles with ⟨i, _ | a⟩ <;> rfl
    · exact helper_at_insert_ne _ _ _ _ _ h
  unfold reqmap_rel helper_domain helper_matches
  rw [ho, hh, requests_owner_update _ _ _ _ _ _ _ _ _ _ _ hin]
  exact id

@[rocq_alias HelpingOnOff.reqmap_rel_Some]
theorem reqmap_rel_Some (reqmap : GMap Nat help_state.{g}) (rid : Nat)
    (tl : HelpThreads «Σ») (stid : Nat) (es : HelpTrees «Σ») (phase : owner_phase)
    (st : help_state.{g}) (no : client_roles.{g}) :
    tl[stid]? = some (es, some (ThreadOwner phase (rid, st, no))) →
    reqmap_rel tl reqmap → PartialMap.get? reqmap rid = some st := by
  intro h hr
  exact hr.2.2.1 stid rid st no (owner_at_lookup _ _ _ _ h)

@[rocq_alias HelpingOnOff.reqmap_rel_Some_2]
theorem reqmap_rel_Some_2 (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (rid : Nat) (N : Option Namespace) (arg : SAny.t.{g}) :
    reqmap_rel tl reqmap → PartialMap.get? reqmap rid = some (help_state.Pend N arg) →
    ∃ stid : Nat, ∃ i_s i_t phase incoming outgoing,
      tl[stid]? = some ((i_s, i_t), some (ThreadOwner phase
        (rid, help_state.Pend N arg, (incoming, outgoing)))) := by
  intro hr h
  obtain ⟨i, a, b, ho⟩ := hr.2.2.2 _ _ _ h
  obtain ⟨⟨s, t⟩, p, hl⟩ := owner_at_Some_inv _ _ _ ho
  exact ⟨i, s, t, p, a, b, hl⟩

@[rocq_alias HelpingOnOff.reqmap_rel_append]
theorem reqmap_rel_append (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (es : HelpTrees «Σ») :
    reqmap_rel tl reqmap → reqmap_rel (tl ++ [(es, none)]) reqmap := by
  unfold reqmap_rel helper_domain helper_matches
  rw [funext (owner_at_append_none tl es), funext (helper_at_append_none tl es), requests_app]
  change reqmap_rel tl reqmap → (requests tl ++ []).Nodup ∧ _
  rw [List.append_nil]
  exact id

@[rocq_alias HelpingOnOff.reqmap_rel_insert_false]
theorem reqmap_rel_insert_false (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap : GMap Nat help_state.{g}) (rid : Nat) (ret : SAny.t.{g}) :
    rid ∉ FinMapDom.dom reqmap →
    reqmap_rel tl reqmap →
    reqmap_rel tl (PartialMap.insert reqmap rid (help_state.Done ret)) := by
  intro Hrid Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  constructor
  · exact Hnodup
  · constructor
    · exact Hfrel
    · constructor
      · intro stid rid1 st no Hstid
        have Hold := Hlookup stid rid1 st no Hstid
        by_cases HridEq : rid = rid1
        · subst rid1
          exact False.elim (Hrid (Iris.Std.elem_of_dom_2 Hold))
        · rw [Iris.Std.lookup_insert_ne HridEq]
          exact Hold
      · intro rid1 N arg HlookupNew
        by_cases HridEq : rid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at HlookupNew
          cases HlookupNew
        · rw [Iris.Std.lookup_insert_ne HridEq] at HlookupNew
          exact Hpend rid1 N arg HlookupNew

@[rocq_alias HelpingOnOff.reqmap_rel_insert_false_2]
theorem reqmap_rel_insert_false_2 (tl : List (HelpThreadPair.{g} («Σ» := «Σ»)))
    (reqmap : GMap Nat help_state.{g}) (rid : Nat) :
    rid ∉ FinMapDom.dom reqmap →
    reqmap_rel tl reqmap →
    reqmap_rel tl (PartialMap.insert reqmap rid help_state.InProgress) := by
  intro Hrid Hrel
  rcases Hrel with ⟨Hnodup, Hfrel, Hlookup, Hpend⟩
  constructor
  · exact Hnodup
  · constructor
    · exact Hfrel
    · constructor
      · intro stid rid1 st no Hstid
        have Hold := Hlookup stid rid1 st no Hstid
        by_cases HridEq : rid = rid1
        · subst rid1
          exact False.elim (Hrid (Iris.Std.elem_of_dom_2 Hold))
        · rw [Iris.Std.lookup_insert_ne HridEq]
          exact Hold
      · intro rid1 N arg HlookupNew
        by_cases HridEq : rid = rid1
        · subst rid1
          rw [Iris.Std.lookup_insert] at HlookupNew
          cases HlookupNew
        · rw [Iris.Std.lookup_insert_ne HridEq] at HlookupNew
          exact Hpend rid1 N arg HlookupNew

private theorem requests_owner_perm (tl : HelpThreads «Σ») (i : Nat)
    (es es' : HelpTrees «Σ») (p : owner_phase) (owner : HelpOwner.{g})
    (h : tl[i]? = some (es, some (ThreadOwner p owner))) :
    (requests tl).Perm (owner.1 :: requests (tl.set i (es', none))) := by
  induction tl generalizing i with
  | nil => simp at h
  | cons e tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst e
      exact .refl _
    | succ i =>
      have ht := ih i h
      rcases e with ⟨es0, _ | (⟨p0, r, s, a⟩ | _)⟩
      · exact ht
      · exact (ht.cons r).trans (.swap _ _ _)
      · exact ht

private theorem owner_unique {tl : HelpThreads «Σ»} {i j rid : Nat} {s t : help_state.{g}}
    {a b : client_roles.{g}} (nd : (requests tl).Nodup)
    (hi : owner_at tl i = some (rid, s, a)) (hj : owner_at tl j = some (rid, t, b)) :
    i = j := by
  obtain ⟨es, p, he⟩ := owner_at_Some_inv _ _ _ hi
  have hf := (List.nodup_cons.mp ((requests_owner_perm tl i es es p _ he).nodup_iff.mp nd)).1
  by_contra hne
  apply hf
  apply owner_at_mem _ j rid t b
  rw [owner_at_insert_ne _ _ _ _ _ hne, hj]

private abbrev helper_graph (tl : HelpThreads «Σ») :=
  ∃ f : Nat → Option Nat, helper_inj f ∧ helper_domain tl f ∧ helper_matches tl f

private theorem reqmap_owner_change {tl tl' : HelpThreads «Σ»} {m : GMap Nat help_state.{g}}
    {i rid : Nat} {s t : help_state.{g}} {a : client_roles.{g}}
    (hr : reqmap_rel tl m) (ho : owner_at tl i = some (rid, s, a))
    (hn : (∃ rs, owner_at tl' i = some (rid, t, rs)) ∨
      (owner_at tl' i = none ∧ ∀ N arg, t ≠ help_state.Pend N arg))
    (hrest : ∀ j, i ≠ j → ∀ r st, (∃ rs, owner_at tl' j = some (r, st, rs)) ↔
      (∃ rs, owner_at tl j = some (r, st, rs)))
    (hd : (requests tl').Nodup) (hf : helper_graph tl') :
    reqmap_rel tl' (PartialMap.insert m rid t) := by
  refine ⟨hd, hf, ?_, ?_⟩
  · intro j r st roles hj
    by_cases hij : i = j
    · subst j
      rcases hn with ⟨rs, hn⟩ | ⟨hn, _⟩ <;> rw [hn] at hj
      · cases hj
        exact Iris.Std.lookup_insert
      · cases hj
    · obtain ⟨rs, hold⟩ := (hrest j hij r st).mp ⟨roles, hj⟩
      have hne : rid ≠ r := by
        intro he
        subst r
        exact hij (owner_unique hr.1 ho hold)
      rw [Iris.Std.lookup_insert_ne hne]
      exact hr.2.2.1 _ _ _ _ hold
  · intro r N arg h
    by_cases he : rid = r
    · subst r
      rw [Iris.Std.lookup_insert] at h
      cases h
      rcases hn with ⟨⟨a,b⟩, hn⟩ | ⟨_, hn⟩
      · exact ⟨i, a, b, hn⟩
      · exact False.elim (hn N arg rfl)
    · rw [Iris.Std.lookup_insert_ne he] at h
      obtain ⟨j, a, b, hj⟩ := hr.2.2.2 _ _ _ h
      have hij : i ≠ j := by
        intro h
        subst j
        rw [ho] at hj
        cases hj
        exact he rfl
      obtain ⟨⟨a', b'⟩, hj'⟩ := (hrest j hij _ _).mpr ⟨_, hj⟩
      exact ⟨j, a', b', hj'⟩

private theorem helper_graph_unchanged {tl : HelpThreads «Σ»} {i : Nat}
    {es : HelpTrees «Σ»} {r : HelpThreadTag.{g}}
    (h : helper_graph tl) (hlen : i < tl.length) (hh : helper_at tl i = role_helper r)
    (ho : ∀ rid arg outgoing, owner_at tl i ≠
      some (rid, help_state.InProgress, (some arg, outgoing))) :
    helper_graph (tl.set i (es, r)) := by
  obtain ⟨f, hi, hd, hm⟩ := h
  have hh' : helper_at (tl.set i (es, r)) = helper_at tl := by
    funext j
    by_cases hij : i = j
    · subst j
      rw [helper_at_insert_eq _ _ _ _ hlen, hh]
    · exact helper_at_insert_ne _ _ _ _ _ hij
  refine ⟨f, hi, ?_, ?_⟩
  · unfold helper_domain
    rw [hh']
    exact hd
  · intro j k rid arg hj ha
    rw [hh'] at ha
    obtain ⟨out, hk⟩ := hm _ _ _ _ hj ha
    have hne : i ≠ k := by
      intro he
      subst k
      exact ho _ _ _ hk
    exact ⟨out, by rw [owner_at_insert_ne _ _ _ _ _ hne, hk]⟩

private theorem reqmap_owner_single {tl : HelpThreads «Σ»} {m : GMap Nat help_state.{g}}
    {i rid : Nat} {s t : help_state.{g}} {a : Option help_payload.{g}}
    {p : owner_phase} {es es' : HelpTrees «Σ»} {r : HelpThreadTag.{g}}
    (hin : tl[i]? = some (es, some (ThreadOwner p (rid, s, (none, a)))))
    (hr : reqmap_rel tl m)
    (hh : role_helper (some (ThreadOwner p (rid, s, (none, a)))) = role_helper r)
    (hn : (∃ rs, role_owner r = some (rid, t, rs)) ∨
      (role_owner r = none ∧ ∀ N arg, t ≠ help_state.Pend N arg))
    (nd : (requests (tl.set i (es', r))).Nodup) :
    reqmap_rel (tl.set i (es', r)) (PartialMap.insert m rid t) := by
  have ho : owner_at tl i = some (rid, s, (none, a)) := owner_at_lookup _ _ _ _ hin
  have hl := (List.getElem?_eq_some_iff.mp hin).choose
  apply reqmap_owner_change hr ho _ _ nd
  · apply helper_graph_unchanged hr.2.1 hl ((helper_at_lookup _ _ _ _ hin).trans hh)
    intro rid' arg out
    rw [ho]
    simp
  · rw [owner_at_insert_eq _ _ _ _ hl]
    exact hn
  · intro j hne rid' st
    rw [owner_at_insert_ne _ _ _ _ _ hne]

@[rocq_alias HelpingOnOff.reqmap_rel_done_2]
theorem reqmap_rel_done_2 (tl : HelpThreads «Σ») (stid rid : Nat) (st : help_state.{g})
    (es0 es1 : HelpTrees «Σ») (reqmap : GMap Nat help_state.{g}) (ret : SAny.t.{g})
    (phase : owner_phase) :
    tl[stid]? = some (es0, some (ThreadOwner phase (rid, st, (none, none)))) →
    reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, none)) (PartialMap.insert reqmap rid (.Done ret)) := by
  intro h hr
  exact reqmap_owner_single h hr rfl (.inr ⟨rfl, by intros; simp⟩) (requests_id _ _ _ hr.1)

@[rocq_alias HelpingOnOff.reqmap_rel_done]
theorem reqmap_rel_done (tl : HelpThreads «Σ») (stid rid : Nat) (es0 es1 : HelpTrees «Σ»)
    (reqmap : GMap Nat help_state.{g}) (ret : SAny.t.{g}) (phase : owner_phase) :
    tl[stid]? = some (es0, some (ThreadOwner phase (rid, .Done ret, (none, none)))) →
    reqmap_rel tl reqmap → reqmap_rel (tl.set stid (es1, none)) reqmap := by
  intro hin hr
  have hs := reqmap_rel_Some _ _ _ _ _ _ _ _ hin hr
  apply reqmap_rel_of_map_equiv _ _ _ _ (reqmap_rel_done_2 _ _ _ _ _ _ _ ret _ hin hr)
  intro j
  by_cases he : rid = j
  · subst j
    rw [Iris.Std.lookup_insert, hs]
  · rw [Iris.Std.lookup_insert_ne he]

@[rocq_alias HelpingOnOff.reqmap_rel_pend]
theorem reqmap_rel_pend (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid : Nat) (es0 es1 : HelpTrees «Σ») (rid : Nat) (st : help_state.{g}) (N : Option Namespace)
    (arg : SAny.t.{g}) (outgoing : Option help_payload.{g}) (phase0 phase1 : owner_phase) :
    tl[stid]? = some (es0, some (ThreadOwner phase0 (rid, .Pend N arg, (none, outgoing)))) →
    reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, some (ThreadOwner phase1 (rid, st, (none, outgoing)))))
      (PartialMap.insert reqmap rid st) := by
  intro hin hr
  refine reqmap_owner_single hin hr ?_ (.inl ⟨_, rfl⟩) ?_
  · cases outgoing <;> rfl
  · rw [requests_owner_update _ _ _ _ _ _ _ _ _ _ _ hin]
    exact hr.1

@[rocq_alias HelpingOnOff.reqmap_rel_inprogress_pend]
theorem reqmap_rel_inprogress_pend (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid : Nat) (es0 es1 : HelpTrees «Σ») (rid : Nat) (N : Option Namespace)
    (arg : SAny.t.{g}) (phase0 phase1 : owner_phase) :
    tl[stid]? = some (es0, some (ThreadOwner phase0 (rid, .InProgress, (none, none)))) →
    reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, some (ThreadOwner phase1 (rid, .Pend N arg, (none, none)))))
      (PartialMap.insert reqmap rid (.Pend N arg)) := by
  intro hin hr
  refine reqmap_owner_single hin hr rfl (.inl ⟨_, rfl⟩) ?_
  rw [requests_owner_update _ _ _ _ _ _ _ _ _ _ _ hin]
  exact hr.1

@[rocq_alias HelpingOnOff.reqmap_rel_insert_true]
theorem reqmap_rel_insert_true (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid : Nat) (es0 es1 : HelpTrees «Σ») (rid : Nat) (st : help_state.{g}) (phase : owner_phase) :
    rid ∉ FinMapDom.dom reqmap → tl[stid]? = some (es0, none) → reqmap_rel tl reqmap →
    reqmap_rel (tl.set stid (es1, some (ThreadOwner phase (rid, st, (none, none)))))
      (PartialMap.insert reqmap rid st) := by
  intro fresh h hr
  have hl := (List.getElem?_eq_some_iff.mp h).choose
  have ho : owner_at tl stid = none := owner_at_lookup _ _ _ _ h
  have hnew := owner_at_insert_eq tl stid es1 (some (ThreadOwner phase (rid, st, (none, none)))) hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp := requests_owner_perm _ stid es1 es0 phase (rid, st, (none, none))
      (List.getElem?_set_self hl)
    rw [List.set_set, list_set_eq_self_of_getElem?_eq_some _ _ _ h] at hp
    apply hp.nodup_iff.mpr
    refine List.nodup_cons.mpr ⟨?_, hr.1⟩
    intro hm
    obtain ⟨i, p, s, rs, hi⟩ := requests_in rid _ hm
    apply fresh
    apply Iris.Std.elem_of_dom_2 (hr.2.2.1 i rid s rs _)
    rw [owner_at, hi]
    rfl
  · refine helper_graph_unchanged hr.2.1 hl ?_ ?_
    · exact (helper_at_lookup _ _ _ none h)
    intro r a out
    rw [ho]
    simp
  · intro j r s rs hj
    by_cases he : stid = j
    · subst j
      rw [hnew] at hj
      cases hj
      exact Iris.Std.lookup_insert
    · rw [owner_at_insert_ne _ _ _ _ _ he] at hj
      have hs := hr.2.2.1 _ _ _ _ hj
      have hne : rid ≠ r := by
        intro e
        subst r
        exact fresh (Iris.Std.elem_of_dom_2 hs)
      rw [Iris.Std.lookup_insert_ne hne]
      exact hs
  · intro r N arg hget
    by_cases he : rid = r
    · subst r
      rw [Iris.Std.lookup_insert] at hget
      cases hget
      exact ⟨stid, none, none, hnew⟩
    · rw [Iris.Std.lookup_insert_ne he] at hget
      obtain ⟨j, i, o, hj⟩ := hr.2.2.2 _ _ _ hget
      have hne : stid ≠ j := by
        intro e
        subst j
        rw [ho] at hj
        cases hj
      exact ⟨j, i, o, by rw [owner_at_insert_ne _ _ _ _ _ hne, hj]⟩

/-- The injection witnessing the particular thread pair being updated. -/
abbrev helper_link (tl : HelpThreads «Σ») (h e : Nat) : Prop :=
  ∃ f : Nat → Option Nat, helper_inj f ∧ helper_domain tl f ∧ helper_matches tl f ∧
    f h = some e

/-- A helper can connect to a pending owner, keep its connection while stepping the job,
or disconnect on completion. In every case all other edges are preserved. -/
private theorem helper_graph_rewire {tl tl' : HelpThreads «Σ»} {h e : Nat}
    (old : ∃ f : Nat → Option Nat, helper_inj f ∧ helper_domain tl f ∧ helper_matches tl f ∧
      ∀ j, f j = some e → j = h)
    (hh : ∀ j, h ≠ j → helper_at tl' j = helper_at tl j)
    (ho : ∀ j, e ≠ j → ∀ rid st incoming,
      (∃ outgoing, owner_at tl' j = some (rid, st, (incoming, outgoing))) ↔
      (∃ outgoing, owner_at tl j = some (rid, st, (incoming, outgoing))))
    (hnew : ∀ rid arg, helper_at tl' h = some (rid, arg) →
      ∃ out, owner_at tl' e = some (rid, .InProgress, (some (rid, arg.1, arg.2), out))) :
    helper_graph tl' := by
  obtain ⟨f, hi, hd, hm, he⟩ := old
  let next : Nat → Option Nat := fun j =>
    if h = j then (helper_at tl' h).map (fun _ => e) else f j
  have from_h : ∀ j, next h = some j → e = j := by
    intro j hj
    simp [next] at hj
    obtain ⟨_, _, _⟩ := hj
    rfl
  refine ⟨next, ?_, ?_, ?_⟩
  · rintro i j ⟨k, hk, hk'⟩
    by_cases h1 : h = i
    · subst i
      by_cases h2 : h = j
      · exact h2
      · rw [← from_h k hk] at hk'
        exact (he j (by simpa [next, h2] using hk')).symm
    · by_cases h2 : h = j
      · subst j
        rw [← from_h k hk'] at hk
        exact he i (by simpa [next, h1] using hk)
      · exact hi ⟨k, by simpa [next, h1] using hk, by simpa [next, h2] using hk'⟩
  · intro i
    by_cases h1 : h = i
    · subst i
      cases hh : helper_at tl' h <;> simp [next, hh]
    · simp only [next, ite_eq_right h1, hh _ h1, hd]
  · intro i j rid arg hi' harg
    by_cases h1 : h = i
    · subst i
      rw [← from_h j hi']
      exact hnew _ _ harg
    · have hj : f i = some j := by simpa [next, h1] using hi'
      have hne : e ≠ j := by
        intro h2
        subst j
        exact h1 (he _ hj).symm
      rw [hh _ h1] at harg
      exact (ho _ hne _ _ _).mpr (hm _ _ _ _ hj harg)

private def owner_entry (r : HelpThreadTag.{g}) : Option (Nat × help_state.{g} × Option help_payload.{g}) :=
  (role_owner r).map (fun x => (x.1, x.2.1, x.2.2.1))

private theorem owner_entry_some (r : HelpThreadTag.{g}) (rid : Nat) (st : help_state.{g})
    (inc : Option help_payload.{g}) :
    owner_entry r = some (rid, st, inc) ↔
      ∃ outgoing, role_owner r = some (rid, st, (inc, outgoing)) := by
  rcases r with _ | (⟨p, r, s, a, b⟩ | _) <;> simp [owner_entry, role_owner]

private theorem owner_entry_reqid (r r' : HelpThreadTag.{g}) (h : owner_entry r = owner_entry r') :
    (role_owner r).map Prod.fst = (role_owner r').map Prod.fst := by
  simpa [owner_entry, Function.comp_def] using congrArg (Option.map Prod.fst) h

/-- Update the helper's outgoing request and the helpee's incoming request together.
The helper may itself own a request, whose state and incoming edge are preserved. -/
private theorem reqmap_pair {tl : HelpThreads «Σ»} {m : GMap Nat help_state.{g}}
    {h e rid : Nat} {s t : help_state.{g}} {a a' out : Option help_payload.{g}}
    {p p' : owner_phase} {hs hs' es es' : HelpTrees «Σ»} {r r' : HelpThreadTag.{g}}
    (hh : tl[h]? = some (hs, r))
    (he : tl[e]? = some (es, some (ThreadOwner p (rid, s, (a, out)))))
    (hne : h ≠ e) (hr : reqmap_rel tl m)
    (hown : owner_entry r = owner_entry r')
    (hnew : ∀ r0 arg, role_helper r' = some (r0, arg) →
      (rid, t, a') = (r0, help_state.InProgress, some (r0, arg.1, arg.2)))
    (hlink : a = none ∨ helper_link tl h e) :
    reqmap_rel
      ((tl.set e (es', some (ThreadOwner p' (rid, t, (a', out))))).set h (hs', r'))
      (PartialMap.insert m rid t) := by
  let newRole := some (ThreadOwner p' (rid, t, (a', out)))
  let mid := tl.set e (es', newRole)
  let tl' := mid.set h (hs', r')
  have hel := (List.getElem?_eq_some_iff.mp he).choose
  have hhl : h < mid.length := by
    simpa [mid] using (List.getElem?_eq_some_iff.mp hh).choose
  have hmid : mid[h]? = some (hs, r) := by
    rw [List.getElem?_set_ne hne.symm, hh]
  have ho : owner_at tl e = some (rid, s, (a, out)) := owner_at_lookup _ _ _ _ he
  have ho' : owner_at tl' e = some (rid, t, (a', out)) := by
    rw [owner_at_insert_ne _ _ _ _ _ hne, owner_at_insert_eq _ _ _ _ hel]
    rfl
  have hrest : ∀ j, e ≠ j → ∀ rid st inc,
      (∃ outgoing, owner_at tl' j = some (rid, st, (inc, outgoing))) ↔
      (∃ outgoing, owner_at tl j = some (rid, st, (inc, outgoing))) := by
    intro j hej r0 st inc
    by_cases hhj : h = j
    · subst j
      rw [owner_at_insert_eq _ _ _ _ hhl, owner_at_lookup _ _ _ _ hh,
        ← owner_entry_some, ← owner_entry_some, hown]
    · rw [owner_at_insert_ne _ _ _ _ _ hhj, owner_at_insert_ne _ _ _ _ _ hej]
  have hhelper : ∀ j, h ≠ j → helper_at tl' j = helper_at tl j := by
    intro j hhj
    rw [helper_at_insert_ne _ _ _ _ _ hhj]
    by_cases hej : e = j
    · subst j
      rw [helper_at_insert_eq _ _ _ _ hel, helper_at_lookup _ _ _ _ he]
      cases out <;> rfl
    · exact helper_at_insert_ne _ _ _ _ _ hej
  apply reqmap_owner_change hr ho (.inl ⟨_, ho'⟩)
  · intro j hej r0 st
    constructor
    · rintro ⟨⟨i, o⟩, h⟩
      obtain ⟨o', ho'⟩ := (hrest j hej r0 st i).mp ⟨o, h⟩
      exact ⟨_, ho'⟩
    · rintro ⟨⟨i, o⟩, h⟩
      obtain ⟨o', ho'⟩ := (hrest j hej r0 st i).mpr ⟨o, h⟩
      exact ⟨_, ho'⟩
  · rw [requests_set_equiv _ _ _ _ _ _ hmid (owner_entry_reqid _ _ hown)]
    unfold mid newRole
    rw [requests_owner_update _ _ _ _ _ _ _ _ _ _ _ he]
    exact hr.1
  · apply helper_graph_rewire _ hhelper hrest
    · intro r0 arg harg
      rw [helper_at_insert_eq _ _ _ _ hhl] at harg
      obtain ⟨rfl, hst, ha⟩ := (show rid = r0 ∧ t = .InProgress ∧ a' = some (r0, arg.1, arg.2)
        by simpa using hnew _ _ harg)
      rw [hst, ha] at ho'
      exact ⟨_, ho'⟩
    · rcases hlink with ha | ⟨f, hi, hd, hm, heq⟩
      · obtain ⟨f, hi, hd, hm⟩ := hr.2.1
        refine ⟨f, hi, hd, hm, ?_⟩
        intro j hj
        obtain ⟨⟨r0, arg⟩, harg⟩ := (hd j).mp ⟨_, hj⟩
        obtain ⟨o, hk⟩ := hm _ _ _ _ hj harg
        rw [ho, ha] at hk
        cases hk
      · exact ⟨f, hi, hd, hm, fun j hj => hi ⟨e, hj, heq⟩⟩

@[rocq_alias HelpingOnOff.reqmap_rel_pend_inprogress]
theorem reqmap_rel_pend_inprogress (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee rid : Nat) (N : Option Namespace) (jid : SAny.t.{g}) (arg : HelpArg.{g})
    (helper0 helper1 helpee0 helpee1 : HelpTrees «Σ») (phase0 phase1 : owner_phase)
    (outgoing : Option help_payload.{g}) :
    tl[stid_helper]? = some (helper0, none) →
    tl[stid_helpee]? = some (helpee0, some
      (ThreadOwner phase0 (rid, .Pend N jid, (none, outgoing)))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (ThreadOwner phase1
        (rid, .InProgress, (some (rid, arg.1, arg.2), outgoing))))).set stid_helper
          (helper1, some (ThreadHelper (rid, arg))))
      (PartialMap.insert reqmap rid .InProgress) := by
  intro hh he hr
  refine reqmap_pair hh he ?_ hr ?_ ?_ (.inl rfl)
  · intro h
    subst stid_helper
    rw [hh] at he
    cases he
  · rfl
  · intro r a ha
    cases ha
    rfl

private theorem lookup_role {tl : HelpThreads «Σ»} {i : Nat} {r : HelpThreadTag.{g}}
    (h : (tl.map Prod.snd)[i]? = some r) : ∃ es, tl[i]? = some (es, r) := by
  rw [List.getElem?_map] at h
  obtain ⟨⟨es, r'⟩, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨es, he⟩

@[rocq_alias HelpingOnOff.reqmap_rel_id_2]
theorem reqmap_rel_id_2 (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee rid : Nat) (arg arg2 : HelpArg.{g})
    (helper1 helpee1 : HelpTrees «Σ») (phase : owner_phase) (outgoing : Option help_payload.{g}) :
    (tl.map Prod.snd)[stid_helper]? = some (some (ThreadHelper (rid, arg))) →
    (tl.map Prod.snd)[stid_helpee]? = some (some (ThreadOwner phase
      (rid, .InProgress, (some (rid, arg.1, arg.2), outgoing)))) →
    reqmap_rel tl reqmap → helper_link tl stid_helper stid_helpee →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (ThreadOwner phase
        (rid, .InProgress, (some (rid, arg2.1, arg2.2), outgoing))))).set stid_helper
          (helper1, some (ThreadHelper (rid, arg2))))
      (PartialMap.insert reqmap rid .InProgress) := by
  intro hh he hr hf
  obtain ⟨hs, hh⟩ := lookup_role hh
  obtain ⟨es, he⟩ := lookup_role he
  refine reqmap_pair hh he ?_ hr ?_ ?_ (.inr hf)
  · intro h
    subst stid_helper
    rw [hh] at he
    cases he
  · rfl
  · intro r a ha
    cases ha
    rfl

@[rocq_alias HelpingOnOff.reqmap_rel_inprogress_done]
theorem reqmap_rel_inprogress_done (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee reqid : Nat) (arg : HelpArg.{g}) (ret : SAny.t.{g})
    (helper1 helpee1 : HelpTrees «Σ») (phase : owner_phase) (outgoing : Option help_payload.{g}) :
    (tl.map Prod.snd)[stid_helper]? = some (some (ThreadHelper (reqid, arg))) →
    (tl.map Prod.snd)[stid_helpee]? = some (some (ThreadOwner phase
      (reqid, .InProgress, (some (reqid, arg.1, arg.2), outgoing)))) →
    reqmap_rel tl reqmap → helper_link tl stid_helper stid_helpee →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (ThreadOwner phase
        (reqid, .Done ret, (none, outgoing))))).set stid_helper (helper1, none))
      (PartialMap.insert reqmap reqid (.Done ret)) := by
  intro hh he hr hf
  obtain ⟨hs, hh⟩ := lookup_role hh
  obtain ⟨es, he⟩ := lookup_role he
  refine reqmap_pair hh he ?_ hr ?_ ?_ (.inr hf)
  · intro h
    subst stid_helper
    rw [hh] at he
    cases he
  · rfl
  · intro r a ha
    cases ha

private theorem owners_ne {tl : HelpThreads «Σ»} {h e u r : Nat} {hs es : HelpTrees «Σ»}
    {p q : owner_phase} {s t : help_state.{g}} {a b : client_roles.{g}}
    (hne : r ≠ u) (hh : tl[h]? = some (hs, some (ThreadOwner p (u, s, a))))
    (he : tl[e]? = some (es, some (ThreadOwner q (r, t, b)))) : h ≠ e := by
  intro eq
  subst e
  rw [hh] at he
  cases he
  exact hne rfl

@[rocq_alias HelpingOnOff.reqmap_rel_owner_pend_inprogress]
theorem reqmap_rel_owner_pend_inprogress (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee owner_rid : Nat) (owner_state : help_state.{g})
    (rid : Nat) (N : Option Namespace) (jid : SAny.t.{g}) (arg : HelpArg.{g})
    (helper0 helper1 helpee0 helpee1 : HelpTrees «Σ»)
    (owner_phase0 owner_phase1 helpee_phase0 helpee_phase1 : owner_phase)
    (owner_incoming helpee_outgoing : Option help_payload.{g}) :
    rid ≠ owner_rid →
    tl[stid_helper]? = some (helper0, some (ThreadOwner owner_phase0
      (owner_rid, owner_state, (owner_incoming, none)))) →
    tl[stid_helpee]? = some (helpee0, some (ThreadOwner helpee_phase0
      (rid, .Pend N jid, (none, helpee_outgoing)))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (ThreadOwner helpee_phase1
        (rid, .InProgress, (some (rid, arg.1, arg.2), helpee_outgoing))))).set stid_helper
          (helper1, some (ThreadOwner owner_phase1
            (owner_rid, owner_state, (owner_incoming, some (rid, arg.1, arg.2))))))
      (PartialMap.insert reqmap rid .InProgress) := by
  intro hne hh he hr
  refine reqmap_pair hh he (owners_ne hne hh he) hr rfl ?_ (.inl rfl)
  intro r a ha
  cases ha
  rfl

@[rocq_alias HelpingOnOff.reqmap_rel_owner_inprogress_done]
theorem reqmap_rel_owner_inprogress_done (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee owner_rid : Nat) (owner_state : help_state.{g})
    (rid : Nat) (arg : HelpArg.{g}) (ret : SAny.t.{g})
    (helper0 helper1 helpee0 helpee1 : HelpTrees «Σ»)
    (owner_phase0 owner_phase1 helpee_phase : owner_phase)
    (owner_incoming helpee_outgoing : Option help_payload.{g}) :
    rid ≠ owner_rid →
    tl[stid_helper]? = some (helper0, some (ThreadOwner owner_phase0
      (owner_rid, owner_state, (owner_incoming, some (rid, arg.1, arg.2))))) →
    tl[stid_helpee]? = some (helpee0, some (ThreadOwner helpee_phase
      (rid, .InProgress, (some (rid, arg.1, arg.2), helpee_outgoing)))) →
    reqmap_rel tl reqmap → helper_link tl stid_helper stid_helpee →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (ThreadOwner helpee_phase
        (rid, .Done ret, (none, helpee_outgoing))))).set stid_helper
          (helper1, some (ThreadOwner owner_phase1
            (owner_rid, owner_state, (owner_incoming, none)))))
      (PartialMap.insert reqmap rid (.Done ret)) := by
  intro hne hh he hr hf
  refine reqmap_pair hh he (owners_ne hne hh he) hr rfl ?_ (.inr hf)
  intro r a ha
  cases ha

@[rocq_alias HelpingOnOff.reqmap_rel_owner_id_2]
theorem reqmap_rel_owner_id_2 (tl : HelpThreads «Σ») (reqmap : GMap Nat help_state.{g})
    (stid_helper stid_helpee owner_rid : Nat) (owner_state : help_state.{g})
    (rid : Nat) (arg arg2 : HelpArg.{g}) (helper0 helper1 helpee0 helpee1 : HelpTrees «Σ»)
    (owner_phase helpee_phase : CRIS.HelpingOnOff.owner_phase)
    (owner_incoming helpee_outgoing : Option help_payload.{g}) :
    rid ≠ owner_rid →
    tl[stid_helper]? = some (helper0, some (ThreadOwner owner_phase
      (owner_rid, owner_state, (owner_incoming, some (rid, arg.1, arg.2))))) →
    tl[stid_helpee]? = some (helpee0, some (ThreadOwner helpee_phase
      (rid, .InProgress, (some (rid, arg.1, arg.2), helpee_outgoing)))) →
    reqmap_rel tl reqmap → helper_link tl stid_helper stid_helpee →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (ThreadOwner helpee_phase
        (rid, .InProgress, (some (rid, arg2.1, arg2.2), helpee_outgoing))))).set stid_helper
          (helper1, some (ThreadOwner owner_phase
            (owner_rid, owner_state, (owner_incoming, some (rid, arg2.1, arg2.2))))))
      (PartialMap.insert reqmap rid .InProgress) := by
  intro hne hh he hr hf
  refine reqmap_pair hh he (owners_ne hne hh he) hr rfl ?_ (.inr hf)
  intro r a ha
  cases ha
  rfl

@[rocq_alias HelpingOnOff.reqmap_rel_insert_owner_pend_inprogress]
theorem reqmap_rel_insert_owner_pend_inprogress (tl : HelpThreads «Σ»)
    (reqmap : GMap Nat help_state.{g}) (stid_helper stid_helpee owner_rid : Nat)
    (owner_state : help_state.{g}) (rid : Nat) (N : Option Namespace) (jid : SAny.t.{g})
    (arg : HelpArg.{g}) (helper0 helper1 helpee0 helpee1 : HelpTrees «Σ»)
    (owner_phase helpee_phase0 helpee_phase1 : CRIS.HelpingOnOff.owner_phase)
    (helpee_outgoing : Option help_payload.{g}) :
    rid ≠ owner_rid → owner_rid ∉ FinMapDom.dom reqmap →
    tl[stid_helper]? = some (helper0, none) →
    tl[stid_helpee]? = some (helpee0, some (ThreadOwner helpee_phase0
      (rid, .Pend N jid, (none, helpee_outgoing)))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (ThreadOwner helpee_phase1
        (rid, .InProgress, (some (rid, arg.1, arg.2), helpee_outgoing))))).set stid_helper
          (helper1, some (ThreadOwner owner_phase
            (owner_rid, owner_state, (none, some (rid, arg.1, arg.2))))))
      (PartialMap.insert (PartialMap.insert reqmap owner_rid owner_state) rid .InProgress) := by
  intro hne fresh hh he hr
  have hij : stid_helper ≠ stid_helpee := by
    intro h
    subst stid_helper
    rw [hh] at he
    cases he
  have hnew := reqmap_rel_insert_true _ _ _ _ helper1 _ owner_state owner_phase fresh hh hr
  have hnext := reqmap_rel_owner_pend_inprogress _ _ _ _ _ _ _ _ _ arg
    helper1 helper1 helpee0 helpee1 owner_phase owner_phase helpee_phase0 helpee_phase1
    none helpee_outgoing hne (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hh).choose)
    (by rw [List.getElem?_set_ne hij, he]) hnew
  rw [list_set_left_overwritten_of_ne _ _ _ _ hij] at hnext
  exact hnext

/- Keep the existing request-list API for callers that project the role first.
The two former sum cases correspond to owners and independent helpers. -/
theorem requests_set_inr_of_map_noninl (stid : Nat) (es1 : HelpTrees «Σ»)
    (arg : Nat × HelpArg.{g}) (tl : HelpThreads «Σ») :
    ((tl.map Prod.snd)[stid]? = some none ∨
      ∃ arg0, (tl.map Prod.snd)[stid]? = some (some (ThreadHelper arg0))) →
    requests (tl.set stid (es1, some (ThreadHelper arg))) = requests tl := by
  rintro (h | ⟨a, h⟩)
  · obtain ⟨es, he⟩ := lookup_role h
    exact requests_inr _ _ _ _ _ (.inl he)
  · obtain ⟨es, he⟩ := lookup_role h
    exact requests_inr _ _ _ _ _ (.inr ⟨a, he⟩)

theorem requests_set_none_mem (stid : Nat) (es1 : HelpTrees «Σ») (tl : HelpThreads «Σ»)
    (rid : Nat) : rid ∈ requests (tl.set stid (es1, none)) → rid ∈ requests tl :=
  fun h => (requests_set_none_sublist tl stid es1).subset h

theorem requests_mem_of_map_inl (tl : HelpThreads «Σ») (i rid : Nat) (st : help_state.{g})
    (no : client_roles.{g}) (phase : owner_phase) :
    (tl.map Prod.snd)[i]? = some (some (ThreadOwner phase (rid, st, no))) →
    rid ∈ requests tl := by
  intro h
  apply owner_at_mem tl i rid st no
  rw [owner_at, h]
  rfl

theorem requests_set_none_not_mem_of_nodup (stid : Nat) (es1 : HelpTrees «Σ»)
    (tl : HelpThreads «Σ») (rid : Nat) (st : help_state.{g}) (no : client_roles.{g})
    (phase : owner_phase) :
    (tl.map Prod.snd)[stid]? = some (some (ThreadOwner phase (rid, st, no))) →
    (requests tl).Nodup → rid ∉ requests (tl.set stid (es1, none)) := by
  intro h hd
  obtain ⟨es0, he⟩ := lookup_role h
  exact (List.nodup_cons.mp ((requests_owner_perm _ _ _ es1 _ _ he).nodup_iff.mp hd)).1

theorem requests_set_inl_mem_ne (stid : Nat) (es1 : HelpTrees «Σ») (tl : HelpThreads «Σ»)
    (rid x : Nat) (st : help_state.{g}) (phase : owner_phase) (roles : client_roles.{g}) :
    x ≠ rid →
    x ∈ requests (tl.set stid (es1, some (ThreadOwner phase (rid, st, roles)))) →
    x ∈ requests (tl.set stid (es1, none)) := by
  intro hne
  by_cases h : stid < tl.length
  · have he := requests_owner_perm _ stid es1 es1 phase (rid, st, roles) (List.getElem?_set_self h)
    rw [List.set_set] at he
    rw [he.mem_iff, List.mem_cons]
    exact fun hm => hm.resolve_left hne
  · simp only [List.set_eq_of_length_le (Nat.le_of_not_gt h), imp_self]

theorem requests_set_inl_no_irrel (stid : Nat) (es1 : HelpTrees «Σ») (tl : HelpThreads «Σ»)
    (rid : Nat) (st : help_state.{g}) (no : client_roles.{g}) (phase : owner_phase) :
    requests (tl.set stid (es1, some (ThreadOwner phase (rid, st, no)))) =
      requests (tl.set stid (es1, some (ThreadOwner phase (rid, st, (none, none))))) := by
  by_cases h : stid < tl.length
  · have he := requests_owner_update _ stid es1 es1 phase phase rid st st (none, none) no
      (List.getElem?_set_self h)
    rw [List.set_set] at he
    exact he
  · simp only [List.set_eq_of_length_le (Nat.le_of_not_gt h)]

theorem requests_set_inl_nodup (stid : Nat) (es1 : HelpTrees «Σ») (tl : HelpThreads «Σ»)
    (rid : Nat) (st stOld : help_state.{g}) (no : client_roles.{g}) (phase : owner_phase) :
    (tl.map Prod.snd)[stid]? = some (some (ThreadOwner phase (rid, stOld, no))) →
    (requests tl).Nodup → rid ∉ requests (tl.set stid (es1, none)) →
    (requests (tl.set stid (es1, some (ThreadOwner phase (rid, st, (none, none)))))).Nodup := by
  intro h hd _
  obtain ⟨es0, he⟩ := lookup_role h
  rw [requests_owner_update _ _ _ _ _ _ _ _ _ _ _ he]
  exact hd

theorem requests_set_inl_fresh_nodup (stid : Nat) (es0 es1 : HelpTrees «Σ»)
    (tl : HelpThreads «Σ») (rid : Nat) (st : help_state.{g}) (phase : owner_phase) :
    tl[stid]? = some (es0, none) → rid ∉ requests tl → (requests tl).Nodup →
    (requests (tl.set stid (es1, some (ThreadOwner phase (rid, st, (none, none)))))).Nodup := by
  intro h hf hd
  have hp := requests_owner_perm _ stid es1 es0 phase (rid, st, (none, none))
    (List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).choose)
  rw [List.set_set, list_set_eq_self_of_getElem?_eq_some _ _ _ h] at hp
  exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hf, hd⟩)

theorem reqmap_rel_pend_inprogress_done (tl : HelpThreads «Σ»)
    (reqmap : GMap Nat help_state.{g}) (stid_helper stid_helpee rid : Nat)
    (N : Option Namespace) (jid arg ret : SAny.t.{g}) (helper0 helper1 helpee0 helpee1 : HelpTrees «Σ»)
    (phase : owner_phase) :
    tl[stid_helper]? = some (helper0, none) →
    tl[stid_helpee]? = some (helpee0, some (ThreadOwner phase (rid, .Pend N jid, (none, none)))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      ((tl.set stid_helpee (helpee1, some (ThreadOwner phase
        (rid, .Done ret, (none, none))))).set stid_helper (helper1, none))
      (PartialMap.insert (PartialMap.insert reqmap rid .InProgress) rid (.Done ret)) := by
  intro hh he hr
  have hne : stid_helpee ≠ stid_helper := by
    intro h
    subst stid_helper
    rw [hh] at he
    cases he
  have hp := reqmap_rel_pend _ _ _ _ helpee1 _ (.Done ret) _ _ _ _ phase he hr
  have h := reqmap_rel_id stid_helper helper0 helper1 none _ _
    (by rw [List.getElem?_set_ne hne, hh]) hp
  refine reqmap_rel_of_map_equiv _ _ _ ?_ h
  intro j
  by_cases hj : rid = j
  · subst j
    rw [Iris.Std.lookup_insert, Iris.Std.lookup_insert]
  · simp only [Iris.Std.lookup_insert_ne hj]

end HelpingOnOff

end
end CRIS
