/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.SchHeader
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete scheduler module

Lean port of `library/scheduler/SchI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

@[rocq_alias thpool]
abbrev thpool.{g} : Type (g+1) := List (Nat × Option SAny.t.{g})

abbrev chooseIndexPayload.{g} (ths : thpool.{g}) : Type (g+2) :=
  ULift.{g+2,0} { p : Nat × Nat // (ths.map Prod.fst)[p.1]? = some p.2 }

@[rocq_alias choose_index]
def choose_index {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
    {β : GATIntp.t (iProp «Σ») α} [subHG Γ «Σ»] [invGS Γ «Σ» α]
    (ths : thpool.{g}) : itree (crisE.{g+1} «Σ») (Nat × Nat) :=
  p <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») (chooseIndexPayload ths)
    (coreE.Choose (chooseIndexPayload ths)) ;;
  Ret (E := crisE.{g+1} «Σ») (R := Nat × Nat) p.down.val

namespace SchI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias SchI.scopes]
def scopes : List String := [SCH]

@[rocq_alias SchI.v_ths]
def v_ths : key := SCH ↯ "ths"

@[rocq_alias SchI.v_tid]
def v_tid : key := SCH ↯ "tid"

@[rocq_alias SchI.inner_spawn]
def inner_spawn : String × SAny.t.{g} → itree (crisE.{g+1} «Σ») SchUnit.{g} :=
  fun
  | (fn, arg) =>
      rv <- ccallU (E := crisE.{g+1} «Σ»)
        (fnsig fn (fntyp SAny.t.{g} SAny.t.{g})) arg ;;
      ths <- cgetU (E := crisE.{g+1} «Σ») (T := thpool.{g}) v_ths ;;
      tid <- cgetU (E := crisE.{g+1} «Σ») (T := SchNat.{g}) v_tid ;;
      r <- match ths[tid.down]? with
        | some (stid, _) =>
            cput (E := crisE.{g+1} «Σ») v_ths (ths.set tid.down (stid, some rv)) ;;;
            Sch.terminate (E := crisE.{g+1} «Σ»)
        | none => triggerUB (E := crisE.{g+1} «Σ») (A := Unit) ;;
      Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g}) (ULift.up r)

@[rocq_alias SchI.spawn]
def spawn : String × SAny.t.{g} → itree (crisE.{g+1} «Σ») SchNat.{g} :=
  fun
  | (fn, arg) =>
      ths <- cgetU (E := crisE.{g+1} «Σ») (T := thpool.{g}) v_ths ;;
      newStid <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ») EventNat.{g+1}
        (callE.Spawn (fn_name SchHdr._spawn.{g}) (Any.upcast (T := String × SAny.t.{g}) (fn, arg))) ;;
      cput (E := crisE.{g+1} «Σ») v_ths (ths ++ [(newStid.down, none)]) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := SchNat.{g}) (ULift.up ths.length)

@[rocq_alias SchI.yield]
def yield : SchUnit.{g} → itree (crisE.{g+1} «Σ») SchUnit.{g} :=
  fun _ =>
    ths <- cgetU (E := crisE.{g+1} «Σ») (T := thpool.{g}) v_ths ;;
    tid <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ») EventNat.{g+1}
      callE.GetTid ;;
    mtid <- cgetU (E := crisE.{g+1} «Σ») (T := SchNat.{g}) v_tid ;;
    (match ths[mtid.down]? with
      | some (stid, _) =>
          if stid = tid.down then
            Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
          else
            triggerUB (E := crisE.{g+1} «Σ») (A := Unit)
      | none => triggerUB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
    p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ths ;;
    cput (E := crisE.{g+1} «Σ») v_tid (ULift.up p.1 : SchNat.{g}) ;;;
    trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ») EventUnit.{g+1}
      (callE.Yield p.2) ;;;
    Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g}) (ULift.up ())

@[rocq_alias SchI.join]
def join (tid : SchNat.{g}) : itree (crisE.{g+1} «Σ») (Option SAny.t.{g}) :=
  orv <- iterC (E := crisE.{g+1} «Σ») (R := Option SAny.t.{g}) (I := Unit)
    (fun _ =>
      ths <- cgetU (E := crisE.{g+1} «Σ») (T := thpool.{g}) v_ths ;;
      match ths[tid.down]? with
      | none => Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Option SAny.t.{g}) (Sum.inr none)
      | some (_, some rv) =>
          Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Option SAny.t.{g}) (Sum.inr (some rv))
      | some (_, none) =>
          ccallU (E := crisE.{g+1} «Σ») SchHdr.yield.{g} (ULift.up ()) ;;;
          Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Option SAny.t.{g}) (Sum.inl ()))
    () ;;
  Ret (E := crisE.{g+1} «Σ») (R := Option SAny.t.{g}) orv

def privateMask : fnsem_type.{g+1} «Σ» :=
  (msk_real (msk_scp scopes msk_true), (none, fbody_trivial))

@[rocq_alias SchI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.insert
    (PartialMap.insert
      (PartialMap.insert
        (PartialMap.singleton (fname.funid (fn_name SchHdr._spawn.{g}))
          (some (msk_real (msk_scp scopes msk_true),
            (none, cfunU (E := crisE.{g+1} «Σ») SchHdr._spawn.{g} inner_spawn))))
        (fname.funid (fn_name SchHdr.spawn.{g}))
          (some (msk_real (msk_scp scopes msk_true),
            (none, cfunU (E := crisE.{g+1} «Σ») SchHdr.spawn.{g} spawn))))
      (fname.funid (fn_name SchHdr.yield.{g}))
        (some (msk_real (msk_scp scopes msk_true),
          (none, cfunU (E := crisE.{g+1} «Σ») SchHdr.yield.{g}
            (yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))))
    (fname.funid (fn_name SchHdr.join.{g}))
      (some (msk_real (msk_scp scopes msk_true),
        (none, cfunU (E := crisE.{g+1} «Σ») SchHdr.join.{g} join)))

@[rocq_alias SchI.initial_st]
def initial_st : initMap.{g+1} :=
  PartialMap.insert
    (PartialMap.singleton v_ths
      (some (Any.upcast (T := thpool.{g}) ([(0, none)] : thpool.{g}))))
    v_tid
    (some (Any.upcast (T := SchNat.{g}) (ULift.up 0)))

private theorem v_tid_ne_v_ths : v_tid ≠ v_ths := by
  intro h
  unfold v_tid v_ths sf at h
  simp at h

private theorem scope_v_ths : (v_ths).1 ∈ scopes := by
  unfold v_ths scopes sf
  simp

private theorem scope_v_tid : (v_tid).1 ∈ scopes := by
  unfold v_tid scopes sf
  simp

@[rocq_alias SchI.smod]
def smod : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) fno with
      | none =>
          rw [hlookup] at hx
          cases hx
      | some opt =>
          cases opt with
          | none =>
              rw [hlookup] at hx
              cases hx
          | some y =>
              rw [hlookup] at hx
              simp at hx
              subst x
              unfold fnsems at hlookup
              rw [Iris.Std.lookup_insert_Some] at hlookup
              rcases hlookup with h | hlookup
              · rcases h with ⟨_, hy⟩
                injection hy with hy'
                subst y
                constructor
                · intro k v hmask
                  simp [msk_real, msk_scp] at hmask
                  exact of_decide_eq_true hmask
                · intro k hmask
                  simp [msk_real, msk_scp] at hmask
                  exact of_decide_eq_true hmask
              · rcases hlookup with ⟨_, hlookup⟩
                rw [Iris.Std.lookup_insert_Some] at hlookup
                rcases hlookup with h | hlookup
                · rcases h with ⟨_, hy⟩
                  injection hy with hy'
                  subst y
                  constructor
                  · intro k v hmask
                    simp [msk_real, msk_scp] at hmask
                    exact of_decide_eq_true hmask
                  · intro k hmask
                    simp [msk_real, msk_scp] at hmask
                    exact of_decide_eq_true hmask
                · rcases hlookup with ⟨_, hlookup⟩
                  rw [Iris.Std.lookup_insert_Some] at hlookup
                  rcases hlookup with h | hlookup
                  · rcases h with ⟨_, hy⟩
                    injection hy with hy'
                    subst y
                    constructor
                    · intro k v hmask
                      simp [msk_real, msk_scp] at hmask
                      exact of_decide_eq_true hmask
                    · intro k hmask
                      simp [msk_real, msk_scp] at hmask
                      exact of_decide_eq_true hmask
                  · rcases hlookup with ⟨_, hlookup⟩
                    rw [Iris.Std.lookup_singleton_Some] at hlookup
                    rcases hlookup with ⟨_, hy⟩
                    injection hy with hy'
                    subst y
                    constructor
                    · intro k v hmask
                      simp [msk_real, msk_scp] at hmask
                      exact of_decide_eq_true hmask
                    · intro k hmask
                      simp [msk_real, msk_scp] at hmask
                      exact of_decide_eq_true hmask
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? initial_st k).isSome = true at hk
      unfold initial_st at hk
      by_cases htid : k = v_tid
      · subst k
        exact scope_v_tid
      · rw [Iris.Std.lookup_insert_ne (by intro h; exact htid h.symm)] at hk
        by_cases hths : k = v_ths
        · subst k
          exact scope_v_ths
        · rw [Iris.Std.lookup_singleton_ne (by intro h; exact hths h.symm)] at hk
          simp at hk
    nodup_init := by
      intro _
      unfold initial_st
      rw [Iris.Std.map_Forall_insert]
      · constructor
        · rfl
        · rw [Iris.Std.map_Forall_singleton]
          rfl
      · rw [Iris.Std.lookup_singleton_ne (by
          intro h
          exact v_tid_ne_v_ths h.symm)] }

@[rocq_alias SchI.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅
    (smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))

@[rocq_alias SchI.real]
theorem real : real_mod (t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) := by
  intro fno msk hfind
  have hreal :
      (∀ P : iProp «Σ»,
        (msk_real (msk_scp scopes msk_true)) EventUnit.{g+1}
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) = false) ∧
        ∀ X : Type (g + 2),
          (msk_real (msk_scp scopes msk_true)) X
              (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X)) = true →
            ∃ P : Prop, X = EventProp.{g+1} P := by
    constructor
    · intro P
      rfl
    · intro X htake
      letI : Decidable (∃ P : Prop, X = EventProp.{g+1} P) :=
        Classical.propDecidable _
      simp [msk_real] at htake
      exact of_decide_eq_true htake
  unfold t SMod.to_mod Mod.fnsems at hfind
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hfind
  cases h :
      (SMod.fnsems (smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)))[fno]? with
  | none =>
      simp [h] at hfind
  | some opt =>
      cases opt with
      | none =>
          simp [h] at hfind
          subst msk
          trivial
      | some kb =>
          cases kb with
          | mk msk0 bd =>
              simp [h, SMod.fnsem_to_mod] at hfind
              subst msk
              change
                PartialMap.get?
                    (fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)) fno =
                  some (some (msk0, bd)) at h
              unfold fnsems at h
              rw [Iris.Std.lookup_insert_Some] at h
              rcases h with h | h
              · rcases h with ⟨_, hy⟩
                injection hy with hy'
                cases hy'
                exact hreal
              · rcases h with ⟨_, h⟩
                rw [Iris.Std.lookup_insert_Some] at h
                rcases h with h | h
                · rcases h with ⟨_, hy⟩
                  injection hy with hy'
                  cases hy'
                  exact hreal
                · rcases h with ⟨_, h⟩
                  rw [Iris.Std.lookup_insert_Some] at h
                  rcases h with h | h
                  · rcases h with ⟨_, hy⟩
                    injection hy with hy'
                    cases hy'
                    exact hreal
                  · rcases h with ⟨_, h⟩
                    rw [Iris.Std.lookup_singleton_Some] at h
                    rcases h with ⟨_, hy⟩
                    injection hy with hy'
                    cases hy'
                    exact hreal

end SchI

end
end CRIS
