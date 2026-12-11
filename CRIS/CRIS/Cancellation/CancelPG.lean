/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.ElimRel
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Program-state cancellation goal

Lean port of `theories/cancellation/CancelPG.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

private theorem list_set_getElem?_some_self {A : Type u} (xs : List A) (i : Nat) (x : A)
    (h : xs[i]? = some x) : xs.set i x = xs := by
  induction xs generalizing i x with
  | nil => cases i <;> simp at h
  | cons y ys IH =>
      cases i with
      | zero =>
          simp at h ⊢
          exact h.symm
      | succ i =>
          simp [List.set] at h ⊢
          exact IH i x h

@[rocq_alias cancel_pg]
theorem cancel_pg (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ»)
    (R : Type (g+1)) (ev : pgE.{g} R) :
    CANCEL_GOAL (Γ := Γ) (α := α) (β := β) md sp R
      (ElimRel.triggerPg («Σ» := «Σ») ev)
      (ElimRel.triggerPg («Σ» := «Σ») ev) := by
  intro r_i r_s r_t rs_diff srcs tgts cid st ps pt ktrS ktrT Qo r WFS VP CIH KEY
    EQLEN EQLEN2 REL WFR WFST RS LEN x0 x1 x2 «RET» KTR
  cases ev with
  | SPut k v =>
      have WFSTins : FinMap.map_Forall
          (fun _ (x : Option Any.t.{g}) => x.isSome = true)
          (PartialMap.insert st k (some v)) := by
        intro k' x hx
        rw [Iris.Std.lookup_insert_Some] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨_, hget⟩
        · rfl
        · exact WFST k' x hget
      have RSset : (Own r_s : iProp «Σ») ⊢ iprop(|==>
          (ownsList (rs_diff.set cid (cUnit «Σ»)) ∗ Own r_t ∗
            (TIDAUTH cid) ∗ (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length))) := by
        have hset := list_set_getElem?_some_self rs_diff cid (cUnit «Σ») x2
        simpa [hset] using RS
      exact gsim_SPut_src (key := k) (val := v)
        (k := fun _ : Unit => ktrS PUnit.unit)
        (Hin := by simpa [crisSPut, ElimRel.triggerPg] using x0)
        WFST
        (by
          exact gsim_SPut_tgt (key := k) (val := v)
            (k := fun _ : Unit =>
              ITree.bind (ktrT PUnit.unit)
                (fun vret : Any.t.{g} =>
                  elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
            (Hin := by simpa [crisSPut, ElimRel.triggerPg] using x1)
            WFST
            (by
              exact KEY
                (⇓cris (ktrS PUnit.unit))
                (⇓cris (ITree.bind (ktrT PUnit.unit)
                  (fun vret : Any.t.{g} =>
                    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
                (PartialMap.insert st k (some v)) r_s r_t (cUnit «Σ»)
                WFR WFSTins RSset LEN
                (thread_rel.thread_rel_body (sp := sp) (cid := cid)
                  (itrS := ktrS PUnit.unit)
                  (itrT := ktrT PUnit.unit)
                  (src := ⇓cris (ktrS PUnit.unit))
                  (tgt := ⇓cris (ITree.bind (ktrT PUnit.unit)
                    (fun vret : Any.t.{g} =>
                      elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
                  (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo)
                  «RET» rfl (by
                    simpa [elim_rel] using KTR PUnit.unit)
                  rfl rfl)))
  | SGet k =>
      have RSset : (Own r_s : iProp «Σ») ⊢ iprop(|==>
          (ownsList (rs_diff.set cid (cUnit «Σ»)) ∗ Own r_t ∗
            (TIDAUTH cid) ∗ (YIELDAUTH (rs_diff.set cid (cUnit «Σ»)).length))) := by
        have hset := list_set_getElem?_some_self rs_diff cid (cUnit «Σ») x2
        simpa [hset] using RS
      exact gsim_SGet_src (key := k)
        (k := fun v => ktrS v)
        (Hin := by simpa [crisSGet, ElimRel.triggerPg] using x0)
        WFST
        (by
          exact gsim_SGet_tgt (key := k)
            (k := fun v =>
              ITree.bind (ktrT v)
                (fun vret : Any.t.{g} =>
                  elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
            (Hin := by simpa [crisSGet, ElimRel.triggerPg] using x1)
            WFST
            (by
              exact KEY
                (⇓cris (ktrS (stateGetDefault st k)))
                (⇓cris (ITree.bind (ktrT (stateGetDefault st k))
                  (fun vret : Any.t.{g} =>
                    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
                st r_s r_t (cUnit «Σ»)
                WFR WFST RSset LEN
                (thread_rel.thread_rel_body (sp := sp) (cid := cid)
                  (itrS := ktrS (stateGetDefault st k))
                  (itrT := ktrT (stateGetDefault st k))
                  (src := ⇓cris (ktrS (stateGetDefault st k)))
                  (tgt := ⇓cris (ITree.bind
                    (ktrT (stateGetDefault st k))
                    (fun vret : Any.t.{g} =>
                      elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
                  (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo)
                  «RET» rfl (by
                    simpa [elim_rel] using
                      KTR (stateGetDefault st k))
                  rfl rfl)))

end

end CRIS
