/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.ElimRel
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Core-event cancellation

Lean port of `theories/cancellation/CancelCore.v`.
-/

set_option linter.unusedVariables false

universe g

namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

@[rocq_alias cancel_core]
theorem cancel_core
    {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
    {β : GATIntp.t (iProp «Σ») α}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ»)
    (R : Type (g+1)) (ev : coreE.{g} R) :
    CANCEL_GOAL (Γ := Γ) (α := α) (β := β) md sp
      R
      (ElimRel.triggerCore («Σ» := «Σ») ev)
      (ElimRel.triggerCore («Σ» := «Σ») ev) := by
  intro r_i r_s r_t rs_diff srcs tgts cid st ps pt ktrS ktrT Qo r WFS VP CIH KEY EQLEN
    EQLEN2 REL WFR WFST RS LEN x0 x1 x2 «RET» KTR
  cases ev with
  | Choose _ =>
      refine gsim_Choose_tgt (X := R)
        (k := fun x : R =>
          ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
            elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
        (Hi := by simpa [crisChoose, crisCore, ElimRel.triggerCore] using x1) ?_
      intro x
      refine gsim_Choose_src (X := R)
        (k := fun x : R => ktrS x)
        (Hi := by simpa [crisChoose, crisCore, ElimRel.triggerCore] using x0) ?_
      refine ⟨x, ?_⟩
      have hset : rs_diff.set cid (cUnit «Σ») = rs_diff := by
        exact (List.getElem?_eq_some_iff.mp x2).2 ▸
          List.set_getElem_self (List.getElem?_eq_some_iff.mp x2).1
      refine KEY _ _ st r_s r_t (cUnit «Σ») WFR WFST ?_ LEN ?_
      · simpa [hset] using RS
      · refine thread_rel.thread_rel_body (sp := sp) (cid := cid)
          (itrS := ktrS x) (itrT := ktrT x)
          (src := ⇓cris (ktrS x))
          (tgt := ⇓cris
            (ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
          (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo) «RET» rfl ?_ rfl rfl
        simpa [elim_rel] using KTR x
  | Take _ =>
      refine gsim_Take_src (X := R)
        (k := fun x : R => ktrS x)
        (Hi := by simpa [crisTake, crisCore, ElimRel.triggerCore] using x0) ?_
      intro x
      refine gsim_Take_tgt (X := R)
        (k := fun x : R =>
          ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
            elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
        (Hi := by simpa [crisTake, crisCore, ElimRel.triggerCore] using x1) ?_
      refine ⟨x, ?_⟩
      have hset : rs_diff.set cid (cUnit «Σ») = rs_diff := by
        exact (List.getElem?_eq_some_iff.mp x2).2 ▸
          List.set_getElem_self (List.getElem?_eq_some_iff.mp x2).1
      refine KEY _ _ st r_s r_t (cUnit «Σ») WFR WFST ?_ LEN ?_
      · simpa [hset] using RS
      · refine thread_rel.thread_rel_body (sp := sp) (cid := cid)
          (itrS := ktrS x) (itrT := ktrT x)
          (src := ⇓cris (ktrS x))
          (tgt := ⇓cris
            (ITree.bind (ktrT x) (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
          (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo) «RET» rfl ?_ rfl rfl
        simpa [elim_rel] using KTR x
  | IO fn arg =>
      refine gsim_IO (fn := fn) (args := arg)
        (k_s := fun ret => ktrS ret)
        (k_t := fun ret =>
          ITree.bind (ktrT ret)
            (fun vret : Any.t.{g} =>
              elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret))
        (His := by simpa [crisIO, crisCore, ElimRel.triggerCore] using x0)
        (Hit := by simpa [crisIO, crisCore, ElimRel.triggerCore] using x1) ?_
      intro ret
      have hset : rs_diff.set cid (cUnit «Σ») = rs_diff := by
        exact (List.getElem?_eq_some_iff.mp x2).2 ▸
          List.set_getElem_self (List.getElem?_eq_some_iff.mp x2).1
      refine KEY _ _ st r_s r_t (cUnit «Σ») WFR WFST ?_ LEN ?_
      · simpa [hset] using RS
      · refine thread_rel.thread_rel_body (sp := sp) (cid := cid)
          (itrS := ktrS ret)
          (itrT := ktrT ret)
          (src := ⇓cris (ktrS ret))
          (tgt := ⇓cris
            (ITree.bind (ktrT ret)
              (fun vret : Any.t.{g} =>
                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)))
          (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo) «RET» rfl ?_ rfl rfl
        simpa [elim_rel] using KTR ret

end

end CRIS
