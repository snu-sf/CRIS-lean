/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import CRIS.Common.Behavior

namespace CRIS

open itreeS Paco
universe g

-- A finite prefix of completed I/O does not hide an error.
example (hd₁ hd₂ : outinE.{g}) :
    Tr.has_error (Tr.interact hd₁ (Tr.interact hd₂ Tr.error)) :=
  .error_interact _ _ (.error_interact _ _ .error_here)

-- Trace inclusion transfers safety from the source to the target.
example (src tgt : Beh.t.{g}) (incl : Beh.improves src tgt) (safe : Beh.safe src)
    (hd : outinE.{g}) : ¬ tgt (Tr.interact hd Tr.error) :=
  fun h => Beh.improves_safe src tgt incl safe _ h (.error_interact _ _ .error_here)

-- An empty Take allows every trace, even error.
example (k : PEmpty.{g+2} → Beh.L.{g}) :
    Beh.of_itree (ITree.bind (ITree.trigger (E := coreE.{g}) _ (coreE.Take _)) k)
      Tr.error := by
  apply paco2_fold
  exact Beh._of_itree.sb_take _ k _ (fun x => nomatch x)

-- An empty Choose allows abort but cannot produce error.
example (k : PEmpty.{g+2} → Beh.L.{g}) :
    Beh.of_itree (ITree.bind (ITree.trigger (E := coreE.{g}) _ (coreE.Choose _)) k)
      Tr.abort ∧
    ¬ Beh.of_itree (ITree.bind (ITree.trigger (E := coreE.{g}) _ (coreE.Choose _)) k)
      Tr.error := by
  constructor
  · apply paco2_fold
    exact Beh._of_itree.sb_abort _
  intro h
  have step := paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2 _ _ h
  generalize he : Tr.error = tr at step
  generalize ht : ITree.bind (ITree.trigger (E := coreE.{g}) _ (coreE.Choose _)) k = t at step
  cases step with
  | sb_final | sb_abort | sb_spin | sb_hang | sb_interact =>
      have hd := congrArg PFunctor.M.dest he
      have hfst := congrArg Sigma.fst hd
      simp [Tr.error, Tr.done, Tr.abort, Tr.spin, Tr.hang, Tr.interact, Tr.mk] at hfst
  | sb_tau =>
      rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht
      simp [Vis, Tau] at ho
  | sb_choose X _ _ x _ =>
      rw [itreeS.bind_trigger, itreeS.bind_trigger] at ht
      have ho := congrArg observe ht
      simp [Vis] at ho
      rcases ho with ⟨rfl, _⟩
      cases x
  | sb_take =>
      rw [itreeS.bind_trigger, itreeS.bind_trigger] at ht
      have ho := congrArg observe ht
      simp [Vis] at ho
      rcases ho with ⟨rfl, hev, _⟩
      cases hev

end CRIS
