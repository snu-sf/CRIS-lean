/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Cancellation.ElimRel
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Get-tid cancellation proof

Lean port of `theories/cancellation/CancelGetTid.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

noncomputable section

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

private theorem list_set_set_same_cancel_gettid {A : Type u} (l : List A) (i : Nat)
    (a b : A) :
    (l.set i a).set i b = l.set i b := by
  apply List.ext_getElem?
  intro j
  simp [List.getElem?_set]

@[rocq_alias cancel_gettid]
theorem cancel_gettid (md : SMod.t.{g} «Σ») (sp : specmap.{g} «Σ») :
    CANCEL_GOAL (Γ := Γ) (α := α) (β := β) md sp
      EventNat.{g}
      (HoareGetTidE (Γ := Γ) (α := α) (β := β) false)
      (HoareGetTidE (Γ := Γ) (α := α) (β := β) true) := by
  intro r_i r_s r_t rs_diff srcs tgts cid st ps pt ktrS ktrT Qo r
    WFS VP CIH KEY EQLEN EQLEN2 REL WFR WFST RS LEN x0 x1 x2 «RET» KTR
  apply gsim_Choose_tgt (X := EventNat.{g})
    (k := fun stid : EventNat.{g} =>
      Tau <| ITree.bind (ElimRel.triggerGuarantee (TID stid.down)) fun _ =>
      Tau <| ITree.bind ElimRel.triggerGetTid fun tid =>
      Tau <| ITree.bind
        (ElimRel.triggerAssume (iprop(⌜tid.down = stid.down⌝ ∗ (TID stid.down))))
        fun _ =>
      Tau <| ITree.bind (ktrT tid) fun vret =>
        elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)
  · simpa [HoareGetTidE, ElimRel.chooseNat, ElimRel.triggerGuarantee,
      ElimRel.triggerGetTid, ElimRel.triggerAssume, ElimRel.cRet, crisChoose,
      crisCore, reduceIte, itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l]
      using x1
  · intro tid
    have LEN_tgt : cid < tgts.length := by omega
    apply gsim_tau_tgt
    · simpa using List.getElem?_set_self LEN_tgt
    · rw [list_set_set_same_cancel_gettid]
      apply gsim_Guarantee_tgt (P := TID tid.down)
        (k := fun _ : Unit =>
          Tau <| ITree.bind ElimRel.triggerGetTid fun rtid =>
          Tau <| ITree.bind
            (ElimRel.triggerAssume
              (iprop(⌜rtid.down = tid.down⌝ ∗ (TID tid.down))))
            fun _ =>
          Tau <| ITree.bind (ktrT rtid) fun vret =>
            elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)
      · simpa using List.getElem?_set_self LEN_tgt
      · intro rt2 Hrt2
        rw [list_set_set_same_cancel_gettid]
        apply gsim_tau_tgt
        · simpa using List.getElem?_set_self LEN_tgt
        · rw [list_set_set_same_cancel_gettid]
          apply gsim_GetTid_src
            (k := fun tid0 : Nat => Tau <| ktrS (ULift.up tid0))
          · simpa [HoareGetTidE, ElimRel.triggerGetTid, ElimRel.cRet, crisGetTid,
              crisCallCore, Bool.false_eq_true, reduceIte, itreeS.bind_bind,
              itreeS.bind_tau, itreeS.bind_ret_l] using x0
          · apply gsim_tau_src
            · simpa using List.getElem?_set_self LEN
            · rw [list_set_set_same_cancel_gettid]
              apply gsim_GetTid_tgt
                (k := fun tid0 : Nat =>
                  Tau <| ITree.bind
                    (ElimRel.triggerAssume
                      (iprop(⌜tid0 = tid.down⌝ ∗ (TID tid.down))))
                    fun _ =>
                  Tau <| ITree.bind (ktrT (ULift.up tid0)) fun vret =>
                    elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)
              · simpa [ElimRel.triggerGetTid, crisGetTid, crisCallCore,
                  itreeS.bind_bind, itreeS.bind_tau, itreeS.bind_ret_l]
                  using List.getElem?_set_self LEN_tgt
              · rw [list_set_set_same_cancel_gettid]
                apply gsim_tau_tgt
                · simpa using List.getElem?_set_self LEN_tgt
                · rw [list_set_set_same_cancel_gettid]
                  apply gsim_Assume_tgt
                    (P := iprop(⌜cid = tid.down⌝ ∗ (TID tid.down)))
                    (k := fun _ : Unit =>
                      Tau <| ITree.bind (ktrT (ULift.up cid)) fun vret =>
                        elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo vret)
                  · simpa [ElimRel.triggerAssume, crisAssume, itreeS.bind_bind,
                      itreeS.bind_tau, itreeS.bind_ret_l]
                      using List.getElem?_set_self LEN_tgt
                  · refine ⟨r_t, ?_, ?_, ?_⟩
                    · apply Own_wand_valid (a1 := r_s) (a2 := r_t) (VALID := WFR)
                      iintro Hsrc
                      imod RS $$ Hsrc with ⟨-, Ht, -, -⟩
                      iexact Ht
                    · rcases Hrt2 with ⟨_, Hrt2_upd⟩
                      have Hcid_tid : cid = tid.down := by
                        symm
                        apply Own_pure_soundness (a := r_s) WFR
                        iintro Hsrc
                        ihave H := RS $$ Hsrc
                        imod H with ⟨-, Ht, HTauth, -⟩
                        imod Hrt2_upd $$ Ht with ⟨HTok, -⟩
                        iapply (TidToken_agree tid.down cid)
                        isplitl [HTok]
                        · iexact HTok
                        · iexact HTauth
                      iintro Ht
                      imod Hrt2_upd $$ Ht with ⟨HTok, Hrt2Own⟩
                      imodintro
                      isplitl [HTok]
                      · isplit
                        · ipure_intro
                          exact Hcid_tid
                        · iexact HTok
                      · iexact Hrt2Own
                    · rw [list_set_set_same_cancel_gettid]
                      apply gsim_tau_tgt
                      · simpa using List.getElem?_set_self LEN_tgt
                      · rw [list_set_set_same_cancel_gettid]
                        have hset_rs : rs_diff.set cid (cUnit «Σ») = rs_diff := by
                          have hget : rs_diff[cid] = cUnit «Σ» := by
                            have hsome_get :=
                              List.getElem?_eq_getElem (Iris.Std.List.lookup_lt_Some x2)
                            rw [x2] at hsome_get
                            exact Option.some.inj hsome_get.symm
                          simpa [hget] using
                            List.set_getElem_self (Iris.Std.List.lookup_lt_Some x2)
                        apply KEY (r_diff := cUnit «Σ»)
                        · exact WFR
                        · exact WFST
                        · simpa [hset_rs] using RS
                        · exact LEN
                        · exact thread_rel.thread_rel_body
                            (Γ := Γ) (α := α) (β := β) (sp := sp) (cid := cid)
                            (itrS := ktrS (ULift.up cid))
                            (itrT := ktrT (ULift.up cid))
                            (src := ⇓cris (ktrS (ULift.up cid)))
                            (tgt := ⇓cris (ITree.bind
                              (ktrT (ULift.up cid)) fun vret =>
                                elim_spawnee_postcond (Γ := Γ) (α := α) (β := β) Qo
                                  vret))
                            (r_diff := cUnit «Σ») (tid := cid) (Qo := Qo)
                            («RET» := «RET») (TEQ := rfl)
                            (REL := KTR (ULift.up cid))
                            (SRC := rfl) (TGT := rfl)

end

end CRIS
