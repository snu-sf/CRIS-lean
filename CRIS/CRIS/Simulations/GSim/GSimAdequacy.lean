/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.GSim.GSim
public import Paco.gpaco1

@[expose] public section

set_option linter.style.nameCheck false
set_option linter.unusedVariables false

namespace CRIS

open itreeS
open Paco

/-!
# Global simulation adequacy

Lean port of `theories/simulations/gsim/GSimAdequacy.v`.
-/

abbrev retEq.{g} :
    Any.t.{g} → Any.t.{g} → Prop :=
  Eq

abbrev ioTree.{g} {O I : Type (g+1)} (fn : String) (args : O)
    (k : I → Beh.L.{g}) : Beh.L.{g} :=
  ITree.bind
    (ITree.trigger (E := coreE.{g}) I (coreE.IO (O := O) (I := I) fn args)) k

abbrev chooseTree.{g} (X : Type (g+1))
    (k : X → Beh.L.{g}) : Beh.L.{g} :=
  ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) k

abbrev takeTree.{g} (X : Type (g+1))
    (k : X → Beh.L.{g}) : Beh.L.{g} :=
  ITree.bind (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) k

private theorem state_spin_step {t : Beh.L.{g}}
    (SPIN : Beh.state_spin t) :
    Beh._state_spin (upaco1 Beh._state_spin Bot1) t := by
  exact paco1_unfold Beh._state_spin Beh.state_spin_mon Bot1 t SPIN

private theorem of_itree_step {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : Beh.of_itree t tr) :
    Beh._of_itree (upaco2 Beh._of_itree Bot2) t tr := by
  exact paco2_unfold Beh._of_itree Beh.of_itree_mon Bot2 t tr BEH

private theorem paco_of_itree_step {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : paco2 Beh._of_itree r t tr) :
    Beh._of_itree (upaco2 Beh._of_itree r) t tr := by
  exact paco2_unfold Beh._of_itree Beh.of_itree_mon r t tr BEH

private theorem paco_of_itree_tau {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : paco2 Beh._of_itree r t tr) :
    paco2 Beh._of_itree r (Tau t) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_tau t tr (paco_of_itree_step BEH)

private theorem paco_of_itree_choose {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}} {tr : Tr.t.{g}}
    (x : X) (BEH : paco2 Beh._of_itree r (k (x)) tr) :
    paco2 Beh._of_itree r (chooseTree X k) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_choose X k tr x (paco_of_itree_step BEH)

private theorem paco_of_itree_take {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : ∀ x : X, paco2 Beh._of_itree r (k (x)) tr) :
    paco2 Beh._of_itree r (takeTree X k) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_take X k tr (fun x => paco_of_itree_step (BEH x))

private theorem paco_of_itree_io_hang {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}} :
    paco2 Beh._of_itree r (ioTree fn args k) (Tr.hang (hangE.obs_hang fn O args)) := by
  apply paco2_fold
  exact Beh._of_itree.sb_hang O I fn args k

private theorem paco_of_itree_io_interact {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}}
    (retv : I) {tr : Tr.t.{g}}
    (BEH : r (k (retv)) tr) :
    paco2 Beh._of_itree r (ioTree fn args k)
      (Tr.interact (outinE.obs_io fn O I args retv) tr) := by
  apply paco2_fold
  exact Beh._of_itree.sb_interact O I fn args retv tr k (Or.inr BEH)

private theorem of_itree_ret_down {retv : Any.t.{g}} :
    Beh.of_itree (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)
      (Tr.done retv) := by
  apply paco2_fold
  exact Beh._of_itree.sb_final _

private theorem of_itree_tau {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : Beh.of_itree t tr) :
    Beh.of_itree (Tau t) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_tau t tr (of_itree_step BEH)

private theorem of_itree_choose {X : Type (g+1)}
    {k : X → Beh.L.{g}} {tr : Tr.t.{g}} (x : X)
    (BEH : Beh.of_itree (k (x)) tr) :
    Beh.of_itree (chooseTree X k) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_choose X k tr x (of_itree_step BEH)

private theorem of_itree_take {X : Type (g+1)}
    {k : X → Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : ∀ x : X, Beh.of_itree (k (x)) tr) :
    Beh.of_itree (takeTree X k) tr := by
  apply paco2_fold
  exact Beh._of_itree.sb_take X k tr (fun x => of_itree_step (BEH x))

private theorem of_itree_io_hang {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}} :
    Beh.of_itree (ioTree fn args k) (Tr.hang (hangE.obs_hang fn O args)) := by
  apply paco2_fold
  exact Beh._of_itree.sb_hang O I fn args k

private theorem of_itree_io_interact {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}}
    (retv : I) {tr : Tr.t.{g}}
    (BEH : Beh.of_itree (k (retv)) tr) :
    Beh.of_itree (ioTree fn args k) (Tr.interact (outinE.obs_io fn O I args retv) tr) := by
  apply paco2_fold
  exact Beh._of_itree.sb_interact O I fn args retv tr k (Or.inl BEH)

private theorem of_itree_to_paco {r : Beh.L.{g} → Tr.t.{g} → Prop}
    {t : Beh.L.{g}} {tr : Tr.t.{g}}
    (BEH : Beh.of_itree t tr) :
    paco2 Beh._of_itree r t tr := by
  exact paco2_mon_bot BEH (fun _ _ _ h => h)

private def smj_rank_fact : smj → Nat
  | smj_bot => 0
  | smj_mid => 1
  | smj_top => 2

private theorem smj_ltb_iff_rank_fact {m1 m2 : smj} :
    smj_ltb m1 m2 = true ↔ smj_rank_fact m1 < smj_rank_fact m2 := by
  cases m1 <;> cases m2 <;> simp [smj_ltb, smj_rank_fact]

private theorem smj_ltb_of_ltb_le {m0 m1 m2 : smj}
    (LT : smj_ltb m0 m1 = true) (LE : smj_le m1 m2) :
    smj_ltb m0 m2 = true := by
  cases LE with
  | inl EQ =>
      subst EQ
      exact LT
  | inr LT' =>
      exact smj_ltb_iff_rank_fact.2
        (Nat.lt_trans (smj_ltb_iff_rank_fact.1 LT) (smj_ltb_iff_rank_fact.1 LT'))

private theorem ret_down_eq_of_ret_eq {retv retv' : Any.t.{g}}
    (h : Ret (E := coreE.{g}) (R := Any.t.{g}) retv' =
      Ret (E := coreE.{g}) (R := Any.t.{g}) retv) :
    retv' = retv := by
  have ho := congrArg observe h
  unfold Ret at ho
  simp at ho
  exact ho

private theorem tau_ne_ret {t : Beh.L.{g}} {retv : Any.t.{g}} :
    Tau t ≠ Ret (E := coreE.{g}) (R := Any.t.{g}) retv := by
  intro h
  have ho := congrArg observe h
  unfold Tau Ret at ho
  simp at ho

private theorem ioTree_ne_ret {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}}
    {retv : Any.t.{g}} :
    ioTree fn args k ≠
      Ret (E := coreE.{g}) (R := Any.t.{g}) retv := by
  intro h
  unfold ioTree at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Ret at ho
  simp at ho

private theorem chooseTree_ne_ret {X : Type (g+1)}
    {k : X → Beh.L.{g}}
    {retv : Any.t.{g}} :
    chooseTree X k ≠
      Ret (E := coreE.{g}) (R := Any.t.{g}) retv := by
  intro h
  unfold chooseTree at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Ret at ho
  simp at ho

private theorem takeTree_ne_ret {X : Type (g+1)}
    {k : X → Beh.L.{g}}
    {retv : Any.t.{g}} :
    takeTree X k ≠
      Ret (E := coreE.{g}) (R := Any.t.{g}) retv := by
  intro h
  unfold takeTree at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Ret at ho
  simp at ho

private theorem tau_inj {t t' : Beh.L.{g}} (h : Tau t' = Tau t) : t' = t := by
  have ho := congrArg observe h
  unfold Tau at ho
  simp at ho
  exact ho

private theorem ret_ne_tau {retv : Any.t.{g}} {t : Beh.L.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ Tau t := by
  intro h
  exact tau_ne_ret h.symm

private theorem ioTree_ne_tau {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}} {t : Beh.L.{g}} :
    ioTree fn args k ≠ Tau t := by
  intro h
  unfold ioTree at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem chooseTree_ne_tau {X : Type (g+1)}
    {k : X → Beh.L.{g}} {t : Beh.L.{g}} :
    chooseTree X k ≠ Tau t := by
  intro h
  unfold chooseTree at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem takeTree_ne_tau {X : Type (g+1)}
    {k : X → Beh.L.{g}} {t : Beh.L.{g}} :
    takeTree X k ≠ Tau t := by
  intro h
  unfold takeTree at h
  rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis Tau at ho
  simp at ho

private theorem ret_ne_ioTree {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}}
    {retv : Any.t.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ ioTree fn args k := by
  intro h
  exact ioTree_ne_ret h.symm

private theorem tau_ne_ioTree {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}} {t : Beh.L.{g}} :
    Tau t ≠ ioTree fn args k := by
  intro h
  exact ioTree_ne_tau h.symm

private theorem chooseTree_ne_ioTree {X : Type (g+1)}
    {k : X → Beh.L.{g}}
    {O I : Type (g+1)} {fn : String} {args : O}
    {kio : I → Beh.L.{g}} :
    chooseTree X k ≠ ioTree fn args kio := by
  intro h
  unfold chooseTree ioTree at h
  repeat rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis at ho
  simp at ho
  rcases ho with ⟨hX, hev, _⟩
  subst hX
  cases hev

private theorem takeTree_ne_ioTree {X : Type (g+1)}
    {k : X → Beh.L.{g}}
    {O I : Type (g+1)} {fn : String} {args : O}
    {kio : I → Beh.L.{g}} :
    takeTree X k ≠ ioTree fn args kio := by
  intro h
  unfold takeTree ioTree at h
  repeat rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis at ho
  simp at ho
  rcases ho with ⟨hX, hev, _⟩
  subst hX
  cases hev

private theorem ret_ne_chooseTree {X : Type (g+1)}
    {k : X → Beh.L.{g}}
    {retv : Any.t.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ chooseTree X k := by
  intro h
  exact chooseTree_ne_ret h.symm

private theorem tau_ne_chooseTree {X : Type (g+1)}
    {k : X → Beh.L.{g}} {t : Beh.L.{g}} :
    Tau t ≠ chooseTree X k := by
  intro h
  exact chooseTree_ne_tau h.symm

private theorem ioTree_ne_chooseTree {O I : Type (g+1)} {fn : String} {args : O}
    {kio : I → Beh.L.{g}}
    {X : Type (g+1)} {k : X → Beh.L.{g}} :
    ioTree fn args kio ≠ chooseTree X k := by
  intro h
  exact chooseTree_ne_ioTree h.symm

private theorem takeTree_ne_chooseTree {Y : Type (g+1)}
    {ktake : Y → Beh.L.{g}}
    {X : Type (g+1)} {k : X → Beh.L.{g}} :
    takeTree Y ktake ≠ chooseTree X k := by
  intro h
  unfold takeTree chooseTree at h
  repeat rw [itreeS.bind_trigger] at h
  have ho := congrArg observe h
  unfold Vis at ho
  simp at ho
  rcases ho with ⟨hX, hev, _⟩
  subst hX
  cases hev

private theorem ret_ne_takeTree {X : Type (g+1)}
    {k : X → Beh.L.{g}}
    {retv : Any.t.{g}} :
    Ret (E := coreE.{g}) (R := Any.t.{g}) retv ≠ takeTree X k := by
  intro h
  exact takeTree_ne_ret h.symm

private theorem tau_ne_takeTree {X : Type (g+1)}
    {k : X → Beh.L.{g}} {t : Beh.L.{g}} :
    Tau t ≠ takeTree X k := by
  intro h
  exact takeTree_ne_tau h.symm

private theorem ioTree_ne_takeTree {O I : Type (g+1)} {fn : String} {args : O}
    {kio : I → Beh.L.{g}}
    {X : Type (g+1)} {k : X → Beh.L.{g}} :
    ioTree fn args kio ≠ takeTree X k := by
  intro h
  exact takeTree_ne_ioTree h.symm

private theorem chooseTree_ne_takeTree {Y : Type (g+1)}
    {kchoose : Y → Beh.L.{g}}
    {X : Type (g+1)} {k : X → Beh.L.{g}} :
    chooseTree Y kchoose ≠ takeTree X k := by
  intro h
  exact takeTree_ne_chooseTree h.symm

private theorem state_spin_tau_of {t : Beh.L.{g}}
    (SPIN : Beh.state_spin t) :
    Beh.state_spin (Tau t) := by
  apply paco1_fold
  exact Beh._state_spin.state_spin_tau t (Or.inl SPIN)

private theorem state_spin_choose_of {X : Type (g+1)}
    {k : X → Beh.L.{g}} (x : X)
    (SPIN : Beh.state_spin (k (x))) :
    Beh.state_spin (chooseTree X k) := by
  apply paco1_fold
  exact Beh._state_spin.state_spin_choose X k ⟨x, Or.inl SPIN⟩

private theorem state_spin_take_of {X : Type (g+1)}
    {k : X → Beh.L.{g}}
    (SPIN : ∀ x : X, Beh.state_spin (k (x))) :
    Beh.state_spin (takeTree X k) := by
  apply paco1_fold
  exact Beh._state_spin.state_spin_take X k (fun x => Or.inl (SPIN x))

private theorem gpaco_state_spin_tau {r : Beh.L.{g} → Prop}
    {t : Beh.L.{g}} (SPIN : r t) :
    gpaco1 Beh._state_spin (cpn1 Beh._state_spin) Bot1 r (Tau t) := by
  apply gpaco1_step Beh._state_spin (cpn1 Beh._state_spin) Beh.state_spin_mon Bot1 r
  exact Beh._state_spin.state_spin_tau t
    (gpaco1_base Beh._state_spin (cpn1 Beh._state_spin) r r t SPIN)

private theorem gpaco_state_spin_choose {r : Beh.L.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}} (x : X)
    (SPIN : r (k (x))) :
    gpaco1 Beh._state_spin (cpn1 Beh._state_spin) Bot1 r (chooseTree X k) := by
  apply gpaco1_step Beh._state_spin (cpn1 Beh._state_spin) Beh.state_spin_mon Bot1 r
  exact Beh._state_spin.state_spin_choose X k
    ⟨x, gpaco1_base Beh._state_spin (cpn1 Beh._state_spin) r r (k (x)) SPIN⟩

private theorem gpaco_state_spin_take {r : Beh.L.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}}
    (SPIN : ∀ x : X, r (k (x))) :
    gpaco1 Beh._state_spin (cpn1 Beh._state_spin) Bot1 r (takeTree X k) := by
  apply gpaco1_step Beh._state_spin (cpn1 Beh._state_spin) Beh.state_spin_mon Bot1 r
  exact Beh._state_spin.state_spin_take X k
    (fun x => gpaco1_base Beh._state_spin (cpn1 Beh._state_spin) r r
      (k (x)) (SPIN x))

private theorem state_spin_ret_inv_up {r : Beh.L.{g} → Prop}
    {retv : Any.t.{g}} :
    Beh._state_spin r
        (Ret (E := coreE.{g}) (R := Any.t.{g}) (retv)) →
      False := by
  intro h
  generalize ht :
      (Ret (E := coreE.{g}) (R := Any.t.{g}) (retv) :
        Beh.L.{g}) = tt at h
  cases h with
  | state_spin_tau t _ =>
      have ho := congrArg observe ht.symm
      unfold Ret Tau at ho
      simp at ho
  | state_spin_choose X k _ =>
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht.symm
      unfold Ret Vis at ho
      simp at ho
  | state_spin_take X k _ =>
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht.symm
      unfold Ret Vis at ho
      simp at ho

private theorem state_spin_ret_inv {r : Beh.L.{g} → Prop}
    {retv : Any.t.{g}} :
    Beh._state_spin r
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv) →
      False := by
  exact state_spin_ret_inv_up (retv := retv)

private theorem state_spin_io_inv {r : Beh.L.{g} → Prop}
    {O I : Type (g+1)} {fn : String} {args : O}
    {k : I → Beh.L.{g}} :
    Beh._state_spin r (ioTree fn args k) → False := by
  intro h
  generalize ht : ioTree fn args k = tt at h
  cases h with
  | state_spin_tau t _ =>
      unfold ioTree at ht
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht.symm
      unfold Tau Vis at ho
      simp at ho
  | state_spin_choose X k' _ =>
      unfold ioTree at ht
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, _⟩
      subst hX
      cases hev
  | state_spin_take X k' _ =>
      unfold ioTree at ht
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, _⟩
      subst hX
      cases hev

private theorem state_spin_tau_inv {r : Beh.L.{g} → Prop} {t : Beh.L.{g}} :
    Beh._state_spin r (Tau t) → r t := by
  intro h
  generalize ht : Tau t = tt at h
  cases h with
  | state_spin_tau t' SPIN =>
      have ht' : t' = t := by
        have ho := congrArg observe ht.symm
        unfold Tau at ho
        simp at ho
        exact ho
      simpa [ht'] using SPIN
  | state_spin_choose X k _ =>
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht.symm
      unfold Tau Vis at ho
      simp at ho
  | state_spin_take X k _ =>
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht.symm
      unfold Tau Vis at ho
      simp at ho

private theorem state_spin_choose_inv {r : Beh.L.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}} :
    Beh._state_spin r (chooseTree X k) → ∃ x : X, r (k (x)) := by
  intro h
  generalize ht : chooseTree X k = tt at h
  cases h with
  | state_spin_tau t _ =>
      unfold chooseTree at ht
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht.symm
      unfold Tau Vis at ho
      simp at ho
  | state_spin_choose X' k' SPIN =>
      unfold chooseTree at ht
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      subst hX
      cases hev
      have hkEq : (fun x : X => k (x)) = (fun x : X => k' (x)) :=
        eq_of_heq hk
      rcases SPIN with ⟨x, hx⟩
      exact ⟨x, (congrFun hkEq x).symm ▸ hx⟩
  | state_spin_take X' k' _ =>
      unfold chooseTree at ht
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, _⟩
      subst hX
      cases hev

private theorem state_spin_take_inv {r : Beh.L.{g} → Prop}
    {X : Type (g+1)} {k : X → Beh.L.{g}} :
    Beh._state_spin r (takeTree X k) → ∀ x : X, r (k (x)) := by
  intro h
  generalize ht : takeTree X k = tt at h
  cases h with
  | state_spin_tau t _ =>
      unfold takeTree at ht
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht.symm
      unfold Tau Vis at ho
      simp at ho
  | state_spin_choose X' k' _ =>
      unfold takeTree at ht
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, _⟩
      subst hX
      cases hev
  | state_spin_take X' k' SPIN =>
      unfold takeTree at ht
      repeat rw [itreeS.bind_trigger] at ht
      have ho := congrArg observe ht
      unfold Vis at ho
      simp at ho
      rcases ho with ⟨hX, hev, hk⟩
      subst hX
      cases hev
      have hkEq : (fun x : X => k (x)) = (fun x : X => k' (x)) :=
        eq_of_heq hk
      intro x
      exact (congrFun hkEq x).symm ▸ SPIN x

@[rocq_alias spin_nofinal]
theorem spin_nofinal (t : Beh.L.{g}) (SPIN : Beh.state_spin t) :
    ∀ retv, t ≠ Ret (E := coreE.{g}) (R := Any.t.{g}) retv := by
  intro retv h
  subst h
  exact state_spin_ret_inv (state_spin_step SPIN)

@[rocq_alias spin_novis]
theorem spin_novis (t : Beh.L.{g}) (SPIN : Beh.state_spin t) :
    ∀ (O I : Type (g+1)) (fn : String) (args : O)
      (k : I → Beh.L.{g}),
      t ≠ ioTree fn args k := by
  intro O I fn args k h
  subst h
  exact state_spin_io_inv (state_spin_step SPIN)

@[rocq_alias behave_spin_spins]
theorem behave_spin_spins (t : Beh.L.{g})
    (SPIN : Beh.of_itree t Tr.spin) :
    Beh.state_spin t := by
  let P : Beh.L.{g} → Tr.t.{g} → Prop := fun t tr => tr = Tr.spin → Beh.state_spin t
  have hP : Beh.of_itree <2= P := by
    apply Beh.of_itree_ind P
    intro tr evs PR htr
    cases PR with
    | sb_final retv =>
        have hd := congrArg PFunctor.M.dest htr
        unfold Tr.done Tr.spin Tr.mk at hd
        simp at hd
        cases hd
    | sb_abort tr =>
        have hd := congrArg PFunctor.M.dest htr
        unfold Tr.abort Tr.spin Tr.mk at hd
        simp at hd
        cases hd
    | sb_spin tr SPIN' =>
        exact SPIN'
    | sb_tau tr evs STEP =>
        exact state_spin_tau_of (STEP.2 htr)
    | sb_hang O I fn args k =>
        have hd := congrArg PFunctor.M.dest htr
        unfold Tr.hang Tr.spin Tr.mk at hd
        simp at hd
        cases hd
    | sb_interact O I fn args r evs k TL =>
        have hd := congrArg PFunctor.M.dest htr
        unfold Tr.interact Tr.spin Tr.mk at hd
        simp at hd
        cases hd
    | sb_choose X k evs x STEP =>
        exact state_spin_choose_of x (STEP.2 htr)
    | sb_take X k evs STEP =>
        exact state_spin_take_of (fun x => (STEP x).2 htr)
  exact hP t Tr.spin SPIN rfl

@[rocq_alias spin_take]
theorem spin_take (X : Type (g+1)) (k : X → Beh.L.{g}) (x : X)
    (SPIN : Beh.state_spin (takeTree X k)) :
    Beh.state_spin (k (x)) := by
  have STEP := state_spin_step SPIN
  have H := state_spin_take_inv STEP
  cases H x with
  | inl h => exact h
  | inr hbot => exact False.elim hbot

@[rocq_alias spin_choose]
theorem spin_choose (X : Type (g+1)) (k : X → Beh.L.{g})
    (SPIN : Beh.state_spin (chooseTree X k)) :
    ∃ x : X, Beh.state_spin (k (x)) := by
  have STEP := state_spin_step SPIN
  rcases state_spin_choose_inv STEP with ⟨x, hx⟩
  cases hx with
  | inl h => exact ⟨x, h⟩
  | inr hbot => exact False.elim hbot

@[rocq_alias spin_tau]
theorem spin_tau (t : Beh.L.{g}) (SPIN : Beh.state_spin (Tau t)) :
    Beh.state_spin t := by
  have STEP := state_spin_step SPIN
  cases state_spin_tau_inv STEP with
  | inl h => exact h
  | inr hbot => exact False.elim hbot

@[rocq_alias gsim_adequacy_spin_aux]
theorem gsim_adequacy_spin_aux
    (r : Beh.L.{g} → Prop)
    (CIH : ∀ ps pt (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g}),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src itr_tgt →
      Beh.state_spin itr_tgt → r itr_src)
    (ps' : smj)
    (PRE : ∀ ps pt (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g}),
      smj_ltb ps ps' = true →
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src itr_tgt →
      Beh.state_spin itr_tgt →
      gpaco1 Beh._state_spin (cpn1 Beh._state_spin) Bot1 r itr_src)
    (ps pt : smj) (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g})
    (LE : smj_le ps ps')
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src itr_tgt)
    (SPIN : Beh.state_spin itr_tgt) :
    gpaco1 Beh._state_spin (cpn1 Beh._state_spin) Bot1 r itr_src := by
  let P :
      smj → smj →
        Beh.L.{g} → Beh.L.{g} → Prop :=
    fun ps_cur _ itr_src itr_tgt =>
      smj_le ps_cur ps' →
      Beh.state_spin itr_tgt →
        gpaco1 Beh._state_spin (cpn1 Beh._state_spin) Bot1 r itr_src
  have HP :
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) <4= P := by
    apply gsim_ind (@retEq.{g}) P
    intro ps pt itr_src itr_tgt STEP0 LE' SPIN'
    cases STEP0 with
    | gsim_ret r_src r_tgt HRET =>
        exact False.elim (spin_nofinal
          (Ret (E := coreE.{g}) (R := Any.t.{g}) r_tgt)
          SPIN' r_tgt rfl)
    | gsim_io ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM =>
        exact False.elim (spin_novis (ioTree fn varg ktr_tgt0) SPIN'
          O I fn varg ktr_tgt0 rfl)
    | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
        exact gpaco_state_spin_tau (r := r) (CIH ps0 pt itr_src0 itr_tgt SIM.1 SPIN')
    | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
        exact SIM.2 LE' (spin_tau itr_tgt0 SPIN')
    | gsim_chooseL ps0 X ktr_src0 itr_tgt0 x SIM =>
        exact gpaco_state_spin_choose x (CIH ps0 pt (ktr_src0 (x)) itr_tgt
          SIM.1 SPIN')
    | gsim_chooseR pt0 X itr_src0 ktr_tgt0 SIM =>
        rcases spin_choose X ktr_tgt0 SPIN' with ⟨x, hx⟩
        exact (SIM x).2 LE' hx
    | gsim_takeL ps0 X ktr_src0 itr_tgt0 SIM =>
        exact gpaco_state_spin_take (fun x =>
          CIH ps0 pt (ktr_src0 (x)) itr_tgt (SIM x).1 SPIN')
    | gsim_takeR pt0 X itr_src0 ktr_tgt0 x SIM =>
        exact SIM.2 LE' (spin_take X ktr_tgt0 x SPIN')
    | gsim_progress ps0 pt0 itr_src0 itr_tgt0 SIM DECS DECT =>
        exact PRE ps0 pt0 itr_src itr_tgt (smj_ltb_of_ltb_le DECS LE') SIM SPIN'
  exact HP ps pt itr_src itr_tgt SIM LE SPIN

@[rocq_alias smj_ltb_not_three]
theorem smj_ltb_not_three (ps ps0 ps1 ps2 : smj)
    (LT0 : smj_ltb ps0 ps = true)
    (LT1 : smj_ltb ps1 ps0 = true)
    (LT2 : smj_ltb ps2 ps1 = true) :
    False := by
  have H0 := smj_ltb_iff_rank_fact.1 LT0
  have H1 := smj_ltb_iff_rank_fact.1 LT1
  have H2 := smj_ltb_iff_rank_fact.1 LT2
  have Htop : smj_rank_fact ps ≤ 2 := by
    cases ps <;> simp [smj_rank_fact]
  omega

@[rocq_alias gsim_adequacy_spin]
theorem gsim_adequacy_spin
    (ps pt : smj) (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g})
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src itr_tgt)
    (SPIN : Beh.state_spin itr_tgt) :
    Beh.of_itree itr_src Tr.spin := by
  apply paco2_fold
  apply Beh._of_itree.sb_spin
  unfold Beh.state_spin
  apply gpaco1_init Beh._state_spin (cpn1 Beh._state_spin) Beh.state_spin_mon
    (cpn1_wcompat Beh._state_spin Beh.state_spin_mon)
  let L : Beh.L.{g} → Prop :=
    fun itr_src =>
      ∃ (ps pt : smj) (itr_tgt : Beh.L.{g}),
        @gsim.{g} (Any.t.{g}) (Any.t.{g})
          (@retEq.{g}) ps pt itr_src itr_tgt ∧
        Beh.state_spin itr_tgt
  have hL : L itr_src := ⟨ps, pt, itr_tgt, SIM, SPIN⟩
  exact gpaco1_cofix Beh._state_spin (cpn1 Beh._state_spin) Beh.state_spin_mon
    Bot1 Bot1 L (by
      intro rr _ CIH itr_src hsrc
      rcases hsrc with ⟨ps, pt, itr_tgt, SIM, SPIN⟩
      exact gsim_adequacy_spin_aux rr
        (fun ps pt itr_src itr_tgt SIM SPIN =>
          CIH itr_src ⟨ps, pt, itr_tgt, SIM, SPIN⟩)
        ps
        (fun ps0 pt0 itr_src0 itr_tgt0 LT0 SIM0 SPIN0 =>
          gsim_adequacy_spin_aux rr
            (fun ps pt itr_src itr_tgt SIM SPIN =>
              CIH itr_src ⟨ps, pt, itr_tgt, SIM, SPIN⟩)
            ps0
            (fun ps1 pt1 itr_src1 itr_tgt1 LT1 SIM1 SPIN1 =>
              gsim_adequacy_spin_aux rr
                (fun ps pt itr_src itr_tgt SIM SPIN =>
                  CIH itr_src ⟨ps, pt, itr_tgt, SIM, SPIN⟩)
                ps1
                (fun ps2 pt2 itr_src2 itr_tgt2 LT2 SIM2 SPIN2 =>
                  False.elim (smj_ltb_not_three ps ps0 ps1 ps2 LT0 LT1 LT2))
                ps1 pt1 itr_src1 itr_tgt1 (Or.inl rfl) SIM1 SPIN1)
            ps0 pt0 itr_src0 itr_tgt0 (Or.inl rfl) SIM0 SPIN0)
        ps pt itr_src itr_tgt (Or.inl rfl) SIM SPIN) itr_src hL

@[rocq_alias gsim_adequacy_ret_aux]
theorem gsim_adequacy_ret_aux (pt' : smj)
    (retv : Any.t.{g})
    (PRE : ∀ ps pt (itr_src : Beh.L.{g}),
      smj_ltb pt pt' = true →
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src
        (Ret (E := coreE.{g}) (R := Any.t.{g}) retv) →
      Beh.of_itree itr_src (Tr.done retv))
    (ps pt : smj) (itr_src : Beh.L.{g})
    (LE : smj_le pt pt')
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)) :
    Beh.of_itree itr_src (Tr.done retv) := by
  let P :
      smj → smj →
        Beh.L.{g} → Beh.L.{g} → Prop :=
    fun _ pt_cur itr_src itr_tgt =>
      smj_le pt_cur pt' →
      itr_tgt = Ret (E := coreE.{g}) (R := Any.t.{g}) retv →
        Beh.of_itree itr_src (Tr.done retv)
  have HP :
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) <4= P := by
    apply gsim_ind (@retEq.{g}) P
    intro ps pt itr_src itr_tgt STEP LE' EQ
    cases STEP with
    | gsim_ret r_src r_tgt HRET =>
        have HTGT := ret_down_eq_of_ret_eq EQ
        have HSRC : r_src = retv := HRET.trans HTGT
        simpa [HSRC] using (of_itree_ret_down (retv := r_src))
    | gsim_io ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM =>
        exact False.elim (ioTree_ne_ret (O := O) (I := I) (fn := fn) (args := varg)
          (k := ktr_tgt0) EQ)
    | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
        exact of_itree_tau (SIM.2 LE' EQ)
    | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
        exact False.elim (tau_ne_ret EQ)
    | gsim_chooseL ps0 X ktr_src0 itr_tgt0 x SIM =>
        exact of_itree_choose x (SIM.2 LE' EQ)
    | gsim_chooseR pt0 X itr_src0 ktr_tgt0 SIM =>
        exact False.elim (chooseTree_ne_ret (X := X) (k := ktr_tgt0) EQ)
    | gsim_takeL ps0 X ktr_src0 itr_tgt0 SIM =>
        exact of_itree_take (fun x => (SIM x).2 LE' EQ)
    | gsim_takeR pt0 X itr_src0 ktr_tgt0 x SIM =>
        exact False.elim (takeTree_ne_ret (X := X) (k := ktr_tgt0) EQ)
    | gsim_progress ps0 pt0 itr_src0 itr_tgt0 SIM DECS DECT =>
        cases EQ
        exact PRE ps0 pt0 itr_src (smj_ltb_of_ltb_le DECT LE') SIM
  exact HP ps pt itr_src _ SIM LE rfl

@[rocq_alias gsim_adequacy_ret]
theorem gsim_adequacy_ret (retv : Any.t.{g})
    (ps pt : smj) (itr_src : Beh.L.{g})
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src
      (Ret (E := coreE.{g}) (R := Any.t.{g}) retv)) :
    Beh.of_itree itr_src (Tr.done retv) := by
  apply gsim_adequacy_ret_aux pt retv
  · intro ps0 pt0 itr_src0 LT0 SIM0
    apply gsim_adequacy_ret_aux pt0 retv
    · intro ps1 pt1 itr_src1 LT1 SIM1
      apply gsim_adequacy_ret_aux pt1 retv
      · intro ps2 pt2 itr_src2 LT2 SIM2
        exact False.elim (smj_ltb_not_three pt pt0 pt1 pt2 LT0 LT1 LT2)
      · exact Or.inl rfl
      · exact SIM1
    · exact Or.inl rfl
    · exact SIM0
  · exact Or.inl rfl
  · exact SIM

@[rocq_alias gsim_adequacy_tau_aux]
theorem gsim_adequacy_tau_aux (pt' : smj)
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (itr_tgt : Beh.L.{g}) (tr : Tr.t.{g})
    (STEP : ∀ ps pt (itr_src : Beh.L.{g}),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (PRE : ∀ ps pt (itr_src : Beh.L.{g}),
      smj_ltb pt pt' = true →
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src (Tau itr_tgt) →
      paco2 Beh._of_itree r itr_src tr)
    (ps pt : smj) (itr_src : Beh.L.{g})
    (LE : smj_le pt pt')
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (Tau itr_tgt)) :
    paco2 Beh._of_itree r itr_src tr := by
  let P :
      smj → smj →
        Beh.L.{g} → Beh.L.{g} → Prop :=
    fun _ pt_cur itr_src itr_tgt' =>
      smj_le pt_cur pt' →
      itr_tgt' = Tau itr_tgt →
        paco2 Beh._of_itree r itr_src tr
  have HP :
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) <4= P := by
    apply gsim_ind (@retEq.{g}) P
    intro ps pt itr_src itr_tgt' STEP0 LE' EQ
    cases STEP0 with
    | gsim_ret r_src r_tgt HRET =>
        exact False.elim (ret_ne_tau EQ)
    | gsim_io ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM =>
        exact False.elim (ioTree_ne_tau (O := O) (I := I) (fn := fn) (args := varg)
          (k := ktr_tgt0) EQ)
    | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_tau (SIM.2 LE' EQ)
    | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
        have HT : itr_tgt0 = itr_tgt := tau_inj EQ
        subst HT
        exact STEP ps pt0 itr_src SIM.1
    | gsim_chooseL ps0 X ktr_src0 itr_tgt0 x SIM =>
        exact paco_of_itree_choose x (SIM.2 LE' EQ)
    | gsim_chooseR pt0 X itr_src0 ktr_tgt0 SIM =>
        exact False.elim (chooseTree_ne_tau (X := X) (k := ktr_tgt0) EQ)
    | gsim_takeL ps0 X ktr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_take (fun x => (SIM x).2 LE' EQ)
    | gsim_takeR pt0 X itr_src0 ktr_tgt0 x SIM =>
        exact False.elim (takeTree_ne_tau (X := X) (k := ktr_tgt0) EQ)
    | gsim_progress ps0 pt0 itr_src0 itr_tgt0 SIM DECS DECT =>
        cases EQ
        exact PRE ps0 pt0 itr_src (smj_ltb_of_ltb_le DECT LE') SIM
  exact HP ps pt itr_src _ SIM LE rfl

@[rocq_alias gsim_adequacy_tau]
theorem gsim_adequacy_tau
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (itr_tgt : Beh.L.{g}) (tr : Tr.t.{g})
    (STEP : ∀ ps pt (itr_src : Beh.L.{g}),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src itr_tgt →
      paco2 Beh._of_itree r itr_src tr)
    (ps pt : smj) (itr_src : Beh.L.{g})
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (Tau itr_tgt)) :
    paco2 Beh._of_itree r itr_src tr := by
  apply gsim_adequacy_tau_aux pt r itr_tgt tr STEP
  · intro ps0 pt0 itr_src0 LT0 SIM0
    apply gsim_adequacy_tau_aux pt0 r itr_tgt tr STEP
    · intro ps1 pt1 itr_src1 LT1 SIM1
      apply gsim_adequacy_tau_aux pt1 r itr_tgt tr STEP
      · intro ps2 pt2 itr_src2 LT2 SIM2
        exact False.elim (smj_ltb_not_three pt pt0 pt1 pt2 LT0 LT1 LT2)
      · exact Or.inl rfl
      · exact SIM1
    · exact Or.inl rfl
    · exact SIM0
  · exact Or.inl rfl
  · exact SIM

@[rocq_alias gsim_adequacy_hang_aux]
theorem gsim_adequacy_hang_aux (pt' : smj)
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (O I : Type (g+1)) (fn : String) (args : O)
    (k : I → Beh.L.{g})
    (CIH : ∀ ps pt (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g}),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src itr_tgt →
      Beh.of_itree itr_tgt <1= r itr_src)
    (PRE : ∀ ps pt (itr_src : Beh.L.{g}),
      smj_ltb pt pt' = true →
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src (ioTree fn args k) →
      paco2 Beh._of_itree r itr_src (Tr.hang (hangE.obs_hang fn O args)))
    (ps pt : smj) (itr_src : Beh.L.{g})
    (LE : smj_le pt pt')
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (ioTree fn args k)) :
    paco2 Beh._of_itree r itr_src (Tr.hang (hangE.obs_hang fn O args)) := by
  let P :
      smj → smj →
        Beh.L.{g} → Beh.L.{g} → Prop :=
    fun _ pt_cur itr_src itr_tgt =>
      smj_le pt_cur pt' →
      itr_tgt = ioTree fn args k →
        paco2 Beh._of_itree r itr_src (Tr.hang (hangE.obs_hang fn O args))
  have HP :
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) <4= P := by
    apply gsim_ind (@retEq.{g}) P
    intro ps pt itr_src itr_tgt STEP0 LE' EQ
    cases STEP0 with
    | gsim_ret r_src r_tgt HRET =>
        exact False.elim (ret_ne_ioTree EQ)
    | gsim_io ps0 pt0 O0 I0 ktr_src0 ktr_tgt0 fn0 varg SIM =>
        unfold ioTree at EQ
        repeat rw [itreeS.bind_trigger] at EQ
        have ho := congrArg observe EQ
        unfold Vis at ho
        simp at ho
        rcases ho with ⟨hX, hev, _⟩
        apply coreE.noConfusion
          (P := paco2 Beh._of_itree r
            (@ioTree.{g} O0 I0 fn0 varg ktr_src0)
            (Tr.hang (hangE.obs_hang fn O args))) hX hev
        intro hO hI hfn hargs
        cases hO
        cases hI
        cases hfn
        cases hargs
        exact paco_of_itree_io_hang (r := r) (O := O) (I := I)
          (fn := fn) (args := args) (k := ktr_src0)
    | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_tau (SIM.2 LE' EQ)
    | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
        exact False.elim (tau_ne_ioTree EQ)
    | gsim_chooseL ps0 X ktr_src0 itr_tgt0 x SIM =>
        exact paco_of_itree_choose x (SIM.2 LE' EQ)
    | gsim_chooseR pt0 X itr_src0 ktr_tgt0 SIM =>
        exact False.elim (chooseTree_ne_ioTree (X := X) (k := ktr_tgt0) EQ)
    | gsim_takeL ps0 X ktr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_take (fun x => (SIM x).2 LE' EQ)
    | gsim_takeR pt0 X itr_src0 ktr_tgt0 x SIM =>
        exact False.elim (takeTree_ne_ioTree (X := X) (k := ktr_tgt0) EQ)
    | gsim_progress ps0 pt0 itr_src0 itr_tgt0 SIM DECS DECT =>
        cases EQ
        exact PRE ps0 pt0 itr_src (smj_ltb_of_ltb_le DECT LE') SIM
  exact HP ps pt itr_src _ SIM LE rfl

@[rocq_alias gsim_adequacy_hang]
theorem gsim_adequacy_hang
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (O I : Type (g+1)) (fn : String) (args : O)
    (k : I → Beh.L.{g})
    (CIH : ∀ ps pt (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g}),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src itr_tgt →
      Beh.of_itree itr_tgt <1= r itr_src)
    (ps pt : smj) (itr_src : Beh.L.{g})
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (ioTree fn args k)) :
    paco2 Beh._of_itree r itr_src (Tr.hang (hangE.obs_hang fn O args)) := by
  apply gsim_adequacy_hang_aux pt r O I fn args k CIH
  · intro ps0 pt0 itr_src0 LT0 SIM0
    apply gsim_adequacy_hang_aux pt0 r O I fn args k CIH
    · intro ps1 pt1 itr_src1 LT1 SIM1
      apply gsim_adequacy_hang_aux pt1 r O I fn args k CIH
      · intro ps2 pt2 itr_src2 LT2 SIM2
        exact False.elim (smj_ltb_not_three pt pt0 pt1 pt2 LT0 LT1 LT2)
      · exact Or.inl rfl
      · exact SIM1
    · exact Or.inl rfl
    · exact SIM0
  · exact Or.inl rfl
  · exact SIM

@[rocq_alias gsim_adequacy_interact_aux]
theorem gsim_adequacy_interact_aux (pt' : smj)
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (O I : Type (g+1)) (fn : String) (args : O) (retv : I)
    (k : I → Beh.L.{g}) (tr : Tr.t.{g})
    (CIH : ∀ ps pt (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g}),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src itr_tgt →
      Beh.of_itree itr_tgt <1= r itr_src)
    (BEH : Beh.of_itree (k (retv)) tr)
    (PRE : ∀ ps pt (itr_src : Beh.L.{g}),
      smj_ltb pt pt' = true →
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src (ioTree fn args k) →
      paco2 Beh._of_itree r itr_src (Tr.interact (outinE.obs_io fn O I args retv) tr))
    (ps pt : smj) (itr_src : Beh.L.{g})
    (LE : smj_le pt pt')
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (ioTree fn args k)) :
    paco2 Beh._of_itree r itr_src (Tr.interact (outinE.obs_io fn O I args retv) tr) := by
  let P :
      smj → smj →
        Beh.L.{g} → Beh.L.{g} → Prop :=
    fun _ pt_cur itr_src itr_tgt =>
      smj_le pt_cur pt' →
      itr_tgt = ioTree fn args k →
        paco2 Beh._of_itree r itr_src (Tr.interact (outinE.obs_io fn O I args retv) tr)
  have HP :
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) <4= P := by
    apply gsim_ind (@retEq.{g}) P
    intro ps pt itr_src itr_tgt STEP0 LE' EQ
    cases STEP0 with
    | gsim_ret r_src r_tgt HRET =>
        exact False.elim (ret_ne_ioTree EQ)
    | gsim_io ps0 pt0 O0 I0 ktr_src0 ktr_tgt0 fn0 varg SIM =>
        unfold ioTree at EQ
        repeat rw [itreeS.bind_trigger] at EQ
        have ho := congrArg observe EQ
        unfold Vis at ho
        simp at ho
        rcases ho with ⟨hX, hev, hk⟩
        apply coreE.noConfusion
          (P := paco2 Beh._of_itree r
            (@ioTree.{g} O0 I0 fn0 varg ktr_src0)
            (Tr.interact (outinE.obs_io fn O I args retv) tr)) hX hev
        intro hO hI hfn hargs
        cases hO
        cases hI
        cases hfn
        cases hargs
        have hkEq :
            (fun x : I => ktr_tgt0 (x)) =
              (fun x : I => k (x)) :=
          eq_of_heq hk
        have BEH' : Beh.of_itree (ktr_tgt0 (retv)) tr :=
          (congrFun hkEq (retv)).symm ▸ BEH
        have Rsrc : r (ktr_src0 (retv)) tr :=
          CIH ps0 pt0 (ktr_src0 (retv))
            (ktr_tgt0 (retv)) (SIM retv retv rfl).1 tr BEH'
        exact paco_of_itree_io_interact (r := r) (O := O) (I := I)
          (fn := fn) (args := args) (k := ktr_src0) retv Rsrc
    | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_tau (SIM.2 LE' EQ)
    | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
        exact False.elim (tau_ne_ioTree EQ)
    | gsim_chooseL ps0 X ktr_src0 itr_tgt0 x SIM =>
        exact paco_of_itree_choose x (SIM.2 LE' EQ)
    | gsim_chooseR pt0 X itr_src0 ktr_tgt0 SIM =>
        exact False.elim (chooseTree_ne_ioTree (X := X) (k := ktr_tgt0) EQ)
    | gsim_takeL ps0 X ktr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_take (fun x => (SIM x).2 LE' EQ)
    | gsim_takeR pt0 X itr_src0 ktr_tgt0 x SIM =>
        exact False.elim (takeTree_ne_ioTree (X := X) (k := ktr_tgt0) EQ)
    | gsim_progress ps0 pt0 itr_src0 itr_tgt0 SIM DECS DECT =>
        cases EQ
        exact PRE ps0 pt0 itr_src (smj_ltb_of_ltb_le DECT LE') SIM
  exact HP ps pt itr_src _ SIM LE rfl

@[rocq_alias gsim_adequacy_interact]
theorem gsim_adequacy_interact
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (O I : Type (g+1)) (fn : String) (args : O) (retv : I)
    (k : I → Beh.L.{g}) (tr : Tr.t.{g})
    (CIH : ∀ ps pt (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g}),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src itr_tgt →
      Beh.of_itree itr_tgt <1= r itr_src)
    (ps pt : smj) (itr_src : Beh.L.{g})
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (ioTree fn args k))
    (BEH : Beh.of_itree (k (retv)) tr) :
    paco2 Beh._of_itree r itr_src (Tr.interact (outinE.obs_io fn O I args retv) tr) := by
  apply gsim_adequacy_interact_aux pt r O I fn args retv k tr CIH BEH
  · intro ps0 pt0 itr_src0 LT0 SIM0
    apply gsim_adequacy_interact_aux pt0 r O I fn args retv k tr CIH BEH
    · intro ps1 pt1 itr_src1 LT1 SIM1
      apply gsim_adequacy_interact_aux pt1 r O I fn args retv k tr CIH BEH
      · intro ps2 pt2 itr_src2 LT2 SIM2
        exact False.elim (smj_ltb_not_three pt pt0 pt1 pt2 LT0 LT1 LT2)
      · exact Or.inl rfl
      · exact SIM1
    · exact Or.inl rfl
    · exact SIM0
  · exact Or.inl rfl
  · exact SIM

@[rocq_alias gsim_adequacy_choose_aux]
theorem gsim_adequacy_choose_aux (pt' : smj)
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (X : Type (g+1)) (retv : X)
    (k : X → Beh.L.{g}) (tr : Tr.t.{g})
    (STEP : ∀ ps pt (itr_src : Beh.L.{g}),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src (k (retv)) →
      paco2 Beh._of_itree r itr_src tr)
    (BEH : Beh.of_itree (k (retv)) tr)
    (PRE : ∀ ps pt (itr_src : Beh.L.{g}),
      smj_ltb pt pt' = true →
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src (chooseTree X k) →
      paco2 Beh._of_itree r itr_src tr)
    (ps pt : smj) (itr_src : Beh.L.{g})
    (LE : smj_le pt pt')
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (chooseTree X k)) :
    paco2 Beh._of_itree r itr_src tr := by
  let P :
      smj → smj →
        Beh.L.{g} → Beh.L.{g} → Prop :=
    fun _ pt_cur itr_src itr_tgt =>
      smj_le pt_cur pt' →
      itr_tgt = chooseTree X k →
        paco2 Beh._of_itree r itr_src tr
  have HP :
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) <4= P := by
    apply gsim_ind (@retEq.{g}) P
    intro ps pt itr_src itr_tgt STEP0 LE' EQ
    cases STEP0 with
    | gsim_ret r_src r_tgt HRET =>
        exact False.elim (ret_ne_chooseTree EQ)
    | gsim_io ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM =>
        exact False.elim (ioTree_ne_chooseTree (O := O) (I := I) (fn := fn)
          (args := varg) (kio := ktr_tgt0) EQ)
    | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_tau (SIM.2 LE' EQ)
    | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
        exact False.elim (tau_ne_chooseTree EQ)
    | gsim_chooseL ps0 X0 ktr_src0 itr_tgt0 x SIM =>
        exact paco_of_itree_choose x (SIM.2 LE' EQ)
    | gsim_chooseR pt0 X0 itr_src0 ktr_tgt0 SIM =>
        unfold chooseTree at EQ
        repeat rw [itreeS.bind_trigger] at EQ
        have ho := congrArg observe EQ
        unfold Vis at ho
        simp at ho
        rcases ho with ⟨hX, hev, hk⟩
        subst hX
        cases hev
        have hkEq : (fun x : X0 => ktr_tgt0 (x)) =
            (fun x : X0 => k (x)) :=
          eq_of_heq hk
        have SIMret :
            @gsim.{g} (Any.t.{g}) (Any.t.{g})
              (@retEq.{g}) ps pt0 itr_src (k (retv)) := by
          exact (congrFun hkEq retv) ▸ (SIM retv).1
        exact STEP ps pt0 itr_src SIMret
    | gsim_takeL ps0 X0 ktr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_take (fun x => (SIM x).2 LE' EQ)
    | gsim_takeR pt0 X0 itr_src0 ktr_tgt0 x SIM =>
        exact False.elim (takeTree_ne_chooseTree (Y := X0) (ktake := ktr_tgt0) EQ)
    | gsim_progress ps0 pt0 itr_src0 itr_tgt0 SIM DECS DECT =>
        cases EQ
        exact PRE ps0 pt0 itr_src (smj_ltb_of_ltb_le DECT LE') SIM
  exact HP ps pt itr_src _ SIM LE rfl

@[rocq_alias gsim_adequacy_choose]
theorem gsim_adequacy_choose
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (X : Type (g+1)) (retv : X)
    (k : X → Beh.L.{g}) (tr : Tr.t.{g})
    (STEP : ∀ ps pt (itr_src : Beh.L.{g}),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src (k (retv)) →
      paco2 Beh._of_itree r itr_src tr)
    (BEH : Beh.of_itree (k (retv)) tr)
    (ps pt : smj) (itr_src : Beh.L.{g})
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (chooseTree X k)) :
    paco2 Beh._of_itree r itr_src tr := by
  apply gsim_adequacy_choose_aux pt r X retv k tr STEP BEH
  · intro ps0 pt0 itr_src0 LT0 SIM0
    apply gsim_adequacy_choose_aux pt0 r X retv k tr STEP BEH
    · intro ps1 pt1 itr_src1 LT1 SIM1
      apply gsim_adequacy_choose_aux pt1 r X retv k tr STEP BEH
      · intro ps2 pt2 itr_src2 LT2 SIM2
        exact False.elim (smj_ltb_not_three pt pt0 pt1 pt2 LT0 LT1 LT2)
      · exact Or.inl rfl
      · exact SIM1
    · exact Or.inl rfl
    · exact SIM0
  · exact Or.inl rfl
  · exact SIM

@[rocq_alias gsim_adequacy_take_aux]
theorem gsim_adequacy_take_aux (pt' : smj)
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (X : Type (g+1))
    (k : X → Beh.L.{g}) (tr : Tr.t.{g})
    (STEP : ∀ ps pt (itr_src : Beh.L.{g}) (retv : X),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src (k (retv)) →
      paco2 Beh._of_itree r itr_src tr)
    (BEH : ∀ retv : X, Beh.of_itree (k (retv)) tr)
    (PRE : ∀ ps pt (itr_src : Beh.L.{g}),
      smj_ltb pt pt' = true →
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src (takeTree X k) →
      paco2 Beh._of_itree r itr_src tr)
    (ps pt : smj) (itr_src : Beh.L.{g})
    (LE : smj_le pt pt')
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (takeTree X k)) :
    paco2 Beh._of_itree r itr_src tr := by
  let P :
      smj → smj →
        Beh.L.{g} → Beh.L.{g} → Prop :=
    fun _ pt_cur itr_src itr_tgt =>
      smj_le pt_cur pt' →
      itr_tgt = takeTree X k →
        paco2 Beh._of_itree r itr_src tr
  have HP :
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) <4= P := by
    apply gsim_ind (@retEq.{g}) P
    intro ps pt itr_src itr_tgt STEP0 LE' EQ
    cases STEP0 with
    | gsim_ret r_src r_tgt HRET =>
        exact False.elim (ret_ne_takeTree EQ)
    | gsim_io ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM =>
        exact False.elim (ioTree_ne_takeTree (O := O) (I := I) (fn := fn)
          (args := varg) (kio := ktr_tgt0) EQ)
    | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_tau (SIM.2 LE' EQ)
    | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
        exact False.elim (tau_ne_takeTree EQ)
    | gsim_chooseL ps0 X0 ktr_src0 itr_tgt0 x SIM =>
        exact paco_of_itree_choose x (SIM.2 LE' EQ)
    | gsim_chooseR pt0 X0 itr_src0 ktr_tgt0 SIM =>
        exact False.elim (chooseTree_ne_takeTree (Y := X0) (kchoose := ktr_tgt0) EQ)
    | gsim_takeL ps0 X0 ktr_src0 itr_tgt0 SIM =>
        exact paco_of_itree_take (fun x => (SIM x).2 LE' EQ)
    | gsim_takeR pt0 X0 itr_src0 ktr_tgt0 x SIM =>
        unfold takeTree at EQ
        repeat rw [itreeS.bind_trigger] at EQ
        have ho := congrArg observe EQ
        unfold Vis at ho
        simp at ho
        rcases ho with ⟨hX, hev, hk⟩
        subst hX
        cases hev
        have hkEq : (fun x : X0 => ktr_tgt0 (x)) =
            (fun x : X0 => k (x)) :=
          eq_of_heq hk
        have SIMret :
            @gsim.{g} (Any.t.{g}) (Any.t.{g})
              (@retEq.{g}) ps pt0 itr_src (k (x)) := by
          exact (congrFun hkEq x) ▸ SIM.1
        exact STEP ps pt0 itr_src x SIMret
    | gsim_progress ps0 pt0 itr_src0 itr_tgt0 SIM DECS DECT =>
        cases EQ
        exact PRE ps0 pt0 itr_src (smj_ltb_of_ltb_le DECT LE') SIM
  exact HP ps pt itr_src _ SIM LE rfl

@[rocq_alias gsim_adequacy_take]
theorem gsim_adequacy_take
    (r : Beh.L.{g} → Tr.t.{g} → Prop)
    (X : Type (g+1))
    (k : X → Beh.L.{g}) (tr : Tr.t.{g})
    (STEP : ∀ ps pt (itr_src : Beh.L.{g}) (retv : X),
      @gsim.{g} (Any.t.{g}) (Any.t.{g})
        (@retEq.{g}) ps pt itr_src (k (retv)) →
      paco2 Beh._of_itree r itr_src tr)
    (BEH : ∀ retv : X, Beh.of_itree (k (retv)) tr)
    (ps pt : smj) (itr_src : Beh.L.{g})
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src (takeTree X k)) :
    paco2 Beh._of_itree r itr_src tr := by
  apply gsim_adequacy_take_aux pt r X k tr STEP BEH
  · intro ps0 pt0 itr_src0 LT0 SIM0
    apply gsim_adequacy_take_aux pt0 r X k tr STEP BEH
    · intro ps1 pt1 itr_src1 LT1 SIM1
      apply gsim_adequacy_take_aux pt1 r X k tr STEP BEH
      · intro ps2 pt2 itr_src2 LT2 SIM2
        exact False.elim (smj_ltb_not_three pt pt0 pt1 pt2 LT0 LT1 LT2)
      · exact Or.inl rfl
      · exact SIM1
    · exact Or.inl rfl
    · exact SIM0
  · exact Or.inl rfl
  · exact SIM

@[rocq_alias gsim_adequacy]
theorem gsim_adequacy
    (ps pt : smj) (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g})
    (SIM : @gsim.{g} (Any.t.{g}) (Any.t.{g})
      (@retEq.{g}) ps pt itr_src itr_tgt) :
    Beh.of_itree itr_tgt <1= Beh.of_itree itr_src := by
  intro tr BEH
  let Rel : Beh.L.{g} → Tr.t.{g} → Prop :=
    fun itr_src tr =>
      ∃ (ps pt : smj) (itr_tgt : Beh.L.{g}),
        @gsim.{g} (Any.t.{g}) (Any.t.{g})
          (@retEq.{g}) ps pt itr_src itr_tgt ∧
        Beh.of_itree itr_tgt tr
  have hRel : Rel itr_src tr := ⟨ps, pt, itr_tgt, SIM, BEH⟩
  refine paco2_acc Beh._of_itree Rel Bot2 ?_ itr_src tr hRel
  intro rr _ CIH itr_src tr hsrc
  rcases hsrc with ⟨ps, pt, itr_tgt, SIM, BEH⟩
  let P : Beh.L.{g} → Tr.t.{g} → Prop :=
    fun itr_tgt tr =>
      ∀ ps pt (itr_src : Beh.L.{g}),
        @gsim.{g} (Any.t.{g}) (Any.t.{g})
          (@retEq.{g}) ps pt itr_src itr_tgt →
        paco2 Beh._of_itree rr itr_src tr
  have CIH' :
      ∀ ps pt (itr_src : Beh.L.{g}) (itr_tgt : Beh.L.{g}),
        @gsim.{g} (Any.t.{g}) (Any.t.{g})
          (@retEq.{g}) ps pt itr_src itr_tgt →
        Beh.of_itree itr_tgt <1= rr itr_src := by
    intro ps pt itr_src itr_tgt SIM tr BEH
    exact CIH itr_src tr ⟨ps, pt, itr_tgt, SIM, BEH⟩
  have HP : Beh.of_itree <2= P := by
    apply Beh.of_itree_ind P
    intro itr_tgt tr PR ps pt itr_src SIM
    cases PR with
    | sb_final retv =>
        exact of_itree_to_paco (r := rr)
          (gsim_adequacy_ret (retv) ps pt itr_src SIM)
    | sb_abort itr_tgt =>
        apply paco2_fold
        exact Beh._of_itree.sb_abort itr_src
    | sb_spin itr_tgt SPIN =>
        exact of_itree_to_paco (r := rr)
          (gsim_adequacy_spin ps pt itr_src itr_tgt SIM SPIN)
    | sb_tau itr_tgt tr STEP =>
        exact gsim_adequacy_tau rr itr_tgt tr
          (fun ps pt itr_src SIM => STEP.2 ps pt itr_src SIM) ps pt itr_src SIM
    | sb_hang O I fn args k =>
        exact gsim_adequacy_hang rr O I fn args k CIH' ps pt itr_src SIM
    | sb_interact O I fn args retv tr k BEH =>
        exact gsim_adequacy_interact rr O I fn args retv k tr CIH' ps pt itr_src SIM BEH
    | sb_choose X k tr retv STEP =>
        exact gsim_adequacy_choose rr X retv k tr
          (fun ps pt itr_src SIM => STEP.2 ps pt itr_src SIM) STEP.1 ps pt itr_src SIM
    | sb_take X k tr STEP =>
        exact gsim_adequacy_take rr X k tr
          (fun ps pt itr_src retv SIM => (STEP retv).2 ps pt itr_src SIM)
          (fun retv => (STEP retv).1) ps pt itr_src SIM
  exact HP itr_tgt tr BEH ps pt itr_src SIM

end CRIS
