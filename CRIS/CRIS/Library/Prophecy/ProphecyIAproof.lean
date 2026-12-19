/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Prophecy.ProphecyI
public import CRIS.Library.Prophecy.ProphecyA
public import CRIS.Library.Prophecy.ProphecyStream
public import CRIS.Library.Prophecy.SimGEx
public import CRIS.Simulations.CtxRefine.CtxRefineFacts
public import Paco.paco1
public import Paco.paco2
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Initial-to-abstract prophecy proof

Lean port of `library/prophecy/ProphecyIAproof.v`.
-/

namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.style.nameCheck false
set_option linter.unusedVariables false

noncomputable section

namespace ProphIA

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»]

abbrev LTree («Σ» : GRA.{g+2}) : Type (g+3) :=
  Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}

local notation "LTreeΣ" => LTree «Σ»

private def unitAny : Any.t.{g+1} :=
  ((ULift.up () : ULift.{g+1,0} Unit)↑)

private instance prophecyA_mask_core_pass {X : Type (g+2)} (ev : coreE.{g+1} X) :
    CMaskPass (ProphecyA.mask («Σ» := «Σ»))
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X ev) where
  eq := by
    cases ev <;>
      simp [ProphecyA.mask, ProphecyA.scopes, msk_scp, CFilter.msk_filter_in,
        msk_true, SB.msk_default, subevent_core_cris_eq]

private instance prophecyA_mask_ag_pass {X : Type (g+2)} (ev : agE.{g+1} «Σ» X) :
    CMaskPass (ProphecyA.mask («Σ» := «Σ»))
      (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») X ev) where
  eq := by
    cases ev <;>
      simp [ProphecyA.mask, ProphecyA.scopes, msk_scp, CFilter.msk_filter_in,
        msk_true, SB.msk_default, subevent_ag_cris_eq]

private theorem sandbox_trigger_pass_eq
    {E : iEvent.{g+1}} [E -< crisE.{g+1} «Σ»]
    (msk : emask.{g+1} «Σ») {X : Type (g+2)} (ev : E X)
    [h : CMaskPass msk (subevent (E := E) (F := crisE.{g+1} «Σ») X ev)] :
    SB.sandbox msk (trigger (E := E) (F := crisE.{g+1} «Σ») X ev) =
      trigger (E := E) (F := crisE.{g+1} «Σ») X ev := by
  unfold itreeS.trigger ITree.trigger
  rw [SBRed.vis]
  have Hpass :
      (msk X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev)) = true :=
    h.eq
  cases Hmask :
      (msk X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev) ||
        SB.msk_default X (subevent (E := E) (F := crisE.{g+1} «Σ») X ev))
  · simp [Hmask] at Hpass
  · simp [SBRed.ret]

private theorem prophecyA_trans_sandbox_core
    {X : Type (g+2)} (ev : coreE.{g+1} X) :
    ModTr.trans X
        (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
          (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X ev)) =
      trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X ev := by
  rw [sandbox_trigger_pass_eq (E := coreE.{g+1})
    (ProphecyA.mask («Σ» := «Σ»)) ev]
  exact Red.core (R := X) ev

private theorem prophecyA_trans_sandbox_assume (P : iProp «Σ») :
    ModTr.trans EventUnit.{g+1}
        (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
          (trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P))) =
      itreeV_itree (ModTr.handle_Assume P) := by
  rw [sandbox_trigger_pass_eq (E := agE.{g+1} «Σ»)
    (ProphecyA.mask («Σ» := «Σ»)) (agE.Assume P)]
  exact Red.Assume (P := P)

private theorem prophecyA_trans_sandbox_guarantee (P : iProp «Σ») :
    ModTr.trans EventUnit.{g+1}
        (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
          (trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Guarantee P))) =
      itreeV_itree (ModTr.handle_Guarantee P) := by
  rw [sandbox_trigger_pass_eq (E := agE.{g+1} «Σ»)
    (ProphecyA.mask («Σ» := «Σ»)) (agE.Guarantee P)]
  exact Red.Guarantee (P := P)

private theorem prophecyA_trans_sandbox_ret {R : Type u} (x : R) :
    ModTr.trans R (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
        (Ret (E := crisE.{g+1} «Σ») x)) =
      Ret (E := lmodE.{g+1} (GRAUR «Σ»)) x := by
  rw [SBRed.ret]
  exact Red.ret x

private theorem prophecyA_trans_sandbox_smod_core
    (sp : specmap.{g+1} «Σ») {X : Type (g+2)} (ev : coreE.{g+1} X) :
    ModTr.trans X
        (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X ev))) =
      trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X ev := by
  rw [SRed.core (Γ := Γ) (α := α) (β := β) sp ev]
  exact prophecyA_trans_sandbox_core ev

private theorem Own_iRes_singleton_eq_own {A : Type _} [CMRA A] [inG A «Σ»]
    (γ : GName) (a : A) :
    (Own (iRes_singleton («Σ» := «Σ») γ a) : iProp «Σ») = own γ a := by
  rw [Own_eq, own_eq]
  rfl

omit [prophGS «Σ»] in
private theorem raw_vis_ag_cris {X : Type (g+2)} {R : Type u}
    (ev : agE.{g+1} «Σ» X) (ktr : X → itree (crisE.{g+1} «Σ») R) :
    Vis (E := crisE.{g+1} «Σ») (sum1.inl1 ev) ktr =
      itreeS.vis (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») ev ktr := rfl

omit [prophGS «Σ»] in
private theorem raw_vis_call_cris {X : Type (g+2)} {R : Type u}
    (ev : callE.{g+1} X) (ktr : X → itree (crisE.{g+1} «Σ») R) :
    Vis (E := crisE.{g+1} «Σ») (sum1.inr1 (sum1.inl1 ev)) ktr =
      itreeS.vis (E := callE.{g+1}) (F := crisE.{g+1} «Σ») ev ktr := rfl

omit [prophGS «Σ»] in
private theorem raw_vis_pg_cris {X : Type (g+2)} {R : Type u}
    (ev : pgE.{g+1} X) (ktr : X → itree (crisE.{g+1} «Σ») R) :
    Vis (E := crisE.{g+1} «Σ») (sum1.inr1 (sum1.inr1 (sum1.inl1 ev))) ktr =
      itreeS.vis (E := pgE.{g+1}) (F := crisE.{g+1} «Σ») ev ktr := rfl

omit [prophGS «Σ»] in
private theorem raw_vis_core_cris {X : Type (g+2)} {R : Type u}
    (ev : coreE.{g+1} X) (ktr : X → itree (crisE.{g+1} «Σ») R) :
    Vis (E := crisE.{g+1} «Σ») (sum1.inr1 (sum1.inr1 (sum1.inr1 ev))) ktr =
      itreeS.vis (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») ev ktr := rfl

@[rocq_alias ProphIA._take_is_prop]
inductive _take_is_prop (coself : LTreeΣ → Prop) : LTreeΣ → Prop where
  | take_is_prop_ret (retv : Any.t.{g+1}) :
      _take_is_prop coself (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) retv)
  | take_is_prop_tau (itr : LTreeΣ)
      (NEXT : coself itr) :
      _take_is_prop coself (Tau itr)
  | take_is_prop_callE (X : Type (g+2)) (e : callE.{g+1} X)
      (ktr : X → LTreeΣ) (NEXT : ∀ x, coself (ktr x)) :
      _take_is_prop coself
        (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X e ;; ktr x)
  | take_is_prop_stateE (X : Type (g+2)) (e : lstateE.{g+1} (GRAUR «Σ») X)
      (ktr : X → LTreeΣ) (NEXT : ∀ x, coself (ktr x)) :
      _take_is_prop coself
        (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»)) X e ;; ktr x)
  | take_is_prop_choose (X : Type (g+2)) (ktr : X → LTreeΣ)
      (NEXT : ∀ x, coself (ktr x)) :
      _take_is_prop coself
        (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X
          (coreE.Choose X) ;; ktr x)
  | take_is_prop_take (X : Type (g+2)) (ktr : X → LTreeΣ)
      (e : ∃ P : Prop, X = EventProp.{g+1} P)
      (NEXT : ∀ x : X, coself (ktr x)) :
      _take_is_prop coself
        (p <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X
          (coreE.Take X) ;; ktr p)
  | take_is_prop_io (I O : Type (g+2)) (fn : String) (args : O)
      (ktr : I → LTreeΣ) (NEXT : ∀ o : I, coself (ktr o)) :
      _take_is_prop coself
        (o <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) I
          (coreE.IO (O := O) (I := I) fn args) ;; ktr o)

@[rocq_alias ProphIA.take_is_prop]
def take_is_prop : LTreeΣ → Prop := paco1 _take_is_prop Bot1

@[rocq_alias ProphIA.take_is_prop_mon]
theorem take_is_prop_mon : monotone1 (_take_is_prop («Σ» := «Σ»)) := by
  intro itr r r' h le
  cases h with
  | take_is_prop_ret retv =>
      exact _take_is_prop.take_is_prop_ret retv
  | take_is_prop_tau itr NEXT =>
      exact _take_is_prop.take_is_prop_tau itr (le itr NEXT)
  | take_is_prop_callE X e ktr NEXT =>
      exact _take_is_prop.take_is_prop_callE X e ktr (fun x => le (ktr x) (NEXT x))
  | take_is_prop_stateE X e ktr NEXT =>
      exact _take_is_prop.take_is_prop_stateE X e ktr (fun x => le (ktr x) (NEXT x))
  | take_is_prop_choose X ktr NEXT =>
      exact _take_is_prop.take_is_prop_choose X ktr (fun x => le (ktr x) (NEXT x))
  | take_is_prop_take X ktr e NEXT =>
      exact _take_is_prop.take_is_prop_take X ktr e (fun x => le (ktr x) (NEXT x))
  | take_is_prop_io I O fn args ktr NEXT =>
      exact _take_is_prop.take_is_prop_io I O fn args ktr (fun x => le (ktr x) (NEXT x))

@[rocq_alias ProphIA.thread_rel]
def thread_rel (itr_src : LTreeΣ) : Bool × LTreeΣ → Prop
  | (true, itr_tgt) =>
      (∃ (fn : String) (arg : Any.t.{g+1}) (itr_cont : LTreeΣ),
        itr_tgt =
          proph_call_marker.{g+1} fn arg ;;; Tau (Tau itr_cont) ∧
        itr_src = Tau (Tau itr_cont)) ∨
      ∃ (fn : String) (arg : Any.t.{g+1}),
        itr_tgt =
          proph_call_marker.{g+1} fn arg ;;;
            Tau (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny) ∧
        itr_src = Tau (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny)
  | (false, itr_tgt) => itr_src = itr_tgt

@[rocq_alias ProphIA.thread_rel_load]
theorem thread_rel_load {thl_src : List LTreeΣ} {thl_tgt : List (Bool × LTreeΣ)}
    (WF : List.Forall₂ thread_rel thl_src thl_tgt) :
    ∀ n : Nat, ∀ itr_src, thl_src[n]? = some itr_src →
      ∃ bitr_tgt, thl_tgt[n]? = some bitr_tgt ∧ thread_rel itr_src bitr_tgt := by
  induction WF with
  | nil =>
      intro n itr_src hget
      cases n <;> simp at hget
  | cons hrel _ ih =>
      intro n itr_src hget
      cases n with
      | zero =>
          simp at hget
          subst itr_src
          exact ⟨_, by simp, hrel⟩
      | succ n =>
          simp at hget
          rcases ih n itr_src hget with ⟨bitr_tgt, htgt, hrel'⟩
          exact ⟨bitr_tgt, by simp [htgt], hrel'⟩

@[rocq_alias ProphIA.take_is_prop_load]
theorem take_is_prop_load {thl : List LTreeΣ}
    (WF : List.Forall take_is_prop thl) :
    ∀ n : Nat, ∀ itr, thl[n]? = some itr → take_is_prop itr := by
  intro n itr hget
  exact (List.forall_iff_forall_mem.mp WF) itr (List.mem_of_getElem? hget)

@[rocq_alias ProphIA.take_is_prop_bind]
theorem take_is_prop_bind (itr : LTreeΣ) (ktr : Any.t.{g+1} → LTreeΣ)
    (F : take_is_prop itr)
    (S : ∀ x, take_is_prop (ktr x)) :
    take_is_prop (ITree.bind itr ktr) := by
  let rel : LTreeΣ → Prop :=
    fun t => ∃ itr0, t = ITree.bind itr0 ktr ∧ take_is_prop itr0
  have hmain : rel <1= take_is_prop := by
    change rel <1= paco1 _take_is_prop Bot1
    apply paco1_acc _take_is_prop rel Bot1
    intro rr hbase hco t ht
    rcases ht with ⟨itr0, rfl, hF⟩
    have hstep := paco1_unfold _take_is_prop take_is_prop_mon Bot1 itr0 hF
    cases hstep with
    | take_is_prop_ret retv =>
        rw [itreeS.bind_ret_l]
        exact paco1_mon _take_is_prop (ktr retv) Bot1 rr (S retv) hbase
    | take_is_prop_tau itr1 NEXT =>
        rw [itreeS.bind_tau]
        apply paco1_fold
        apply _take_is_prop.take_is_prop_tau
        cases NEXT with
        | inl hp =>
            exact Or.inr (hco _ ⟨itr1, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | take_is_prop_callE X e ktr0 NEXT =>
        rw [itreeS.bind_bind]
        apply paco1_fold
        apply _take_is_prop.take_is_prop_callE
        intro x
        cases NEXT x with
        | inl hp =>
            exact Or.inr (hco _ ⟨ktr0 x, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | take_is_prop_stateE X e ktr0 NEXT =>
        rw [itreeS.bind_bind]
        apply paco1_fold
        apply _take_is_prop.take_is_prop_stateE
        intro x
        cases NEXT x with
        | inl hp =>
            exact Or.inr (hco _ ⟨ktr0 x, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | take_is_prop_choose X ktr0 NEXT =>
        rw [itreeS.bind_bind]
        apply paco1_fold
        apply _take_is_prop.take_is_prop_choose
        intro x
        cases NEXT x with
        | inl hp =>
            exact Or.inr (hco _ ⟨ktr0 x, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | take_is_prop_take X ktr0 e NEXT =>
        rw [itreeS.bind_bind]
        apply paco1_fold
        apply _take_is_prop.take_is_prop_take X (fun x => ITree.bind (ktr0 x) ktr) e
        intro x
        cases NEXT x with
        | inl hp =>
            exact Or.inr (hco _ ⟨ktr0 x, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | take_is_prop_io I O fn args ktr0 NEXT =>
        rw [itreeS.bind_bind]
        apply paco1_fold
        apply _take_is_prop.take_is_prop_io
        intro x
        cases NEXT x with
        | inl hp =>
            exact Or.inr (hco _ ⟨ktr0 x, rfl, hp⟩)
        | inr hbot =>
            cases hbot
  exact hmain _ ⟨itr, rfl, F⟩

@[rocq_alias ProphIA.stream_app]
def stream_app {A : Type u} (pref : List A) (s : stream A) : stream A :=
  list_stream_app pref s

@[rocq_alias ProphIA.stream_firstn]
def stream_firstn {A : Type u} (i : Nat) (s : stream A) : List A :=
  stake i s

@[rocq_alias ProphIA.nth]
def nth {A : Type u} (x : stream A) (i : Nat) : A :=
  x !.! i

private theorem firstn_eq_reverse_stake {A : Type u} (s : stream A) :
    ∀ n, Prophecy.firstn (fun i => s !.! i) n = (stake n s).reverse
  | 0 => rfl
  | n + 1 => by
      calc
        Prophecy.firstn (fun i => s !.! i) (n + 1) =
            s !.! n :: Prophecy.firstn (fun i => s !.! i) n := rfl
        _ = s !.! n :: (stake n s).reverse := by
          rw [firstn_eq_reverse_stake s n]
        _ = (stake n s ++ [s !.! n]).reverse := by
          simp
        _ = (stake (n + 1) s).reverse := by
          rw [stake_S]

private theorem stake_stream_app_take {A : Type u} (n : Nat) (l : List A) (x : stream A)
    (LE : n ≤ l.length) :
    stake n (stream_app l x) = l.take n := by
  induction n generalizing l with
  | zero =>
      rfl
  | succ n ih =>
      cases l with
      | nil =>
          cases Nat.not_succ_le_zero n LE
      | cons hd tl =>
          have LEtl : n ≤ tl.length := Nat.succ_le_succ_iff.mp LE
          simp [stream_app, list_stream_app, stake, shead, stail, scons]
          simpa [stream_app] using ih tl LEtl

@[rocq_alias ProphIA.firstn_reverse]
theorem firstn_reverse {A : Type u} (n : Nat) (l : List A) (x : stream A)
    (LE : n ≤ l.length) :
    Prophecy.firstn (fun i => nth (stream_app l x) i) n = (l.take n).reverse := by
  unfold nth
  rw [firstn_eq_reverse_stake]
  rw [stake_stream_app_take n l x LE]

@[rocq_alias ProphIA.firstn_length]
theorem firstn_length {A : Type u} (l : List A) (x : stream A) :
    Prophecy.firstn (fun i => nth (stream_app l x) i) l.length = l.reverse := by
  rw [firstn_reverse (LE := Nat.le_refl l.length)]
  simp

@[rocq_alias ProphIA.stream_app_cons]
theorem stream_app_cons {A : Type u} (l : List A) (a : A) (x : stream A) :
    stream_app l (scons a x) = stream_app (l ++ [a]) x := by
  unfold stream_app
  induction l with
  | nil =>
      simp [list_stream_app]
  | cons h t ih =>
      simp [list_stream_app, ih]

@[rocq_alias ProphIA.consistent_sany]
def consistent_sany (Pr : Prophecy.t.{g}) (sl : List SAny.t.{g})
    (p : Pr.Pro) : Prop :=
  ∃ l : List Pr.Obs,
    sl = List.map SAny.upcast l ∧ Pr.consistent l p

@[rocq_alias ProphIA.stream_map]
def stream_map {A : Type u} {B : Type v} (f : A → B) (x : stream A) : stream B :=
  ⟨fun n => f (x !.! n)⟩

private theorem stream_map_scons {A : Type u} {B : Type v} (f : A → B)
    (a : A) (x : stream A) :
    stream_map f (scons a x) = scons (f a) (stream_map f x) := by
  apply stream_ext
  intro n
  cases n <;> rfl

private theorem list_map_sany_upcast_inj {A : sType.{g}}
    {l₁ l₂ : List A} (H : List.map SAny.upcast l₁ = List.map SAny.upcast l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ <;> simp at H ⊢
  | cons h t ih =>
      cases l₂ with
      | nil =>
          simp at H
      | cons h' t' =>
          simp at H
          rcases H with ⟨Hhd, Htl⟩
          have Hhd' : h = h' := by
            have Hdown := congrArg (SAny.downcast (T := A)) Hhd
            simp [SAny.upcast_downcast] at Hdown
            exact Hdown
          subst h'
          simp [ih Htl]

private theorem firstn_resolved_cons (Pr : Prophecy.t.{g})
    (obs_seq : List Pr.Obs) (obs : Pr.Obs) (obs_str : stream Pr.Obs) :
    Prophecy.firstn
        (fun i => nth
          (stream_app (List.map SAny.upcast obs_seq |>.reverse)
            (stream_map SAny.upcast (scons obs obs_str))) i)
        (List.length (List.map SAny.upcast (obs :: obs_seq)).reverse) =
      List.map SAny.upcast (obs :: obs_seq) := by
  rw [stream_map_scons]
  rw [stream_app_cons]
  have hlist :
      (List.map SAny.upcast obs_seq).reverse ++ [SAny.upcast obs] =
        (List.map SAny.upcast (obs :: obs_seq)).reverse := by
    simp
  rw [hlist]
  rw [firstn_length]
  simp

@[rocq_alias ProphIA.consistent_sany_equiv]
theorem consistent_sany_equiv (t : Prophecy.t.{g})
    (obs_seq : Nat → t.Obs) (p : t.Pro)
    (COV : ∀ i, t.consistent (Prophecy.firstn obs_seq i) p) :
    ∀ i,
      ∃ l,
        List.map SAny.upcast l = Prophecy.firstn (fun n => (obs_seq n)↑↑) i ∧
        t.consistent l p := by
  intro i
  refine ⟨Prophecy.firstn obs_seq i, ?_, COV i⟩
  induction i with
  | zero =>
      rfl
  | succ i ih =>
      simp [Prophecy.firstn, ih]

variable (md : Mod.t.{g+1} «Σ») (Hreal : real_mod md) (mn : String)

def proph_newI : Any.t.{g+1} → LTreeΣ :=
  ModTr.trans_fnsem
    (SB.sandbox_body
      (ProphecyI.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, ProphecyI.«new» («Σ» := «Σ»))))

def proph_resolveI : Any.t.{g+1} → LTreeΣ :=
  ModTr.trans_fnsem
    (SB.sandbox_body
      (ProphecyI.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, ProphecyI.resolve («Σ» := «Σ»))))

def proph_closeI : Any.t.{g+1} → LTreeΣ :=
  ModTr.trans_fnsem
    (SB.sandbox_body
      (ProphecyI.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (none, ProphecyI.close («Σ» := «Σ»))))

def proph_newA (sp : specmap.{g+1} «Σ») : Any.t.{g+1} → LTreeΣ :=
  ModTr.trans_fnsem
    (SB.sandbox_body
      (ProphecyA.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (ProphecyA.new_spec («Σ» := «Σ»)),
            fbody_trivial («Σ» := «Σ»))))

def proph_resolveA (sp : specmap.{g+1} «Σ») : Any.t.{g+1} → LTreeΣ :=
  ModTr.trans_fnsem
    (SB.sandbox_body
      (ProphecyA.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)),
            fbody_trivial («Σ» := «Σ»))))

def proph_closeA (sp : specmap.{g+1} «Σ») : Any.t.{g+1} → LTreeΣ :=
  ModTr.trans_fnsem
    (SB.sandbox_body
      (ProphecyA.mask («Σ» := «Σ»),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (ProphecyA.close_spec («Σ» := «Σ»)),
            fbody_trivial («Σ» := «Σ»))))

def cris_sget (key : key) : Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1} :=
  itreeV_itree
    (ModTr.handle_crisE (T := Any.t.{g+1})
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet key)))

def cris_sput (key : key) (a : Any.t.{g+1}) :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) EventUnit.{g+1} :=
  itreeV_itree
    (ModTr.handle_crisE (T := EventUnit.{g+1})
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut key a)))

def cris_guarantee (iP : iProp «Σ») :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) EventUnit.{g+1} :=
  itreeV_itree
    (ModTr.handle_crisE (T := EventUnit.{g+1})
      (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (agE.Guarantee iP)))

def cris_assumeRes (r : GRAUR «Σ») :
    Citree.{g+1} (lmodE.{g+1} (GRAUR «Σ»)) EventUnit.{g+1} :=
  itreeV_itree
    (ModTr.handle_crisE (T := EventUnit.{g+1})
      (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (agE.AssumeRes r)))

@[rocq_alias ProphIA._wf_sim]
inductive _wf_sim
    (coself : LTreeΣ → Bool × LTreeΣ → Prop) :
    LTreeΣ → Bool × LTreeΣ → Prop where
  | wf_ret (retv : Any.t.{g+1}) :
      _wf_sim coself
        (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) retv)
        (false, Ret (E := lmodE.{g+1} (GRAUR «Σ»)) retv)
  | wf_tau (itr_src itr_tgt : LTreeΣ)
      (NEXT : coself itr_src (false, itr_tgt)) :
      _wf_sim coself (Tau itr_src) (false, Tau itr_tgt)
  | wf_coreE (X : Type (g+2)) (e : coreE.{g+1} X)
      (ktr_src ktr_tgt : X → LTreeΣ)
      (NEXT : ∀ x, coself (ktr_src x) (false, ktr_tgt x)) :
      _wf_sim coself
        (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X e ;; ktr_src x)
        (false,
          x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X e ;; ktr_tgt x)
  | wf_callE (X : Type (g+2)) (e : callE.{g+1} X)
      (ktr_src ktr_tgt : X → LTreeΣ)
      (NEXT : ∀ x, coself (ktr_src x) (false, ktr_tgt x)) :
      _wf_sim coself
        (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X e ;; ktr_src x)
        (false,
          x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X e ;; ktr_tgt x)
  | wf_prophecy_new (sp : specmap.{g+1} «Σ») (arg : Any.t.{g+1})
      (ktr_src ktr_tgt : Any.t.{g+1} → LTreeΣ)
      (NEXT : coself (ktr_src unitAny) (false, ktr_tgt unitAny)) :
      _wf_sim coself
        (x <- proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
          («Σ» := «Σ») sp arg ;; ktr_src x)
        (true,
          proph_call_marker.{g+1} (fn_name (Prophecy.«new».{g} mn)) arg ;;;
          x <- proph_newI (Γ := Γ) (α := α) (β := β) (τ := τ)
            («Σ» := «Σ») arg ;; ktr_tgt x)
  | wf_prophecy_resolve (sp : specmap.{g+1} «Σ») (arg : Any.t.{g+1})
      (ktr_src ktr_tgt : Any.t.{g+1} → LTreeΣ)
      (NEXT : coself (ktr_src unitAny) (false, ktr_tgt unitAny)) :
      _wf_sim coself
        (x <- proph_resolveA (Γ := Γ) (α := α) (β := β) (τ := τ)
          («Σ» := «Σ») sp arg ;; ktr_src x)
        (true,
          proph_call_marker.{g+1} (fn_name (Prophecy.resolve.{g} mn)) arg ;;;
          x <- proph_resolveI (Γ := Γ) (α := α) (β := β) (τ := τ)
            («Σ» := «Σ») arg ;; ktr_tgt x)
  | wf_prophecy_close (sp : specmap.{g+1} «Σ») (arg : Any.t.{g+1})
      (ktr_src ktr_tgt : Any.t.{g+1} → LTreeΣ)
      (NEXT : coself (ktr_src unitAny) (false, ktr_tgt unitAny)) :
      _wf_sim coself
        (x <- proph_closeA (Γ := Γ) (α := α) (β := β) (τ := τ)
          («Σ» := «Σ») sp arg ;; ktr_src x)
        (true,
          proph_call_marker.{g+1} (fn_name (Prophecy.close.{g} mn)) arg ;;;
          x <- proph_closeI (Γ := Γ) (α := α) (β := β) (τ := τ)
            («Σ» := «Σ») arg ;; ktr_tgt x)
  | wf_sget (key : key) (ktr_src ktr_tgt : Any.t.{g+1} → LTreeΣ)
      (NEXT : ∀ x, coself (ktr_src x) (false, ktr_tgt x)) :
      _wf_sim coself
        (x <- cris_sget («Σ» := «Σ») key ;; ktr_src x)
        (false, x <- cris_sget («Σ» := «Σ») key ;; ktr_tgt x)
  | wf_sput (key : key) (a : Any.t.{g+1})
      (ktr_src ktr_tgt : EventUnit.{g+1} → LTreeΣ)
      (NEXT : coself (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit)) :
      _wf_sim coself
        (x <- cris_sput («Σ» := «Σ») key a ;; ktr_src x)
        (false, x <- cris_sput («Σ» := «Σ») key a ;; ktr_tgt x)
  | wf_Guarantee (iP : iProp «Σ»)
      (ktr_src ktr_tgt : EventUnit.{g+1} → LTreeΣ)
      (NEXT : coself (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit)) :
      _wf_sim coself
        (x <- cris_guarantee («Σ» := «Σ») iP ;; ktr_src x)
        (false, x <- cris_guarantee («Σ» := «Σ») iP ;; ktr_tgt x)
  | wf_AssumePrecise (r : GRAUR «Σ»)
      (ktr_src ktr_tgt : EventUnit.{g+1} → LTreeΣ)
      (NEXT : coself (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit)) :
      _wf_sim coself
        (x <- cris_assumeRes («Σ» := «Σ») r ;; ktr_src x)
        (false, x <- cris_assumeRes («Σ» := «Σ») r ;; ktr_tgt x)

@[rocq_alias ProphIA.wf_sim]
def wf_sim : LTreeΣ → Bool × LTreeΣ → Prop :=
  paco2 (_wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) (mn := mn)) Bot2

@[rocq_alias ProphIA.wf_sim_mon]
theorem wf_sim_mon :
    monotone2 (_wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      (mn := mn)) := by
  intro itr_src bitr_tgt r r' h le
  cases h with
  | wf_ret retv =>
      exact _wf_sim.wf_ret retv
  | wf_tau itr_src itr_tgt NEXT =>
      exact _wf_sim.wf_tau itr_src itr_tgt (le itr_src (false, itr_tgt) NEXT)
  | wf_coreE X e ktr_src ktr_tgt NEXT =>
      exact _wf_sim.wf_coreE X e ktr_src ktr_tgt
        (fun x => le (ktr_src x) (false, ktr_tgt x) (NEXT x))
  | wf_callE X e ktr_src ktr_tgt NEXT =>
      exact _wf_sim.wf_callE X e ktr_src ktr_tgt
        (fun x => le (ktr_src x) (false, ktr_tgt x) (NEXT x))
  | wf_prophecy_new sp arg ktr_src ktr_tgt NEXT =>
      exact _wf_sim.wf_prophecy_new (mn := mn) sp arg ktr_src ktr_tgt
        (le (ktr_src unitAny) (false, ktr_tgt unitAny) NEXT)
  | wf_prophecy_resolve sp arg ktr_src ktr_tgt NEXT =>
      exact _wf_sim.wf_prophecy_resolve (mn := mn) sp arg ktr_src ktr_tgt
        (le (ktr_src unitAny) (false, ktr_tgt unitAny) NEXT)
  | wf_prophecy_close sp arg ktr_src ktr_tgt NEXT =>
      exact _wf_sim.wf_prophecy_close (mn := mn) sp arg ktr_src ktr_tgt
        (le (ktr_src unitAny) (false, ktr_tgt unitAny) NEXT)
  | wf_sget key ktr_src ktr_tgt NEXT =>
      exact _wf_sim.wf_sget key ktr_src ktr_tgt
        (fun x => le (ktr_src x) (false, ktr_tgt x) (NEXT x))
  | wf_sput key a ktr_src ktr_tgt NEXT =>
      exact _wf_sim.wf_sput key a ktr_src ktr_tgt
        (le (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit) NEXT)
  | wf_Guarantee iP ktr_src ktr_tgt NEXT =>
      exact _wf_sim.wf_Guarantee iP ktr_src ktr_tgt
        (le (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit) NEXT)
  | wf_AssumePrecise r ktr_src ktr_tgt NEXT =>
      exact _wf_sim.wf_AssumePrecise r ktr_src ktr_tgt
        (le (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit) NEXT)

@[rocq_alias ProphIA.thread_list_load_relation]
theorem thread_list_load_relation {thl_src : List LTreeΣ} {thl_tgt : List (Bool × LTreeΣ)}
    (WF : List.Forall₂
      (wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      thl_src thl_tgt) :
    ∀ n : Nat, ∀ itr_src, thl_src[n]? = some itr_src →
      ∃ itr_tgt, thl_tgt[n]? = some itr_tgt ∧
        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
          itr_src itr_tgt := by
  induction WF with
  | nil =>
      intro n itr_src hget
      cases n <;> simp at hget
  | cons hrel _ ih =>
      intro n itr_src hget
      cases n with
      | zero =>
          simp at hget
          subst itr_src
          exact ⟨_, by simp, hrel⟩
      | succ n =>
          simp at hget
          rcases ih n itr_src hget with ⟨itr_tgt, htgt, hrel'⟩
          exact ⟨itr_tgt, by simp [htgt], hrel'⟩

@[rocq_alias ProphIA.wf_sim_bind]
theorem wf_sim_bind (itrs itrt : LTreeΣ)
    (ktrs ktrt : Any.t.{g+1} → LTreeΣ)
    (L1 : wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
      itrs (false, itrt))
    (L2 : ∀ x, wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
      (ktrs x) (false, ktrt x)) :
    wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
      (ITree.bind itrs ktrs) (false, ITree.bind itrt ktrt) := by
  let gf :=
    _wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) (mn := mn)
  let rel : LTreeΣ → Bool × LTreeΣ → Prop :=
    fun src tgt =>
      ∃ src0 tgt0, src = ITree.bind src0 ktrs ∧
        tgt = (false, ITree.bind tgt0 ktrt) ∧
        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
          src0 (false, tgt0)
  have hmain : rel <2= wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn := by
    change rel <2= paco2 gf Bot2
    apply paco2_acc gf rel Bot2
    intro rr hbase hco src tgt hrel
    rcases hrel with ⟨src0, tgt0, rfl, rfl, hsim⟩
    change paco2 gf Bot2 src0 (false, tgt0) at hsim
    have hstep := paco2_unfold gf
      (wf_sim_mon (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (mn := mn))
      Bot2 src0 (false, tgt0) hsim
    cases hstep with
    | wf_ret retv =>
        rw [itreeS.bind_ret_l, itreeS.bind_ret_l]
        exact paco2_mon gf (ktrs retv) (false, ktrt retv) Bot2 rr (L2 retv) hbase
    | wf_tau src1 tgt1 NEXT =>
        rw [itreeS.bind_tau, itreeS.bind_tau]
        apply paco2_fold
        apply _wf_sim.wf_tau
        cases NEXT with
        | inl hp =>
            exact Or.inr (hco _ _ ⟨src1, tgt1, rfl, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | wf_coreE X e ksrc ktgt NEXT =>
        rw [itreeS.bind_bind, itreeS.bind_bind]
        apply paco2_fold
        apply _wf_sim.wf_coreE
        intro x
        cases NEXT x with
        | inl hp =>
            exact Or.inr (hco _ _ ⟨ksrc x, ktgt x, rfl, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | wf_callE X e ksrc ktgt NEXT =>
        rw [itreeS.bind_bind, itreeS.bind_bind]
        apply paco2_fold
        apply _wf_sim.wf_callE
        intro x
        cases NEXT x with
        | inl hp =>
            exact Or.inr (hco _ _ ⟨ksrc x, ktgt x, rfl, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | wf_sget key ksrc ktgt NEXT =>
        rw [itreeS.bind_bind, itreeS.bind_bind]
        apply paco2_fold
        apply _wf_sim.wf_sget
        intro x
        cases NEXT x with
        | inl hp =>
            exact Or.inr (hco _ _ ⟨ksrc x, ktgt x, rfl, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | wf_sput key a ksrc ktgt NEXT =>
        rw [itreeS.bind_bind, itreeS.bind_bind]
        apply paco2_fold
        apply _wf_sim.wf_sput
        cases NEXT with
        | inl hp =>
            exact Or.inr (hco _ _ ⟨ksrc PUnit.unit, ktgt PUnit.unit, rfl, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | wf_Guarantee iP ksrc ktgt NEXT =>
        rw [itreeS.bind_bind, itreeS.bind_bind]
        apply paco2_fold
        apply _wf_sim.wf_Guarantee
        cases NEXT with
        | inl hp =>
            exact Or.inr (hco _ _ ⟨ksrc PUnit.unit, ktgt PUnit.unit, rfl, rfl, hp⟩)
        | inr hbot =>
            cases hbot
    | wf_AssumePrecise r ksrc ktgt NEXT =>
        rw [itreeS.bind_bind, itreeS.bind_bind]
        apply paco2_fold
        apply _wf_sim.wf_AssumePrecise
        cases NEXT with
        | inl hp =>
          exact Or.inr (hco _ _ ⟨ksrc PUnit.unit, ktgt PUnit.unit, rfl, rfl, hp⟩)
        | inr hbot =>
            cases hbot
  exact hmain _ _ ⟨itrs, itrt, rfl, rfl, L1⟩

omit [prophGS «Σ»] in
private theorem take_is_prop_sget_bind (rr : LTreeΣ → Prop)
    (key : key) (ktr : Any.t.{g+1} → LTreeΣ)
    (NEXT : ∀ x, upaco1 _take_is_prop rr (ktr x)) :
    paco1 _take_is_prop rr
      (x <- itreeV_itree (ModTr.handle_pgE Any.t.{g+1} (pgE.SGet key)) ;; ktr x) := by
  unfold ModTr.handle_pgE ModTr.get_kv
  unfold itreeV_itree
  rw [itreeS.bind_bind]
  apply paco1_fold
  apply _take_is_prop.take_is_prop_stateE
  intro st
  simp only [itreeS.bind_ret_l]
  exact NEXT _

omit [prophGS «Σ»] in
private theorem take_is_prop_sput_bind (rr : LTreeΣ → Prop)
    (key : key) (a : Any.t.{g+1})
    (ktr : EventUnit.{g+1} → LTreeΣ)
    (NEXT : upaco1 _take_is_prop rr (ktr PUnit.unit)) :
    paco1 _take_is_prop rr
      (x <- itreeV_itree (ModTr.handle_pgE EventUnit.{g+1} (pgE.SPut key a)) ;;
        ktr x) := by
  unfold ModTr.handle_pgE ModTr.put_kv
  unfold itreeV_itree
  rw [itreeS.bind_bind]
  apply paco1_fold
  apply _take_is_prop.take_is_prop_stateE
  intro st
  apply Or.inl
  apply paco1_fold
  apply _take_is_prop.take_is_prop_stateE
  intro u
  cases u
  exact NEXT

omit [prophGS «Σ»] in
private theorem take_is_prop_put_res_bind (rr : LTreeΣ → Prop) (mr : GRAUR «Σ»)
    (ktr : EventUnit.{g+1} → LTreeΣ)
    (NEXT : upaco1 _take_is_prop rr (ktr PUnit.unit)) :
    paco1 _take_is_prop rr (x <- ModTr.put_res mr ;; ktr x) := by
  unfold ModTr.put_res
  rw [itreeS.bind_bind]
  apply paco1_fold
  apply _take_is_prop.take_is_prop_stateE
  intro st
  apply Or.inl
  apply paco1_fold
  apply _take_is_prop.take_is_prop_stateE
  intro u
  cases u
  exact NEXT

omit [prophGS «Σ»] in
private theorem take_is_prop_assumeRes_bind (rr : LTreeΣ → Prop) (r : GRAUR «Σ»)
    (ktr : EventUnit.{g+1} → LTreeΣ)
    (NEXT : upaco1 _take_is_prop rr (ktr PUnit.unit)) :
    paco1 _take_is_prop rr (x <- itreeV_itree (ModTr.handle_AssumeRes r) ;; ktr x) := by
  unfold ModTr.handle_AssumeRes ModTr.get_res
  unfold itreeV_itree
  rw [itreeS.bind_bind]
  apply paco1_fold
  apply _take_is_prop.take_is_prop_stateE
  intro st
  apply Or.inl
  rw [itreeS.bind_bind]
  unfold assume
  rw [itreeS.bind_bind]
  apply paco1_fold
  apply _take_is_prop.take_is_prop_take
  · exact ⟨✓ (r • st.2), rfl⟩
  · intro h
    apply Or.inl
    simp only [itreeS.bind_ret_l]
    exact take_is_prop_put_res_bind rr (r • st.2) ktr NEXT

omit [prophGS «Σ»] in
private theorem take_is_prop_guarantee_bind (rr : LTreeΣ → Prop) (iP : iProp «Σ»)
    (ktr : EventUnit.{g+1} → LTreeΣ)
    (NEXT : upaco1 _take_is_prop rr (ktr PUnit.unit)) :
    paco1 _take_is_prop rr (x <- itreeV_itree (ModTr.handle_Guarantee iP) ;; ktr x) := by
  unfold ModTr.handle_Guarantee ModTr.get_res
  unfold itreeV_itree
  rw [itreeS.bind_bind]
  apply paco1_fold
  apply _take_is_prop.take_is_prop_stateE
  intro st
  apply Or.inl
  rw [itreeS.bind_bind]
  apply paco1_fold
  apply _take_is_prop.take_is_prop_choose
  intro mr'
  apply Or.inl
  rw [itreeS.bind_bind]
  unfold guarantee
  rw [itreeS.bind_bind]
  apply paco1_fold
  apply _take_is_prop.take_is_prop_choose
  intro h
  apply Or.inl
  simp only [itreeS.bind_ret_l]
  exact take_is_prop_put_res_bind rr mr' ktr NEXT

omit [prophGS «Σ»] in
private theorem trans_sandbox_take_is_prop
    (msk : emask.{g+1} «Σ») (bd : fbody.{g+1} «Σ»)
    (Hmsk : (∀ P : iProp «Σ»,
      msk EventUnit.{g+1}
        (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
          EventUnit.{g+1} (agE.Assume P)) = false) ∧
      ∀ X : Type (g+2),
        msk X (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
          X (coreE.Take X)) = true →
          ∃ P : Prop, X = EventProp.{g+1} P)
    (args : Any.t.{g+1}) :
    take_is_prop (ModTr.trans_fnsem (SB.sandbox_body (msk, bd)) args) := by
  unfold ModTr.trans_fnsem SB.sandbox_body
  let rel : LTreeΣ → Prop :=
    fun src => ∃ itr : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1},
      src = ModTr.trans Any.t.{g+1} (SB.sandbox msk itr)
  have hmain : rel <1= take_is_prop := by
    change rel <1= paco1 _take_is_prop Bot1
    apply paco1_acc _take_is_prop rel Bot1
    intro rr hbase hco src hrel
    rcases hrel with ⟨itr, rfl⟩
    cases hobs : observe itr with
    | RetF retv =>
        have hitr : itr = Ret retv := by
          rw [itree_eta itr, hobs]
          rfl
        rw [hitr, SBRed.ret, Red.ret]
        apply paco1_fold
        exact _take_is_prop.take_is_prop_ret retv
    | TauF itr' =>
        have hitr : itr = Tau itr' := by
          rw [itree_eta itr, hobs]
          rfl
        rw [hitr, SBRed.tau, Red.tau]
        apply paco1_fold
        apply _take_is_prop.take_is_prop_tau
        exact Or.inr (hco _ ⟨itr', rfl⟩)
    | VisF ev k =>
        have hitr : itr = Vis ev k := by
          rw [itree_eta itr, hobs]
          rfl
        rw [hitr, SBRed.vis]
        by_cases hallow : (msk _ ev || SB.msk_default _ ev) = true
        · rw [hallow, Bool.cond_true]
          cases ev with
          | inl1 ag =>
              cases ag with
              | Assume P =>
                  have hm : msk EventUnit.{g+1}
                      (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
                        EventUnit.{g+1} (agE.Assume P)) = false := Hmsk.1 P
                  have hm' : msk EventUnit.{g+1} (sum1.inl1 (agE.Assume P)) = false := by
                    simpa [subevent_ag_cris_eq] using hm
                  rw [SB.msk_default, hm'] at hallow
                  cases hallow
              | AssumeRes r =>
                  rw [raw_vis_ag_cris, vis_trigger, Red.bind, Red.AssumeRes]
                  exact take_is_prop_assumeRes_bind rr r
                    (fun x => ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                    (Or.inr (hco _ ⟨k PUnit.unit, rfl⟩))
              | Guarantee P =>
                  rw [raw_vis_ag_cris, vis_trigger, Red.bind, Red.Guarantee]
                  exact take_is_prop_guarantee_bind rr P
                    (fun x => ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                    (Or.inr (hco _ ⟨k PUnit.unit, rfl⟩))
          | inr1 rest =>
              cases rest with
              | inl1 call =>
                  cases call with
                  | Call fn arg =>
                      rw [raw_vis_call_cris, vis_trigger, Red.bind, Red.call]
                      apply paco1_fold
                      apply _take_is_prop.take_is_prop_callE
                      intro x
                      exact Or.inr (hco _ ⟨k x, rfl⟩)
                  | Spawn fn arg =>
                      rw [raw_vis_call_cris, vis_trigger, Red.bind, Red.spawn]
                      apply paco1_fold
                      apply _take_is_prop.take_is_prop_callE
                      intro x
                      exact Or.inr (hco _ ⟨k x, rfl⟩)
                  | Yield tid =>
                      rw [raw_vis_call_cris, vis_trigger, Red.bind, Red.yield]
                      apply paco1_fold
                      apply _take_is_prop.take_is_prop_callE
                      intro x
                      exact Or.inr (hco _ ⟨k x, rfl⟩)
                  | GetTid =>
                      rw [raw_vis_call_cris, vis_trigger, Red.bind, Red.call]
                      apply paco1_fold
                      apply _take_is_prop.take_is_prop_callE
                      intro x
                      exact Or.inr (hco _ ⟨k x, rfl⟩)
              | inr1 rest2 =>
                  cases rest2 with
                  | inl1 pg =>
                      cases pg with
                      | SPut key a =>
                          rw [raw_vis_pg_cris, vis_trigger, Red.bind, Red.pg]
                          exact take_is_prop_sput_bind rr key a
                            (fun x => ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                            (Or.inr (hco _ ⟨k PUnit.unit, rfl⟩))
                      | SGet key =>
                          rw [raw_vis_pg_cris, vis_trigger, Red.bind, Red.pg]
                          exact take_is_prop_sget_bind rr key
                            (fun x => ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                            (fun x => Or.inr (hco _ ⟨k x, rfl⟩))
                  | inr1 core =>
                      rw [raw_vis_core_cris, vis_trigger, Red.bind, Red.core]
                      cases core with
                      | Choose X =>
                          apply paco1_fold
                          apply _take_is_prop.take_is_prop_choose
                          intro x
                          exact Or.inr (hco _ ⟨k x, rfl⟩)
                      | Take =>
                          rename_i X
                          have hprop : ∃ P : Prop, X = EventProp.{g+1} P := by
                            cases hm :
                                msk X
                                  (sum1.inr1 (sum1.inr1 (sum1.inr1 (coreE.Take X)))) with
                            | true =>
                                exact Hmsk.2 X (by simpa [subevent_core_cris_eq] using hm)
                            | false =>
                                by_cases hx : ∃ P : Prop, X = EventProp.{g+1} P
                                · exact hx
                                · simp [SB.msk_default, hm, hx] at hallow
                          rcases hprop with ⟨P, rfl⟩
                          apply paco1_fold
                          apply _take_is_prop.take_is_prop_take
                          · exact ⟨P, rfl⟩
                          · intro x
                            exact Or.inr (hco _ ⟨k x, rfl⟩)
                      | IO fn args =>
                          apply paco1_fold
                          apply _take_is_prop.take_is_prop_io
                          intro x
                          exact Or.inr (hco _ ⟨k x, rfl⟩)
        · have hdeny : (msk _ ev || SB.msk_default _ ev) = false :=
            Bool.eq_false_of_not_eq_true hallow
          rw [hdeny, Bool.cond_false]
          rw [vis_trigger, Red.bind, Red.core]
          apply paco1_fold
          apply _take_is_prop.take_is_prop_take
          · exact ⟨False, rfl⟩
          · intro x
            exact False.elim x.down.down
  exact hmain _ ⟨bd args, rfl⟩

private theorem trans_sandbox_wf_sim (mn : String)
    (msk : emask.{g+1} «Σ») (bd : fbody.{g+1} «Σ»)
    (Hmsk : (∀ P : iProp «Σ»,
      msk EventUnit.{g+1}
        (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
          EventUnit.{g+1} (agE.Assume P)) = false) ∧
      ∀ X : Type (g+2),
        msk X (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
          X (coreE.Take X)) = true →
          ∃ P : Prop, X = EventProp.{g+1} P)
    (args : Any.t.{g+1}) :
    wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
      (ModTr.trans_fnsem (SB.sandbox_body (msk, bd)) args)
      (false, ModTr.trans_fnsem (SB.sandbox_body (msk, bd)) args) := by
  unfold ModTr.trans_fnsem SB.sandbox_body
  let gf :=
    _wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) (mn := mn)
  let rel : LTreeΣ → Bool × LTreeΣ → Prop :=
    fun src tgt => ∃ itr : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1},
      src = ModTr.trans Any.t.{g+1} (SB.sandbox msk itr) ∧
      tgt = (false, ModTr.trans Any.t.{g+1} (SB.sandbox msk itr))
  have hmain : rel <2= wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn := by
    change rel <2= paco2 gf Bot2
    apply paco2_acc gf rel Bot2
    intro rr hbase hco src tgt hrel
    rcases hrel with ⟨itr, rfl, rfl⟩
    cases hobs : observe itr with
    | RetF retv =>
        have hitr : itr = Ret retv := by
          rw [itree_eta itr, hobs]
          rfl
        rw [hitr, SBRed.ret, Red.ret]
        apply paco2_fold
        exact _wf_sim.wf_ret retv
    | TauF itr' =>
        have hitr : itr = Tau itr' := by
          rw [itree_eta itr, hobs]
          rfl
        rw [hitr, SBRed.tau, Red.tau]
        apply paco2_fold
        apply _wf_sim.wf_tau
        exact Or.inr (hco _ _ ⟨itr', rfl, rfl⟩)
    | VisF ev k =>
        have hitr : itr = Vis ev k := by
          rw [itree_eta itr, hobs]
          rfl
        rw [hitr, SBRed.vis]
        by_cases hallow : (msk _ ev || SB.msk_default _ ev) = true
        · rw [hallow, Bool.cond_true]
          cases ev with
          | inl1 ag =>
              cases ag with
              | Assume P =>
                  have hm : msk EventUnit.{g+1}
                      (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
                        EventUnit.{g+1} (agE.Assume P)) = false := Hmsk.1 P
                  have hm' : msk EventUnit.{g+1} (sum1.inl1 (agE.Assume P)) = false := by
                    simpa [subevent_ag_cris_eq] using hm
                  rw [SB.msk_default, hm'] at hallow
                  cases hallow
              | AssumeRes r =>
                  rw [raw_vis_ag_cris, vis_trigger, Red.bind, Red.AssumeRes]
                  apply paco2_fold
                  change gf (upaco2 gf rr)
                    (x <- cris_assumeRes («Σ» := «Σ») r ;;
                      ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                    (false, x <- cris_assumeRes («Σ» := «Σ») r ;;
                      ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                  apply _wf_sim.wf_AssumePrecise
                  exact Or.inr (hco _ _ ⟨k PUnit.unit, rfl, rfl⟩)
              | Guarantee P =>
                  rw [raw_vis_ag_cris, vis_trigger, Red.bind, Red.Guarantee]
                  apply paco2_fold
                  change gf (upaco2 gf rr)
                    (x <- cris_guarantee («Σ» := «Σ») P ;;
                      ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                    (false, x <- cris_guarantee («Σ» := «Σ») P ;;
                      ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                  apply _wf_sim.wf_Guarantee
                  exact Or.inr (hco _ _ ⟨k PUnit.unit, rfl, rfl⟩)
          | inr1 rest =>
              cases rest with
              | inl1 call =>
                  cases call with
                  | Call fn arg =>
                      rw [raw_vis_call_cris, vis_trigger, Red.bind, Red.call]
                      apply paco2_fold
                      apply _wf_sim.wf_callE
                      intro x
                      exact Or.inr (hco _ _ ⟨k x, rfl, rfl⟩)
                  | Spawn fn arg =>
                      rw [raw_vis_call_cris, vis_trigger, Red.bind, Red.spawn]
                      apply paco2_fold
                      apply _wf_sim.wf_callE
                      intro x
                      exact Or.inr (hco _ _ ⟨k x, rfl, rfl⟩)
                  | Yield tid =>
                      rw [raw_vis_call_cris, vis_trigger, Red.bind, Red.yield]
                      apply paco2_fold
                      apply _wf_sim.wf_callE
                      intro x
                      exact Or.inr (hco _ _ ⟨k x, rfl, rfl⟩)
                  | GetTid =>
                      rw [raw_vis_call_cris, vis_trigger, Red.bind, Red.call]
                      apply paco2_fold
                      apply _wf_sim.wf_callE
                      intro x
                      exact Or.inr (hco _ _ ⟨k x, rfl, rfl⟩)
              | inr1 rest2 =>
                  cases rest2 with
                  | inl1 pg =>
                      cases pg with
                      | SPut key a =>
                          rw [raw_vis_pg_cris, vis_trigger, Red.bind, Red.pg]
                          apply paco2_fold
                          change gf (upaco2 gf rr)
                            (x <- cris_sput («Σ» := «Σ») key a ;;
                              ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                            (false, x <- cris_sput («Σ» := «Σ») key a ;;
                              ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                          apply _wf_sim.wf_sput
                          exact Or.inr (hco _ _ ⟨k PUnit.unit, rfl, rfl⟩)
                      | SGet key =>
                          rw [raw_vis_pg_cris, vis_trigger, Red.bind, Red.pg]
                          apply paco2_fold
                          change gf (upaco2 gf rr)
                            (x <- cris_sget («Σ» := «Σ») key ;;
                              ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                            (false, x <- cris_sget («Σ» := «Σ») key ;;
                              ModTr.trans Any.t.{g+1} (SB.sandbox msk (k x)))
                          apply _wf_sim.wf_sget
                          intro x
                          exact Or.inr (hco _ _ ⟨k x, rfl, rfl⟩)
                  | inr1 core =>
                      rw [raw_vis_core_cris, vis_trigger, Red.bind, Red.core]
                      apply paco2_fold
                      apply _wf_sim.wf_coreE
                      intro x
                      exact Or.inr (hco _ _ ⟨k x, rfl, rfl⟩)
        · have hdeny : (msk _ ev || SB.msk_default _ ev) = false :=
            Bool.eq_false_of_not_eq_true hallow
          rw [hdeny, Bool.cond_false]
          rw [vis_trigger, Red.bind, Red.core]
          apply paco2_fold
          apply _wf_sim.wf_coreE
          intro x
          exact False.elim x.down.down
  exact hmain _ _ ⟨bd args, rfl, rfl⟩

@[rocq_alias ProphIA.pmod_fun_wf_sim]
theorem pmod_fun_wf_sim (fn : fname) (i : Any.t.{g+1} → LTreeΣ)
    (args : Any.t.{g+1})
    (Hreal : real_mod md)
    (FIND :
      (Std.ExtTreeMap.map
          (fun _ kb => ModTr.trans_fnsem (SB.sandbox_body kb))
          (omap_id (Mod.fnsems md)))[fn]? = some i) :
    wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
      (i args) (false, i args) := by
  rw [Std.ExtTreeMap.getElem?_map] at FIND
  change Option.map (fun kb => ModTr.trans_fnsem (SB.sandbox_body kb))
      (PartialMap.get? (omap_id (Mod.fnsems md)) fn) = some i at FIND
  cases hfn : PartialMap.get? (omap_id (Mod.fnsems md)) fn with
  | none =>
      simp [hfn] at FIND
  | some kb =>
      simp [hfn] at FIND
      subst i
      rcases kb with ⟨msk, bd⟩
      have hraw : PartialMap.get? (Mod.fnsems md) fn = some (some (msk, bd)) := by
        have h := lookup_omap_id (Mod.fnsems md) fn
        rw [hfn] at h
        cases hmd : PartialMap.get? (Mod.fnsems md) fn with
        | none =>
            simp [hmd] at h
        | some opt =>
            cases opt with
            | none =>
                simp [hmd] at h
            | some kb' =>
                simp [hmd] at h
                cases h
                rfl
      exact trans_sandbox_wf_sim (Γ := Γ) (α := α) (β := β) (τ := τ)
        (mn := mn) msk bd (Hreal fn (some (msk, bd)) hraw) args

omit [prophGS «Σ»] in
@[rocq_alias ProphIA.mod_take_is_prop]
theorem mod_take_is_prop (r : GRAUR «Σ») (fn : fname)
    (i : Any.t.{g+1} → LTreeΣ) (arg : Any.t.{g+1})
    (Hreal : real_mod md)
    (FIND :
      PartialMap.get?
          (LMod.fnsems
            (Mod.to_lmod
              (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r))
          fn = some i) :
    take_is_prop (i arg) := by
  rw [Mod.to_lmod_fnsems] at FIND
  have HrealAdd : real_mod
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) := by
    exact real_mod_add md
      (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
      Hreal (ProphecyI.real (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
  cases hfn : PartialMap.get?
      (Mod.fnsems
        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) fn with
  | none =>
      simp [hfn] at FIND
  | some opt =>
      cases opt with
      | none =>
          simp [hfn] at FIND
      | some kb =>
          simp [hfn] at FIND
          subst i
          rcases kb with ⟨msk, bd⟩
          exact trans_sandbox_take_is_prop msk bd (HrealAdd fn (some (msk, bd)) hfn) arg

private theorem prophecyA_raw_fnsems_not_none (mn : String) (f : fname) :
    PartialMap.get? (ProphecyA.fnsems («Σ» := «Σ») mn) f ≠ some none := by
  intro h
  unfold ProphecyA.fnsems at h
  simp [Iris.Std.lookup_insert_Some, Iris.Std.lookup_singleton_Some] at h

private theorem prophecyA_fnsems_not_none (mn : String) (sp : specmap.{g+1} «Σ»)
    (f : fname) :
    PartialMap.get?
        (Mod.fnsems
          (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp))
        f ≠ some none := by
  intro h
  unfold ProphecyA.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyA.Mod at h
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at h
  cases hget : (ProphecyA.fnsems («Σ» := «Σ») mn)[f]? with
  | none =>
      simp [hget] at h
  | some opt =>
      cases opt with
      | none =>
          exact prophecyA_raw_fnsems_not_none (mn := mn) f (by
            simpa [PartialMap.get?] using hget)
      | some _ =>
          simp [hget] at h

private theorem prophecyA_raw_fnsems_dom_to_initial (mn : String) (f : fname) :
    (PartialMap.get? (ProphecyA.fnsems («Σ» := «Σ») mn) f).isSome = true →
      (PartialMap.get? (ProphecyI.fnsems («Σ» := «Σ») mn) f).isSome = true := by
  intro h
  unfold ProphecyA.fnsems at h
  unfold ProphecyI.fnsems
  by_cases hnew : fname.funid (fn_name (Prophecy.«new».{g} mn)) = f
  · subst f
    rw [Iris.Std.lookup_insert]
    rfl
  · rw [Iris.Std.lookup_insert_ne hnew] at h ⊢
    by_cases hresolve : fname.funid (fn_name (Prophecy.resolve.{g} mn)) = f
    · subst f
      rw [Iris.Std.lookup_insert]
      rfl
    · rw [Iris.Std.lookup_insert_ne hresolve] at h ⊢
      by_cases hclose : fname.funid (fn_name (Prophecy.close.{g} mn)) = f
      · subst f
        rw [Iris.Std.lookup_singleton]
        rfl
      · rw [Iris.Std.lookup_singleton_ne hclose] at h ⊢
        simp at h

private theorem prophecyA_fnsems_dom_to_initial (mn : String) (sp : specmap.{g+1} «Σ»)
    (f : fname) :
    (PartialMap.get?
        (Mod.fnsems
          (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp))
        f).isSome = true →
      (PartialMap.get?
        (Mod.fnsems (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
        f).isSome = true := by
  intro h
  unfold ProphecyA.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyA.Mod at h
  unfold ProphecyI.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyI.Mod
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map, Option.isSome_map] at h ⊢
  exact prophecyA_raw_fnsems_dom_to_initial (mn := mn) f h

private theorem comp_sim_impossibleU :
    comp_sim
      (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))
      (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold impossibleU
  apply paco2_fold
  apply _comp_sim.comp_take
  intro x
  exact False.elim x.down.down

private theorem comp_sim_tau_impossibleU :
    comp_sim
      (Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})))
      (Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))) := by
  apply paco2_fold
  exact _comp_sim.comp_tau _ _ (Or.inl comp_sim_impossibleU)

private theorem wsimg_impossibleU_src (r : SimGExRel.{g+1})
    (ps pt : Bool) (extr : ExTr.t.{g+1}) (itr_tgt : Beh.L.{g+1}) :
    wsimg r ps pt extr (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))
      itr_tgt := by
  unfold impossibleU
  apply wsimg_take_src
  intro h
  exact False.elim h.down.down

private theorem wsimg_tau_impossibleU_src (r : SimGExRel.{g+1})
    (ps pt : Bool) (extr : ExTr.t.{g+1}) (itr_tgt : Beh.L.{g+1}) :
    wsimg r ps pt extr
      (Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))) itr_tgt := by
  apply wsimg_tau_src
  exact wsimg_impossibleU_src r true pt extr itr_tgt

private theorem extr_tau_ne_done_ia {extr : ExTr.t.{g+1}} {retv : Any.t.{g+1}} :
    ExTr.tau extr ≠ ExTr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.tau ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_choose_ne_done_ia {X : Type (g+2)} {x : X}
    {extr : ExTr.t.{g+1}} {retv : Any.t.{g+1}} :
    ExTr.choose X x extr ≠ ExTr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.choose ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_take_ne_done_ia {X : Type (g+2)} {extr : ExTr.t.{g+1}}
    {retv : Any.t.{g+1}} :
    ExTr.take X extr ≠ ExTr.done retv := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.take ExTr.done ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_interact_ne_done_ia {hd : outinE.{g+1}}
    {extr : ExTr.t.{g+1}} {retv : Any.t.{g+1}} :
    ExTr.interact hd extr ≠ ExTr.done retv := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.interact ExTr.done ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_abort_ne_tau_ia {extr : ExTr.t.{g+1}} :
    ExTr.abort ≠ ExTr.tau extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.tau ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_abort_ne_interact_ia {hd : outinE.{g+1}}
    {extr : ExTr.t.{g+1}} :
    ExTr.abort ≠ ExTr.interact hd extr := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.interact ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_abort_ne_choose_ia {X : Type (g+2)} {x : X}
    {extr : ExTr.t.{g+1}} :
    ExTr.abort ≠ ExTr.choose X x extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.choose ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_abort_ne_take_ia {X : Type (g+2)} {extr : ExTr.t.{g+1}} :
    ExTr.abort ≠ ExTr.take X extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.abort ExTr.take ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_hang_ne_tau_ia {e : hangE.{g+1}} {extr : ExTr.t.{g+1}} :
    ExTr.hang e ≠ ExTr.tau extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.hang ExTr.tau ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_hang_ne_interact_ia {e : hangE.{g+1}} {hd : outinE.{g+1}}
    {extr : ExTr.t.{g+1}} :
    ExTr.hang e ≠ ExTr.interact hd extr := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.hang ExTr.interact ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_hang_ne_choose_ia {e : hangE.{g+1}} {X : Type (g+2)}
    {x : X} {extr : ExTr.t.{g+1}} :
    ExTr.hang e ≠ ExTr.choose X x extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.hang ExTr.choose ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_hang_ne_take_ia {e : hangE.{g+1}} {X : Type (g+2)}
    {extr : ExTr.t.{g+1}} :
    ExTr.hang e ≠ ExTr.take X extr := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.hang ExTr.take ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_interact_ne_tau_ia {hd : outinE.{g+1}}
    {extr extr' : ExTr.t.{g+1}} :
    ExTr.interact hd extr ≠ ExTr.tau extr' := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.interact ExTr.tau ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_interact_ne_choose_ia {hd : outinE.{g+1}}
    {extr extr' : ExTr.t.{g+1}} {X : Type (g+2)} {x : X} :
    ExTr.interact hd extr ≠ ExTr.choose X x extr' := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.interact ExTr.choose ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_interact_ne_take_ia {hd : outinE.{g+1}}
    {extr extr' : ExTr.t.{g+1}} {X : Type (g+2)} :
    ExTr.interact hd extr ≠ ExTr.take X extr' := by
  intro h
  have hdEq := congrArg PFunctor.M.dest h
  unfold ExTr.interact ExTr.take ExCoU.cfold ExCoU.toObj at hdEq
  have hfst := congrArg Sigma.fst hdEq
  simp at hfst

private theorem extr_tau_ne_choose_ia {extr extr' : ExTr.t.{g+1}}
    {X : Type (g+2)} {x : X} :
    ExTr.tau extr ≠ ExTr.choose X x extr' := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.tau ExTr.choose ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_tau_ne_take_ia {extr extr' : ExTr.t.{g+1}}
    {X : Type (g+2)} :
    ExTr.tau extr ≠ ExTr.take X extr' := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.tau ExTr.take ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_choose_ne_take_ia {X : Type (g+2)} {x : X}
    {extr extr' : ExTr.t.{g+1}} {Y : Type (g+2)} :
    ExTr.choose X x extr ≠ ExTr.take Y extr' := by
  intro h
  have hd := congrArg PFunctor.M.dest h
  unfold ExTr.choose ExTr.take ExCoU.cfold ExCoU.toObj at hd
  have hfst := congrArg Sigma.fst hd
  simp at hfst

private theorem extr_tau_elim_ia
    {extr extr' : ExTr.t.{g+1}} {P : Prop}
    (h : ExTr.tau extr = ExTr.tau extr')
    (K : extr = extr' → P) : P := by
  have hobj := by
    unfold ExTr.tau ExCoU.cfold ExCoU.toObj at h
    exact PFunctor.M.mk_inj h
  change ((⟨ExTr._op._tau,
      fun _ : ExTr._deg (ExTr._op._tau : ExTr._op.{g+1}) => extr⟩ :
      Sigma (fun sh : ExTr._op.{g+1} => ExTr._deg sh → ExTr.t.{g+1})) =
    (⟨ExTr._op._tau,
      fun _ : ExTr._deg (ExTr._op._tau : ExTr._op.{g+1}) => extr'⟩ :
      Sigma (fun sh : ExTr._op.{g+1} => ExTr._deg sh → ExTr.t.{g+1}))) at hobj
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨_, hsnd⟩
  have hfun : (fun _ : PUnit.{g+4} => extr) =
      (fun _ : PUnit.{g+4} => extr') := heq_iff_eq.mp hsnd
  exact K (congrFun hfun PUnit.unit)

private theorem extr_interact_elim_ia
    {hd hd' : outinE.{g+1}} {extr extr' : ExTr.t.{g+1}} {P : Prop}
    (h : ExTr.interact hd extr = ExTr.interact hd' extr')
    (K : hd = hd' → extr = extr' → P) : P := by
  have hobj := by
    unfold ExTr.interact ExCoU.cfold ExCoU.toObj at h
    exact PFunctor.M.mk_inj h
  change ((⟨ExTr._op._interact hd,
      fun _ : ExTr._deg (ExTr._op._interact hd) => extr⟩ :
      Sigma (fun sh : ExTr._op.{g+1} => ExTr._deg sh → ExTr.t.{g+1})) =
    (⟨ExTr._op._interact hd',
      fun _ : ExTr._deg (ExTr._op._interact hd') => extr'⟩ :
      Sigma (fun sh : ExTr._op.{g+1} => ExTr._deg sh → ExTr.t.{g+1}))) at hobj
  have hhd := congrArg Sigma.fst hobj
  simp at hhd
  cases hhd
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨_, hsnd⟩
  have hfun : (fun _ : PUnit.{g+4} => extr) =
      (fun _ : PUnit.{g+4} => extr') := heq_iff_eq.mp hsnd
  exact K rfl (congrFun hfun PUnit.unit)

private theorem extr_choose_elim_ia
    {X X' : Type (g+2)} {x : X} {x' : X'} {extr extr' : ExTr.t.{g+1}}
    {P : Prop}
    (h : ExTr.choose X x extr = ExTr.choose X' x' extr')
    (K : extr = extr' → P) : P := by
  have hobj := by
    unfold ExTr.choose ExCoU.cfold ExCoU.toObj at h
    exact PFunctor.M.mk_inj h
  change ((⟨ExTr._op._choose X x,
      fun _ : ExTr._deg (ExTr._op._choose X x) => extr⟩ :
      Sigma (fun sh : ExTr._op.{g+1} => ExTr._deg sh → ExTr.t.{g+1})) =
    (⟨ExTr._op._choose X' x',
      fun _ : ExTr._deg (ExTr._op._choose X' x') => extr'⟩ :
      Sigma (fun sh : ExTr._op.{g+1} => ExTr._deg sh → ExTr.t.{g+1}))) at hobj
  have hop := congrArg Sigma.fst hobj
  simp at hop
  rcases hop with ⟨hX, hx⟩
  cases hX
  have hxEq : x = x' := eq_of_heq hx
  cases hxEq
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨_, hsnd⟩
  have hfun : (fun _ : PUnit.{g+4} => extr) =
      (fun _ : PUnit.{g+4} => extr') := heq_iff_eq.mp hsnd
  exact K (congrFun hfun PUnit.unit)

private theorem extr_take_elim_ia
    {X X' : Type (g+2)} {extr extr' : ExTr.t.{g+1}} {P : Prop}
    (h : ExTr.take X extr = ExTr.take X' extr')
    (K : extr = extr' → P) : P := by
  have hobj := by
    unfold ExTr.take ExCoU.cfold ExCoU.toObj at h
    exact PFunctor.M.mk_inj h
  change ((⟨ExTr._op._take X,
      fun _ : ExTr._deg (ExTr._op._take X) => extr⟩ :
      Sigma (fun sh : ExTr._op.{g+1} => ExTr._deg sh → ExTr.t.{g+1})) =
    (⟨ExTr._op._take X',
      fun _ : ExTr._deg (ExTr._op._take X') => extr'⟩ :
      Sigma (fun sh : ExTr._op.{g+1} => ExTr._deg sh → ExTr.t.{g+1}))) at hobj
  have hX := congrArg Sigma.fst hobj
  simp at hX
  cases hX
  rw [Sigma.ext_iff] at hobj
  rcases hobj with ⟨_, hsnd⟩
  have hfun : (fun _ : PUnit.{g+4} => extr) =
      (fun _ : PUnit.{g+4} => extr') := heq_iff_eq.mp hsnd
  exact K (congrFun hfun PUnit.unit)

private theorem prefix_proph_ne_prefix_io_ia (fn fn0 : String) :
    prefix_proph ++ fn ≠ prefix_io ++ fn0 := by
  intro h
  have hd := congrArg String.toList h
  unfold prefix_proph prefix_io at hd
  simp at hd

private theorem prefix_proph_append_inj_ia {fn fn' : String}
    (h : prefix_proph ++ fn = prefix_proph ++ fn') : fn = fn' := by
  have hd := congrArg String.toList h
  unfold prefix_proph at hd
  simp at hd
  exact String.ext hd

private theorem prefix_proph_new_ne_resolve_ia (mn : String) :
    prefix_proph ++ proph_new_name mn ≠ prefix_proph ++ proph_resolve_name mn := by
  intro h
  have hd := congrArg String.toList h
  simp [prefix_proph, proph_new_name, proph_resolve_name, Prophecy.«new»,
    Prophecy.resolve, fn_name, fnsig] at hd

private theorem prefix_proph_close_ne_resolve_ia (mn : String) :
    prefix_proph ++ proph_close_name mn ≠ prefix_proph ++ proph_resolve_name mn := by
  intro h
  have hd := congrArg String.toList h
  simp [prefix_proph, proph_close_name, proph_resolve_name, Prophecy.close,
    Prophecy.resolve, fn_name, fnsig] at hd

private theorem outinE_normal_ne_proph_ia
    {O0 I0 O I : Type (g+2)} {fn0 fn : String}
    {arg0 : O0} {rv0 : I0} {arg : O} {rv : I} :
    outinE.obs_io (prefix_io ++ fn0) O0 I0 arg0 rv0 ≠
      outinE.obs_io (prefix_proph ++ fn) O I arg rv := by
  intro h
  apply outinE.noConfusion (P := False) h
  intro hfn _ _ _ _
  exact prefix_proph_ne_prefix_io_ia fn fn0 hfn.symm

private theorem extrace_obs_stream_relation_tau_inv
    {id : Prophecy.ID.{g}} {Pr : Prophecy.t.{g}}
    {extr : ExTr.t.{g+1}} {obs : stream Pr.Obs}
    (H : extrace_obs_stream_relation mn id Pr (ExTr.tau extr) obs) :
    extrace_obs_stream_relation mn id Pr extr obs := by
  have Hstep := paco2_unfold (_extrace_obs_stream_relation mn id Pr)
    (extrace_obs_stream_relation_mon (mn := mn) id Pr) Bot2
    (ExTr.tau extr) obs H
  generalize ht : ExTr.tau extr = t at Hstep
  cases Hstep with
  | eto_done retv obs =>
      exact False.elim (extr_tau_ne_done_ia ht)
  | eto_abort obs =>
      exact False.elim (extr_abort_ne_tau_ia ht.symm)
  | eto_error obs =>
      exact False.elim (ExTr.tau_ne_error ht)
  | eto_hang fn I args obs =>
      exact False.elim (extr_hang_ne_tau_ia ht.symm)
  | eto_tau evs obs STEP =>
      apply extr_tau_elim_ia ht
      intro htail
      cases STEP with
      | inl h =>
          cases htail
          exact h
      | inr hbot => cases hbot
  | eto_choose X x evs obs STEP =>
      exact False.elim (extr_tau_ne_choose_ia ht)
  | eto_take P evs obs STEP =>
      exact False.elim (extr_tau_ne_take_ia ht)
  | eto_interact_new_close_other fn O id' r evs obs FNAME NE STEP =>
      exact False.elim (extr_interact_ne_tau_ia ht.symm)
  | eto_interact_resolve O o r evs obs STEP =>
      exact False.elim (extr_interact_ne_tau_ia ht.symm)
  | eto_interact_resolve_other O id' o r evs obs NE STEP =>
      exact False.elim (extr_interact_ne_tau_ia ht.symm)
  | eto_interact_proph_dummy fn O arg r evs obs NE =>
      exact False.elim (extr_interact_ne_tau_ia ht.symm)
  | eto_interact_proph_wrong_type fn I O arg r evs obs NE =>
      exact False.elim (extr_interact_ne_tau_ia ht.symm)
  | eto_interact_else fn I O arg r evs obs NE STEP =>
      exact False.elim (extr_interact_ne_tau_ia ht.symm)

private theorem extrace_obs_stream_relation_choose_inv
    {id : Prophecy.ID.{g}} {Pr : Prophecy.t.{g}} {X : Type (g+2)} {x : X}
    {extr : ExTr.t.{g+1}} {obs : stream Pr.Obs}
    (H : extrace_obs_stream_relation mn id Pr (ExTr.choose X x extr) obs) :
    extrace_obs_stream_relation mn id Pr extr obs := by
  have Hstep := paco2_unfold (_extrace_obs_stream_relation mn id Pr)
    (extrace_obs_stream_relation_mon (mn := mn) id Pr) Bot2
    (ExTr.choose X x extr) obs H
  generalize ht : ExTr.choose X x extr = t at Hstep
  cases Hstep with
  | eto_done retv obs =>
      exact False.elim (extr_choose_ne_done_ia ht)
  | eto_abort obs =>
      exact False.elim (extr_abort_ne_choose_ia ht.symm)
  | eto_error obs =>
      exact False.elim (ExTr.choose_ne_error ht)
  | eto_hang fn I args obs =>
      exact False.elim (extr_hang_ne_choose_ia ht.symm)
  | eto_tau evs obs STEP =>
      exact False.elim (extr_tau_ne_choose_ia ht.symm)
  | eto_choose X' x' evs obs STEP =>
      apply extr_choose_elim_ia ht
      intro htail
      cases STEP with
      | inl h =>
          cases htail
          exact h
      | inr hbot => cases hbot
  | eto_take P evs obs STEP =>
      exact False.elim (extr_choose_ne_take_ia ht)
  | eto_interact_new_close_other fn O id' r evs obs FNAME NE STEP =>
      exact False.elim (extr_interact_ne_choose_ia ht.symm)
  | eto_interact_resolve O o r evs obs STEP =>
      exact False.elim (extr_interact_ne_choose_ia ht.symm)
  | eto_interact_resolve_other O id' o r evs obs NE STEP =>
      exact False.elim (extr_interact_ne_choose_ia ht.symm)
  | eto_interact_proph_dummy fn O arg r evs obs NE =>
      exact False.elim (extr_interact_ne_choose_ia ht.symm)
  | eto_interact_proph_wrong_type fn I O arg r evs obs NE =>
      exact False.elim (extr_interact_ne_choose_ia ht.symm)
  | eto_interact_else fn I O arg r evs obs NE STEP =>
      exact False.elim (extr_interact_ne_choose_ia ht.symm)

private theorem extrace_obs_stream_relation_take_inv
    {id : Prophecy.ID.{g}} {Pr : Prophecy.t.{g}} {X : Type (g+2)}
    {extr : ExTr.t.{g+1}} {obs : stream Pr.Obs}
    (H : extrace_obs_stream_relation mn id Pr (ExTr.take X extr) obs) :
    extrace_obs_stream_relation mn id Pr extr obs := by
  have Hstep := paco2_unfold (_extrace_obs_stream_relation mn id Pr)
    (extrace_obs_stream_relation_mon (mn := mn) id Pr) Bot2
    (ExTr.take X extr) obs H
  generalize ht : ExTr.take X extr = t at Hstep
  cases Hstep with
  | eto_done retv obs =>
      exact False.elim (extr_take_ne_done_ia ht)
  | eto_abort obs =>
      exact False.elim (extr_abort_ne_take_ia ht.symm)
  | eto_error obs =>
      exact False.elim (ExTr.take_ne_error ht)
  | eto_hang fn I args obs =>
      exact False.elim (extr_hang_ne_take_ia ht.symm)
  | eto_tau evs obs STEP =>
      exact False.elim (extr_tau_ne_take_ia ht.symm)
  | eto_choose X' x' evs obs STEP =>
      exact False.elim (extr_choose_ne_take_ia ht.symm)
  | eto_take P evs obs STEP =>
      apply extr_take_elim_ia ht
      intro htail
      cases STEP with
      | inl h =>
          cases htail
          exact h
      | inr hbot => cases hbot
  | eto_interact_new_close_other fn O id' r evs obs FNAME NE STEP =>
      exact False.elim (extr_interact_ne_take_ia ht.symm)
  | eto_interact_resolve O o r evs obs STEP =>
      exact False.elim (extr_interact_ne_take_ia ht.symm)
  | eto_interact_resolve_other O id' o r evs obs NE STEP =>
      exact False.elim (extr_interact_ne_take_ia ht.symm)
  | eto_interact_proph_dummy fn O arg r evs obs NE =>
      exact False.elim (extr_interact_ne_take_ia ht.symm)
  | eto_interact_proph_wrong_type fn I O arg r evs obs NE =>
      exact False.elim (extr_interact_ne_take_ia ht.symm)
  | eto_interact_else fn I O arg r evs obs NE STEP =>
      exact False.elim (extr_interact_ne_take_ia ht.symm)

private theorem extrace_obs_stream_relation_io_normal_inv
    {id : Prophecy.ID.{g}} {Pr : Prophecy.t.{g}} {O I : Type (g+2)}
    {fn : String} {arg : O} {ret : I}
    {extr : ExTr.t.{g+1}} {obs : stream Pr.Obs}
    (H : extrace_obs_stream_relation mn id Pr
      (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg ret) extr) obs) :
    extrace_obs_stream_relation mn id Pr extr obs := by
  have Hstep := paco2_unfold (_extrace_obs_stream_relation mn id Pr)
    (extrace_obs_stream_relation_mon (mn := mn) id Pr) Bot2
    (ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg ret) extr) obs H
  generalize ht :
    ExTr.interact (outinE.obs_io (prefix_io ++ fn) O I arg ret) extr = t at Hstep
  cases Hstep with
  | eto_done retv obs =>
      exact False.elim (extr_interact_ne_done_ia ht)
  | eto_abort obs =>
      exact False.elim (extr_abort_ne_interact_ia ht.symm)
  | eto_error obs =>
      exact False.elim (ExTr.interact_ne_error ht)
  | eto_hang fn' I' args obs =>
      exact False.elim (extr_hang_ne_interact_ia ht.symm)
  | eto_tau evs obs STEP =>
      exact False.elim (extr_interact_ne_tau_ia ht)
  | eto_choose X x evs obs STEP =>
      exact False.elim (extr_interact_ne_choose_ia ht)
  | eto_take P evs obs STEP =>
      exact False.elim (extr_interact_ne_take_ia ht)
  | eto_interact_new_close_other fn' O' id' r evs obs FNAME NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exact False.elim (outinE_normal_ne_proph_ia hhd)
  | eto_interact_resolve O' o r evs obs STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exact False.elim (outinE_normal_ne_proph_ia hhd)
  | eto_interact_resolve_other O' id' o r evs obs NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exact False.elim (outinE_normal_ne_proph_ia hhd)
  | eto_interact_proph_dummy fn' O' arg' r evs obs NE =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exact False.elim (outinE_normal_ne_proph_ia hhd)
  | eto_interact_proph_wrong_type fn' I' O' arg' r evs obs NE =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exact False.elim (outinE_normal_ne_proph_ia hhd)
  | eto_interact_else fn' I' O' arg' r evs obs NE STEP =>
      apply extr_interact_elim_ia ht
      intro _ htail
      cases STEP with
      | inl h =>
          cases htail
          exact h
      | inr hbot => cases hbot

private theorem extrace_obs_stream_relation_new_close_other_inv
    {id id' : Prophecy.ID.{g}} {Pr : Prophecy.t.{g}} {fn : String}
    {O : Type (g+2)} {r : O} {extr : ExTr.t.{g+1}} {obs : stream Pr.Obs}
    (HFN : fn = proph_new_name mn ∨ fn = proph_close_name mn)
    (HNE : id' ≠ id)
    (H : extrace_obs_stream_relation mn id Pr
      (ExTr.interact
        (outinE.obs_io (prefix_proph ++ fn) Any.t.{g+1} O
          ((id'↑) : Any.t.{g+1}) r) extr) obs) :
    extrace_obs_stream_relation mn id Pr extr obs := by
  have Hstep := paco2_unfold (_extrace_obs_stream_relation mn id Pr)
    (extrace_obs_stream_relation_mon (mn := mn) id Pr) Bot2
    (ExTr.interact
      (outinE.obs_io (prefix_proph ++ fn) Any.t.{g+1} O
        ((id'↑) : Any.t.{g+1}) r) extr) obs H
  generalize ht :
    ExTr.interact
      (outinE.obs_io (prefix_proph ++ fn) Any.t.{g+1} O
        ((id'↑) : Any.t.{g+1}) r) extr = t at Hstep
  cases Hstep with
  | eto_done retv obs =>
      exact False.elim (extr_interact_ne_done_ia ht)
  | eto_abort obs =>
      exact False.elim (extr_abort_ne_interact_ia ht.symm)
  | eto_error obs =>
      exact False.elim (ExTr.interact_ne_error ht)
  | eto_hang fn' I' args obs =>
      exact False.elim (extr_hang_ne_interact_ia ht.symm)
  | eto_tau evs obs STEP =>
      exact False.elim (extr_interact_ne_tau_ia ht)
  | eto_choose X x evs obs STEP =>
      exact False.elim (extr_interact_ne_choose_ia ht)
  | eto_take P evs obs STEP =>
      exact False.elim (extr_interact_ne_take_ia ht)
  | eto_interact_new_close_other fn' O' id'' r' evs obs FNAME NE STEP =>
      apply extr_interact_elim_ia ht
      intro _ htail
      cases STEP with
      | inl h =>
          cases htail
          exact h
      | inr hbot => cases hbot
  | eto_interact_resolve O' o r' evs obs STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn _ _ _ _
      rcases HFN with hnew | hclose
      · subst fn
        exact prefix_proph_new_ne_resolve_ia mn hfn
      · subst fn
        exact prefix_proph_close_ne_resolve_ia mn hfn
  | eto_interact_resolve_other O' id'' o r' evs obs NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn _ _ _ _
      rcases HFN with hnew | hclose
      · subst fn
        exact prefix_proph_new_ne_resolve_ia mn hfn
      · subst fn
        exact prefix_proph_close_ne_resolve_ia mn hfn
  | eto_interact_proph_dummy fn' O' arg' r' evs obs NE =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn hO hI harg _hrv
      cases hO
      cases hI
      have hfn' : fn = fn' := prefix_proph_append_inj_ia hfn
      cases hfn'
      cases harg
      exact False.elim (NE (Or.inl ⟨HFN, id', rfl, HNE⟩))
  | eto_interact_proph_wrong_type fn' I' O' arg' r' evs obs NE =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro _hfn hI _hO _harg _hrv
      exact False.elim (NE hI.symm)
  | eto_interact_else fn' I' O' arg' r' evs obs NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn _hO _hI _harg _hrv
      exact False.elim (NE ⟨fn, hfn.symm⟩)

private theorem extrace_obs_stream_relation_resolve_other_inv
    {id id' : Prophecy.ID.{g}} {Pr : Prophecy.t.{g}}
    {o : SAny.t.{g}} {O : Type (g+2)} {r : O}
    {extr : ExTr.t.{g+1}} {obs : stream Pr.Obs}
    (HNE : id' ≠ id)
    (H : extrace_obs_stream_relation mn id Pr
      (ExTr.interact
        (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
          ((((id', o) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1}) r)
        extr) obs) :
    extrace_obs_stream_relation mn id Pr extr obs := by
  have Hstep := paco2_unfold (_extrace_obs_stream_relation mn id Pr)
    (extrace_obs_stream_relation_mon (mn := mn) id Pr) Bot2
    (ExTr.interact
      (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
        ((((id', o) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1}) r) extr) obs H
  generalize ht :
    ExTr.interact
      (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
        ((((id', o) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1}) r) extr = t
      at Hstep
  cases Hstep with
  | eto_done retv obs =>
      exact False.elim (extr_interact_ne_done_ia ht)
  | eto_abort obs =>
      exact False.elim (extr_abort_ne_interact_ia ht.symm)
  | eto_error obs =>
      exact False.elim (ExTr.interact_ne_error ht)
  | eto_hang fn I args obs =>
      exact False.elim (extr_hang_ne_interact_ia ht.symm)
  | eto_tau evs obs STEP =>
      exact False.elim (extr_interact_ne_tau_ia ht)
  | eto_choose X x evs obs STEP =>
      exact False.elim (extr_interact_ne_choose_ia ht)
  | eto_take P evs obs STEP =>
      exact False.elim (extr_interact_ne_take_ia ht)
  | eto_interact_new_close_other fn O' id'' r' evs obs FNAME NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn _ _ _ _
      rcases FNAME with hnew | hclose
      · subst fn
        exact prefix_proph_new_ne_resolve_ia mn hfn.symm
      · subst fn
        exact prefix_proph_close_ne_resolve_ia mn hfn.symm
  | eto_interact_resolve O' o' r' evs obs STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro _ hO hI harg _hrv
      cases hO
      cases hI
      have HargEq :
          (((id', o) : Prophecy.ID.{g} × SAny.t.{g})↑ : Any.t.{g+1}) =
            (((id, (o'↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑ : Any.t.{g+1}) :=
        eq_of_heq harg
      have Hdown := congrArg
        (Any.downcast (T := Prophecy.ID.{g} × SAny.t.{g})) HargEq
      simp [Any.upcast_downcast] at Hdown
      exact HNE Hdown.1
  | eto_interact_resolve_other O' id'' o' r' evs obs NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd htail
      apply outinE.noConfusion (P := extrace_obs_stream_relation mn id Pr extr obs) hhd
      intro _ hO hI harg _hrv
      cases hO
      cases hI
      have Htail : evs = extr := by
        exact htail.symm
      cases Htail
      cases STEP with
      | inl h => exact h
      | inr hbot => cases hbot
  | eto_interact_proph_dummy fn O' arg r' evs obs NE =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn hO hI harg _hrv
      cases hO
      cases hI
      have hfn' : fn = proph_resolve_name mn := prefix_proph_append_inj_ia hfn.symm
      cases hfn'
      have Harg : arg =
          ((((id', o) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1}) :=
        (eq_of_heq harg).symm
      exact NE (Or.inr ⟨rfl, id', o, ⟨Harg, Or.inl HNE⟩⟩)
  | eto_interact_proph_wrong_type fn I O' arg r' evs obs NE =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro _hfn hO _hI _harg _hrv
      exact False.elim (NE hO.symm)
  | eto_interact_else fn I O' arg r' evs obs NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn _hO _hI _harg _hrv
      exact False.elim (NE ⟨proph_resolve_name mn, hfn.symm⟩)

private theorem extrace_obs_stream_relation_resolve_self_inv
    {id : Prophecy.ID.{g}} {Pr : Prophecy.t.{g}}
    {obs_arg : Pr.Obs} {O : Type (g+2)} {r : O}
    {extr : ExTr.t.{g+1}} {obs_str : stream Pr.Obs}
    (H : extrace_obs_stream_relation mn id Pr
      (ExTr.interact
        (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
          ((((id, (obs_arg↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
            Any.t.{g+1}) r)
        extr) obs_str) :
    ∃ obs_tail,
      obs_str = scons obs_arg obs_tail ∧
      extrace_obs_stream_relation mn id Pr extr obs_tail := by
  have Hstep := paco2_unfold (_extrace_obs_stream_relation mn id Pr)
    (extrace_obs_stream_relation_mon (mn := mn) id Pr) Bot2
    (ExTr.interact
      (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
        ((((id, (obs_arg↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
          Any.t.{g+1}) r) extr) obs_str H
  generalize ht :
    ExTr.interact
      (outinE.obs_io (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1} O
        ((((id, (obs_arg↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
          Any.t.{g+1}) r) extr = t at Hstep
  cases Hstep with
  | eto_done retv obs =>
      exact False.elim (extr_interact_ne_done_ia ht)
  | eto_abort obs =>
      exact False.elim (extr_abort_ne_interact_ia ht.symm)
  | eto_error obs =>
      exact False.elim (ExTr.interact_ne_error ht)
  | eto_hang fn I args obs =>
      exact False.elim (extr_hang_ne_interact_ia ht.symm)
  | eto_tau evs obs STEP =>
      exact False.elim (extr_interact_ne_tau_ia ht)
  | eto_choose X x evs obs STEP =>
      exact False.elim (extr_interact_ne_choose_ia ht)
  | eto_take P evs obs STEP =>
      exact False.elim (extr_interact_ne_take_ia ht)
  | eto_interact_new_close_other fn O' id' r' evs obs FNAME NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn _ _ _ _
      rcases FNAME with hnew | hclose
      · subst fn
        exact prefix_proph_new_ne_resolve_ia mn hfn.symm
      · subst fn
        exact prefix_proph_close_ne_resolve_ia mn hfn.symm
  | eto_interact_resolve O' obs' r' evs obs_tail STEP =>
      apply extr_interact_elim_ia ht
      intro hhd htail
      apply outinE.noConfusion
        (P := ∃ obs_tail',
          scons obs' obs_tail = scons obs_arg obs_tail' ∧
          extrace_obs_stream_relation mn id Pr extr obs_tail') hhd
      intro _ hO hI harg _hrv
      cases hO
      cases hI
      have Htail : evs = extr := htail.symm
      cases Htail
      have HargEq :
          (((id, (obs_arg↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑ :
              Any.t.{g+1}) =
            (((id, (obs'↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑ :
              Any.t.{g+1}) :=
        eq_of_heq harg
      have Hdown := congrArg
        (Any.downcast (T := Prophecy.ID.{g} × SAny.t.{g})) HargEq
      simp [Any.upcast_downcast] at Hdown
      have Hobs : obs_arg = obs' := by
        have Hsany : (obs_arg↑↑ : SAny.t.{g}) = (obs'↑↑ : SAny.t.{g}) := Hdown
        have HdownObs := congrArg (SAny.downcast (T := Pr.Obs)) Hsany
        simpa [SAny.upcast_downcast] using HdownObs
      subst obs'
      refine ⟨obs_tail, rfl, ?_⟩
      cases STEP with
      | inl h => exact h
      | inr hbot => cases hbot
  | eto_interact_resolve_other O' id' o r' evs obs NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro _ hO hI harg _hrv
      cases hO
      cases hI
      have HargEq :
          (((id, (obs_arg↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑ :
              Any.t.{g+1}) =
            (((id', o) : Prophecy.ID.{g} × SAny.t.{g})↑ : Any.t.{g+1}) :=
        eq_of_heq harg
      have Hdown := congrArg
        (Any.downcast (T := Prophecy.ID.{g} × SAny.t.{g})) HargEq
      simp [Any.upcast_downcast] at Hdown
      exact NE Hdown.1.symm
  | eto_interact_proph_dummy fn O' arg r' evs obs NE =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn hO hI harg _hrv
      cases hO
      cases hI
      have hfn' : fn = proph_resolve_name mn := prefix_proph_append_inj_ia hfn.symm
      cases hfn'
      have Harg : arg =
          ((((id, (obs_arg↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
            Any.t.{g+1}) :=
        (eq_of_heq harg).symm
      exact NE (Or.inr
        ⟨rfl, id, (obs_arg↑↑ : SAny.t.{g}),
          ⟨Harg, Or.inr ⟨obs_arg, rfl⟩⟩⟩)
  | eto_interact_proph_wrong_type fn I O' arg r' evs obs NE =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro _hfn hO _hI _harg _hrv
      exact False.elim (NE hO.symm)
  | eto_interact_else fn I O' arg r' evs obs NE STEP =>
      apply extr_interact_elim_ia ht
      intro hhd _
      exfalso
      apply outinE.noConfusion (P := False) hhd
      intro hfn _hO _hI _harg _hrv
      exact False.elim (NE ⟨proph_resolve_name mn, hfn.symm⟩)

private theorem take_is_prop_of_upaco_bot {itr : LTreeΣ}
    (H : upaco1 _take_is_prop Bot1 itr) :
    take_is_prop itr := by
  cases H with
  | inl h => exact h
  | inr hbot => cases hbot

private theorem take_is_prop_tau_inv {itr : LTreeΣ}
    (H : take_is_prop (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr)) :
    take_is_prop itr := by
  have Hstep := paco1_unfold _take_is_prop take_is_prop_mon Bot1
    (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr) H
  generalize htree : Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr = t at Hstep
  cases Hstep with
  | take_is_prop_ret retv =>
      have hobs := congrArg (fun t : LTreeΣ => observe t) htree
      simp [Tau, Ret, observe_go] at hobs
  | take_is_prop_tau itr' NEXT =>
      have hobs := congrArg (fun t : LTreeΣ => observe t) htree
      simp [Tau, observe_go] at hobs
      cases hobs
      exact take_is_prop_of_upaco_bot NEXT
  | take_is_prop_callE X e ktr NEXT =>
      unfold trigger ITree.trigger at htree
      rw [itreeS.bind_vis] at htree
      simp [itreeS.bind_ret_l] at htree
      have hobs := congrArg (fun t : LTreeΣ => observe t) htree
      simp [Tau, Vis, observe_go] at hobs
  | take_is_prop_stateE X e ktr NEXT =>
      unfold trigger ITree.trigger at htree
      rw [itreeS.bind_vis] at htree
      simp [itreeS.bind_ret_l] at htree
      have hobs := congrArg (fun t : LTreeΣ => observe t) htree
      simp [Tau, Vis, observe_go] at hobs
  | take_is_prop_choose X ktr NEXT =>
      unfold trigger ITree.trigger at htree
      rw [itreeS.bind_vis] at htree
      simp [itreeS.bind_ret_l] at htree
      have hobs := congrArg (fun t : LTreeΣ => observe t) htree
      simp [Tau, Vis, observe_go] at hobs
  | take_is_prop_take X ktr e NEXT =>
      unfold trigger ITree.trigger at htree
      rw [itreeS.bind_vis] at htree
      simp [itreeS.bind_ret_l] at htree
      have hobs := congrArg (fun t : LTreeΣ => observe t) htree
      simp [Tau, Vis, observe_go] at hobs
  | take_is_prop_io I O fn args ktr NEXT =>
      unfold trigger ITree.trigger at htree
      rw [itreeS.bind_vis] at htree
      simp [itreeS.bind_ret_l] at htree
      have hobs := congrArg (fun t : LTreeΣ => observe t) htree
      simp [Tau, Vis, observe_go] at hobs

private abbrev comp_sched_src
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»)) :
    Beh.L.{g+1} :=
  ITree.map (fun out : lstateT.{g+1} (GRAUR «Σ») × Any.t.{g+1} => out.2)
    (LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
      (iterV (LModTr.handle_callE prog) (tid, thl)) st)

private abbrev comp_sched_tgt
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»)) :
    Beh.L.{g+1} :=
  ITree.map (fun out : lstateT.{g+1} (GRAUR «Σ») × Any.t.{g+1} => out.2)
    (LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
      (iterV (proph_handle_callE mn prog) (tid, thl)) st)

private theorem comp_sched_src_none
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (LOOKUP : thl[tid]? = none) :
    comp_sched_src prog tid thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold comp_sched_src LModTr.interp_stateE
  rw [unfold_iterV (LModTr.handle_callE prog) (tid, thl)]
  unfold LModTr.handle_callE
  simp only [LOOKUP]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  congr
  unfold triggerUB unwrapU
  rw [impossibleU_bind]
  unfold impossibleU
  unfold trigger
  rw [itreeS.bind_trigger]
  rw [itreeS.interp_state_vis]
  unfold itreeS.case_sum1 LModTr.pure_state
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1
  simp only
  rw [itreeS.bind_bind]
  simp only [itreeS.bind_ret_l]
  rw [itreeS.map_bind]
  unfold ITree.trigger
  rw [itreeS.bind_vis]
  conv_rhs => rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]
  congr
  funext x
  cases x.down.down

private theorem comp_sched_tgt_none
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (LOOKUP : thl[tid]? = none) :
    comp_sched_tgt mn prog tid thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold comp_sched_tgt LModTr.interp_stateE
  rw [unfold_iterV (proph_handle_callE mn prog) (tid, thl)]
  unfold proph_handle_callE
  simp only [LOOKUP]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  congr
  unfold triggerUB unwrapU
  rw [impossibleU_bind]
  unfold impossibleU
  unfold trigger
  rw [itreeS.bind_trigger]
  rw [itreeS.interp_state_vis]
  unfold itreeS.case_sum1 LModTr.pure_state
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  unfold itreeS.inr1
  simp only
  rw [itreeS.bind_bind]
  simp only [itreeS.bind_ret_l]
  rw [itreeS.map_bind]
  unfold ITree.trigger
  rw [itreeS.bind_vis]
  conv_rhs => rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]
  congr
  funext x
  cases x.down.down

private theorem comp_sched_src_tau
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (itr : LTreeΣ)
    (LOOKUP : thl[tid]? = some (Tau itr)) :
    comp_sched_src prog tid thl st =
      Tau (comp_sched_src prog tid (thl.set tid itr) st) := by
  unfold comp_sched_src LModTr.interp_stateE
  rw [unfold_iterV (LModTr.handle_callE prog) (tid, thl)]
  unfold LModTr.handle_callE
  simp only [LOOKUP]
  rw [show observe (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr) = itreeF.TauF itr by
    unfold Tau
    rw [observe_go]]
  simp only [itreeV_itree]
  rw [itreeS.bind_tau]
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  congr
  simp only [itreeS.bind_ret_l]

private theorem comp_sched_tgt_tau
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) (itr : LTreeΣ)
    (LOOKUP : thl[tid]? = some (b, Tau itr)) :
    comp_sched_tgt mn prog tid thl st =
      Tau (comp_sched_tgt mn prog tid (thl.set tid (b, itr)) st) := by
  unfold comp_sched_tgt LModTr.interp_stateE
  rw [unfold_iterV (proph_handle_callE mn prog) (tid, thl)]
  unfold proph_handle_callE
  simp only [LOOKUP]
  rw [show observe (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr) = itreeF.TauF itr by
    unfold Tau
    rw [observe_go]]
  simp only [itreeV_itree]
  rw [itreeS.bind_tau]
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  congr
  simp only [itreeS.bind_ret_l]

private theorem comp_sched_src_ret_zero
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»)) (rv : Any.t.{g+1})
    (LOOKUP : thl[0]? = some (Ret rv)) :
    comp_sched_src prog 0 thl st = Tau (Ret (E := coreE.{g+1}) rv) := by
  unfold comp_sched_src LModTr.interp_stateE
  rw [unfold_iterV (LModTr.handle_callE prog) (0, thl)]
  unfold LModTr.handle_callE
  simp only [LOOKUP]
  rw [show observe (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) (R := Any.t.{g+1}) rv) =
      itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp [itreeV_itree, itreeS.bind_tau, itreeS.bind_ret_l,
    itreeS.interp_state_tau, itreeS.interp_state_ret, ITree.map]

private theorem comp_sched_tgt_ret_zero
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»)) (b : Bool) (rv : Any.t.{g+1})
    (LOOKUP : thl[0]? = some (b, Ret rv)) :
    comp_sched_tgt mn prog 0 thl st = Tau (Ret (E := coreE.{g+1}) rv) := by
  unfold comp_sched_tgt LModTr.interp_stateE
  rw [unfold_iterV (proph_handle_callE mn prog) (0, thl)]
  unfold proph_handle_callE
  simp only [LOOKUP]
  rw [show observe (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) (R := Any.t.{g+1}) rv) =
      itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp [itreeV_itree, itreeS.bind_tau, itreeS.bind_ret_l,
    itreeS.interp_state_tau, itreeS.interp_state_ret, ITree.map]

private theorem comp_sched_src_ret_succ
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»)) (rv : Any.t.{g+1})
    (LOOKUP : thl[tid.succ]? = some (Ret rv)) :
    comp_sched_src prog tid.succ thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold comp_sched_src LModTr.interp_stateE
  rw [unfold_iterV (LModTr.handle_callE prog) (tid.succ, thl)]
  unfold LModTr.handle_callE
  simp only [LOOKUP]
  rw [show observe (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) (R := Any.t.{g+1}) rv) =
      itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp only [Nat.succ_ne_zero, reduceIte, itreeV_itree]
  rw [itreeS.bind_tau]
  unfold triggerUB unwrapU
  rw [impossibleU_bind]
  unfold impossibleU
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  congr
  unfold trigger
  rw [itreeS.bind_trigger, itreeS.interp_state_vis]
  unfold itreeS.case_sum1 LModTr.pure_state
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  rw [itreeS.map_bind]
  simp [itreeS.inr1, itreeS.map_tau, itreeS.bind_bind, itreeS.bind_ret_l]
  unfold ITree.trigger
  rw [itreeS.bind_vis]
  conv_rhs => rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]
  congr
  funext x
  exact False.elim x.down.down

private theorem comp_sched_tgt_ret_succ
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) (rv : Any.t.{g+1})
    (LOOKUP : thl[tid.succ]? = some (b, Ret rv)) :
    comp_sched_tgt mn prog tid.succ thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold comp_sched_tgt LModTr.interp_stateE
  rw [unfold_iterV (proph_handle_callE mn prog) (tid.succ, thl)]
  unfold proph_handle_callE
  simp only [LOOKUP]
  rw [show observe (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) (R := Any.t.{g+1}) rv) =
      itreeF.RetF rv by
    unfold Ret
    rw [observe_go]]
  simp only [Nat.succ_ne_zero, reduceIte, itreeV_itree]
  rw [itreeS.bind_tau]
  unfold triggerUB unwrapU
  rw [impossibleU_bind]
  unfold impossibleU
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  congr
  unfold trigger
  rw [itreeS.bind_trigger, itreeS.interp_state_vis]
  unfold itreeS.case_sum1 LModTr.pure_state
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  rw [itreeS.map_bind]
  simp [itreeS.inr1, itreeS.map_tau, itreeS.bind_bind, itreeS.bind_ret_l]
  unfold ITree.trigger
  rw [itreeS.bind_vis]
  conv_rhs => rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]
  congr
  funext x
  exact False.elim x.down.down

private theorem map_vis_tau {E : itreeS.iEvent.{u, v}} {X : Type u}
    {A : Type w} {B : Type z} (f : A → B) (ev : E X)
    (k : X → itree E A) :
    ITree.map f (Vis ev (fun x => Tau (k x))) =
      Vis ev (fun x => Tau (ITree.map f (k x))) := by
  unfold ITree.map
  rw [itreeS.bind_vis]
  congr
  funext x
  rw [itreeS.bind_tau]

private theorem comp_sched_map_interp_stateE_tau_triggerUB_direct
    (st : lstateT.{g+1} (GRAUR «Σ»)) :
    ITree.map (fun out : lstateT.{g+1} (GRAUR «Σ») × Any.t.{g+1} => out.2)
      (LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
        (Tau (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := Any.t.{g+1}))) st) =
    Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold LModTr.interp_stateE triggerUB unwrapU
  simp only
  unfold impossibleU
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  congr
  rw [itreeS.interp_state_bind]
  unfold trigger
  rw [itreeS.interp_state_trigger]
  unfold itreeS.case_sum1 LModTr.pure_state
  simp only [itreeS.subevent, itreeS.Subevent.subevent]
  simp [itreeS.inr1, itreeS.map_bind, itreeS.bind_bind, itreeS.bind_ret_l]
  unfold ITree.trigger
  rw [itreeS.bind_vis]
  conv_rhs => rw [itreeS.bind_vis]
  simp only [itreeS.bind_ret_l]
  congr
  funext x
  exact False.elim x.down.down

private theorem comp_sched_src_core
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    {X : Type (g+2)} (ev : coreE.{g+1} X) (ktr : X → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X ev ;; ktr x)) :
    comp_sched_src prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) X ev ;;
        Tau (comp_sched_src prog tid (thl.set tid (ktr x)) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inr1 (sum1.inr1 ev))
    (fun x : X => ktr x)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  dsimp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.pure_state,
    itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind]
  conv_lhs =>
    rw [itreeS.bind_trigger]
  unfold ITree.trigger
  conv_rhs =>
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]
  rw [map_vis_tau]
  rfl

private theorem comp_sched_tgt_choose
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) {X : Type (g+2)} (ktr : X → LTreeΣ)
    (LOOKUP : thl[tid]? = some (b,
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X
        (coreE.Choose X) ;; ktr x))) :
    comp_sched_tgt mn prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) X (coreE.Choose X) ;;
        Tau (comp_sched_tgt mn prog tid (thl.set tid (b, ktr x)) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (b, Vis (sum1.inr1 (sum1.inr1 (coreE.Choose X)))
    (fun x : X => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  dsimp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.pure_state,
    itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind]
  conv_lhs =>
    rw [itreeS.bind_trigger]
  unfold ITree.trigger
  conv_rhs =>
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]
  rw [map_vis_tau]
  rfl

private theorem comp_sched_tgt_take
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) {X : Type (g+2)} (ktr : X → LTreeΣ)
    (LOOKUP : thl[tid]? = some (b,
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) X
        (coreE.Take X) ;; ktr x))) :
    comp_sched_tgt mn prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) X (coreE.Take X) ;;
        Tau (comp_sched_tgt mn prog tid (thl.set tid (b, ktr x)) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (b, Vis (sum1.inr1 (sum1.inr1 (coreE.Take X)))
    (fun x : X => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  dsimp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.pure_state,
    itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind]
  conv_lhs =>
    rw [itreeS.bind_trigger]
  unfold ITree.trigger
  conv_rhs =>
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]
  rw [map_vis_tau]
  rfl

private theorem comp_sched_tgt_io_false
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    {O I : Type (g+2)} (fn : String) (args : O) (ktr : I → LTreeΣ)
    (LOOKUP : thl[tid]? = some (false,
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) I
        (coreE.IO (O := O) (I := I) fn args) ;; ktr x))) :
    comp_sched_tgt mn prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) I
        (coreE.IO (O := O) (I := I) (prefix_io ++ fn) args) ;;
        Tau (comp_sched_tgt mn prog tid (thl.set tid (false, ktr x)) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (false,
    Vis (sum1.inr1 (sum1.inr1 (coreE.IO (O := O) (I := I) fn args)))
      (fun x : I => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  dsimp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.pure_state,
    itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind]
  conv_lhs =>
    rw [itreeS.bind_trigger]
  unfold ITree.trigger
  conv_rhs =>
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]
  rw [map_vis_tau]
  rfl

private theorem comp_sched_tgt_io_true
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    {O I : Type (g+2)} (fn : String) (args : O) (ktr : I → LTreeΣ)
    (LOOKUP : thl[tid]? = some (true,
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) I
        (coreE.IO (O := O) (I := I) fn args) ;; ktr x))) :
    comp_sched_tgt mn prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) I
        (coreE.IO (O := O) (I := I) (prefix_proph ++ fn) args) ;;
        Tau (comp_sched_tgt mn prog tid (thl.set tid (false, ktr x)) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (true,
    Vis (sum1.inr1 (sum1.inr1 (coreE.IO (O := O) (I := I) fn args)))
      (fun x : I => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  dsimp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.pure_state,
    itreeS.bind_vis, itreeS.bind_ret_l, itreeS.bind_bind]
  conv_lhs =>
    rw [itreeS.bind_trigger]
  unfold ITree.trigger
  conv_rhs =>
    rw [itreeS.bind_vis]
    simp [itreeS.bind_ret_l]
  rw [map_vis_tau]
  rfl

private theorem comp_sched_tgt_prophecy_marker_tau
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (cont : LTreeΣ)
    (LOOKUP : thl[tid]? = some (true,
      proph_call_marker.{g+1} fn arg ;;; Tau cont)) :
    comp_sched_tgt mn prog tid thl st =
      proph_call_core.{g+1} fn arg ;;;
        Tau (Tau (comp_sched_tgt mn prog tid (thl.set tid (false, cont)) st)) := by
  have hlt : tid < thl.length := (List.getElem?_eq_some_iff.mp LOOKUP).1
  have hset : (thl.set tid (false, Tau cont))[tid]? =
      some (false, Tau (E := lmodE.{g+1} (GRAUR «Σ»)) cont) := by
    exact List.getElem?_set_self hlt
  have htau := comp_sched_tgt_tau mn prog tid
    (thl.set tid (false, Tau cont)) st false cont hset
  have hsetset :
      (thl.set tid (false, Tau (E := lmodE.{g+1} (GRAUR «Σ»)) cont)).set tid (false, cont) =
        thl.set tid (false, cont) := by
    rw [List.set_set]
  have hlookup : thl[tid]? = some (true,
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) prophUnit.{g+1}
        (coreE.IO (O := Any.t.{g+1}) (I := prophUnit.{g+1}) fn arg) ;;
        Tau cont)) := by
    unfold proph_call_marker at LOOKUP
    simpa [itreeS.bind_bind, itreeS.bind_ret_l] using LOOKUP
  rw [comp_sched_tgt_io_true mn prog tid thl st fn arg (fun _ : prophUnit.{g+1} =>
    Tau (E := lmodE.{g+1} (GRAUR «Σ»)) cont) hlookup]
  unfold proph_call_core ITree.trigger
  rw [itreeS.bind_vis]
  conv_rhs =>
    rw [itreeS.bind_vis]
  simp [itreeS.bind_ret_l]
  congr
  funext x
  rw [htau]
  rw [hsetset]

private theorem comp_sched_src_supdate
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    {X : Type (g+2)} (run : lstateT.{g+1} (GRAUR «Σ») → lstateT.{g+1} (GRAUR «Σ») × X)
    (ktr : X → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»)) X
        (lstateE.SUpdate run) ;; ktr x)) :
    comp_sched_src prog tid thl st =
      Tau (comp_sched_src prog tid (thl.set tid (ktr (run st).2)) (run st).1) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inr1 (sum1.inl1 (lstateE.SUpdate run)))
    (fun x : X => ktr x)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.handle_stateE,
    itreeS.bind_vis, itreeS.bind_ret_l]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_tgt_supdate
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) {X : Type (g+2)}
    (run : lstateT.{g+1} (GRAUR «Σ») → lstateT.{g+1} (GRAUR «Σ») × X) (ktr : X → LTreeΣ)
    (LOOKUP : thl[tid]? = some (b,
      (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»)) X
        (lstateE.SUpdate run) ;; ktr x))) :
    comp_sched_tgt mn prog tid thl st =
      Tau (comp_sched_tgt mn prog tid (thl.set tid (b, ktr (run st).2)) (run st).1) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (b, Vis (sum1.inr1 (sum1.inl1 (lstateE.SUpdate run)))
    (fun x : X => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  simp
  rw [itreeS.bind_trigger]
  unfold LModTr.interp_stateE
  simp [itreeS.interp_state_vis, itreeS.case_sum1, LModTr.handle_stateE,
    itreeS.bind_vis, itreeS.bind_ret_l]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_src_guarantee
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (P : Prop) (mr : GRAUR «Σ») (ktr : EventUnit.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- (guarantee (E := lmodE.{g+1} (GRAUR «Σ»)) P ;;; ModTr.put_res mr) ;; ktr x)) :
    comp_sched_src prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) (EventProp.{g+1} P)
          (coreE.Choose (EventProp.{g+1} P)) ;;
        Tau (comp_sched_src prog tid
          (thl.set tid (x <- ModTr.put_res mr ;; ktr x)) st) := by
  have LOOKUP' : thl[tid]? = some
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
          (EventProp.{g+1} P) (coreE.Choose (EventProp.{g+1} P)) ;;
        y <- ModTr.put_res mr ;; ktr y) := by
    simpa [guarantee, itreeS.bind_bind, itreeS.bind_ret_l] using LOOKUP
  exact comp_sched_src_core prog tid thl st
    (coreE.Choose (EventProp.{g+1} P))
    (fun _ : EventProp.{g+1} P => y <- ModTr.put_res mr ;; ktr y) LOOKUP'

private theorem comp_sched_tgt_guarantee
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) (P : Prop) (mr : GRAUR «Σ») (ktr : EventUnit.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (b,
      (x <- (guarantee (E := lmodE.{g+1} (GRAUR «Σ»)) P ;;; ModTr.put_res mr) ;; ktr x))) :
    comp_sched_tgt mn prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) (EventProp.{g+1} P)
          (coreE.Choose (EventProp.{g+1} P)) ;;
        Tau (comp_sched_tgt mn prog tid
          (thl.set tid (b, x <- ModTr.put_res mr ;; ktr x)) st) := by
  have LOOKUP' : thl[tid]? = some (b,
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
          (EventProp.{g+1} P) (coreE.Choose (EventProp.{g+1} P)) ;;
        y <- ModTr.put_res mr ;; ktr y)) := by
    simpa [guarantee, itreeS.bind_bind, itreeS.bind_ret_l] using LOOKUP
  exact comp_sched_tgt_choose mn prog tid thl st b
    (fun _ : EventProp.{g+1} P => y <- ModTr.put_res mr ;; ktr y) LOOKUP'

private theorem comp_sched_src_assume
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (P : Prop) (mr : GRAUR «Σ») (ktr : EventUnit.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- (assume (E := lmodE.{g+1} (GRAUR «Σ»)) P ;;; ModTr.put_res mr) ;; ktr x)) :
    comp_sched_src prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) (EventProp.{g+1} P)
          (coreE.Take (EventProp.{g+1} P)) ;;
        Tau (comp_sched_src prog tid
          (thl.set tid (x <- ModTr.put_res mr ;; ktr x)) st) := by
  have LOOKUP' : thl[tid]? = some
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
          (EventProp.{g+1} P) (coreE.Take (EventProp.{g+1} P)) ;;
        y <- ModTr.put_res mr ;; ktr y) := by
    simpa [assume, itreeS.bind_bind, itreeS.bind_ret_l] using LOOKUP
  exact comp_sched_src_core prog tid thl st
    (coreE.Take (EventProp.{g+1} P))
    (fun _ : EventProp.{g+1} P => y <- ModTr.put_res mr ;; ktr y) LOOKUP'

private theorem comp_sched_tgt_assume
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) (P : Prop) (mr : GRAUR «Σ») (ktr : EventUnit.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (b,
      (x <- (assume (E := lmodE.{g+1} (GRAUR «Σ»)) P ;;; ModTr.put_res mr) ;; ktr x))) :
    comp_sched_tgt mn prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) (EventProp.{g+1} P)
          (coreE.Take (EventProp.{g+1} P)) ;;
        Tau (comp_sched_tgt mn prog tid
          (thl.set tid (b, x <- ModTr.put_res mr ;; ktr x)) st) := by
  have LOOKUP' : thl[tid]? = some (b,
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
          (EventProp.{g+1} P) (coreE.Take (EventProp.{g+1} P)) ;;
        y <- ModTr.put_res mr ;; ktr y)) := by
    simpa [assume, itreeS.bind_bind, itreeS.bind_ret_l] using LOOKUP
  exact comp_sched_tgt_take mn prog tid thl st b
    (fun _ : EventProp.{g+1} P => y <- ModTr.put_res mr ;; ktr y) LOOKUP'

private theorem comp_sched_src_handle_assume_get_res
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (pstore : GMap key (Option Any.t.{g+1}))
    (rs : GRAUR «Σ») (P : iProp «Σ») (ktr : EventUnit.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- itreeV_itree (ModTr.handle_Assume P) ;; ktr x)) :
    comp_sched_src prog tid thl (pstore, rs) =
      Tau (comp_sched_src prog tid
        (thl.set tid
          (mr' <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
              (EventResource.{g+1} «Σ») (coreE.Take (EventResource.{g+1} «Σ»)) ;;
            x <- (assume (E := lmodE.{g+1} (GRAUR «Σ»))
                (✓ mr' ∧
                  ((Own mr' : iProp «Σ») ⊢ iprop(|==> (P ∗ Own rs)))) ;;;
              ModTr.put_res mr') ;;
            ktr x))
        (pstore, rs)) := by
  unfold ModTr.handle_Assume ModTr.get_res itreeV_itree at LOOKUP
  rw [itreeS.bind_bind] at LOOKUP
  rw [comp_sched_src_supdate prog tid thl
    (pstore, rs)
    (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ LOOKUP]
  simp [unwrapU, Any.upcast_downcast, itreeS.bind_ret_l, itreeS.bind_bind]

private theorem comp_sched_src_handle_assume_get_res_seq
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (pstore : GMap key (Option Any.t.{g+1}))
    (rs : GRAUR «Σ») (P : iProp «Σ») (cont : LTreeΣ)
    (LOOKUP : thl[tid]? = some (itreeV_itree (ModTr.handle_Assume P) ;;; cont)) :
    comp_sched_src prog tid thl (pstore, rs) =
      Tau (comp_sched_src prog tid
        (thl.set tid
          (mr' <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
              (EventResource.{g+1} «Σ») (coreE.Take (EventResource.{g+1} «Σ»)) ;;
            (assume (E := lmodE.{g+1} (GRAUR «Σ»))
                (✓ mr' ∧
                  ((Own mr' : iProp «Σ») ⊢ iprop(|==> (P ∗ Own rs)))) ;;;
              ModTr.put_res mr') ;;;
            cont))
        (pstore, rs)) := by
  rw [comp_sched_src_handle_assume_get_res prog tid thl pstore rs P
    (fun _ : EventUnit.{g+1} => cont) (by
      simpa [itreeS.bind_bind, itreeS.bind_ret_l] using LOOKUP)]

private theorem comp_sched_src_handle_assume_get_res_set
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (pstore : GMap key (Option Any.t.{g+1}))
    (rs : GRAUR «Σ») (P : iProp «Σ») (prev cont : LTreeΣ)
    (HLT : tid < thl.length) :
    comp_sched_src prog tid
        ((thl.set tid prev).set tid
          (itreeV_itree (ModTr.handle_Assume P) ;;; cont))
        (pstore, rs) =
      Tau (comp_sched_src prog tid
        (((thl.set tid prev).set tid
            (itreeV_itree (ModTr.handle_Assume P) ;;; cont)).set tid
          (mr' <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
              (EventResource.{g+1} «Σ») (coreE.Take (EventResource.{g+1} «Σ»)) ;;
            (assume (E := lmodE.{g+1} (GRAUR «Σ»))
                (✓ mr' ∧
                  ((Own mr' : iProp «Σ») ⊢ iprop(|==> (P ∗ Own rs)))) ;;;
              ModTr.put_res mr') ;;;
            cont))
        (pstore, rs)) := by
  rw [comp_sched_src_handle_assume_get_res_seq prog tid
    ((thl.set tid prev).set tid (itreeV_itree (ModTr.handle_Assume P) ;;; cont))
    pstore rs P cont (List.getElem?_set_self (by simpa using HLT))]

private theorem comp_sched_src_handle_assume_get_res_set_bind
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (pstore : GMap key (Option Any.t.{g+1}))
    (rs : GRAUR «Σ») (P : iProp «Σ») (prev : LTreeΣ)
    (ktr : EventUnit.{g+1} → LTreeΣ) (HLT : tid < thl.length) :
    comp_sched_src prog tid
        ((thl.set tid prev).set tid
          (x <- itreeV_itree (ModTr.handle_Assume P) ;; ktr x))
        (pstore, rs) =
      Tau (comp_sched_src prog tid
        (((thl.set tid prev).set tid
            (x <- itreeV_itree (ModTr.handle_Assume P) ;; ktr x)).set tid
          (mr' <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
              (EventResource.{g+1} «Σ») (coreE.Take (EventResource.{g+1} «Σ»)) ;;
            x <- (assume (E := lmodE.{g+1} (GRAUR «Σ»))
                (✓ mr' ∧
                  ((Own mr' : iProp «Σ») ⊢ iprop(|==> (P ∗ Own rs)))) ;;;
              ModTr.put_res mr') ;;
            ktr x))
        (pstore, rs)) := by
  rw [comp_sched_src_handle_assume_get_res prog tid
    ((thl.set tid prev).set tid
      (x <- itreeV_itree (ModTr.handle_Assume P) ;; ktr x))
    pstore rs P ktr (List.getElem?_set_self (by simpa using HLT))]

private theorem comp_sched_src_handle_guarantee_get_res_seq
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (pstore : GMap key (Option Any.t.{g+1}))
    (rs : GRAUR «Σ») (P : iProp «Σ») (cont : LTreeΣ)
    (LOOKUP : thl[tid]? = some (itreeV_itree (ModTr.handle_Guarantee P) ;;; cont)) :
    comp_sched_src prog tid thl (pstore, rs) =
      Tau (comp_sched_src prog tid
        (thl.set tid
          (mr' <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
              (EventResource.{g+1} «Σ») (coreE.Choose (EventResource.{g+1} «Σ»)) ;;
            (guarantee (E := lmodE.{g+1} (GRAUR «Σ»))
                (✓ mr' ∧
                  ((Own rs : iProp «Σ») ⊢ iprop(|==> (P ∗ Own mr')))) ;;;
              ModTr.put_res mr') ;;;
            cont))
        (pstore, rs)) := by
  unfold ModTr.handle_Guarantee ModTr.get_res itreeV_itree at LOOKUP
  rw [itreeS.bind_bind] at LOOKUP
  rw [comp_sched_src_supdate prog tid thl
    (pstore, rs)
    (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ LOOKUP]
  simp [unwrapU, Any.upcast_downcast, itreeS.bind_ret_l, itreeS.bind_bind]

private theorem comp_sched_src_handle_guarantee_get_res_set
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (pstore : GMap key (Option Any.t.{g+1}))
    (rs : GRAUR «Σ») (P : iProp «Σ») (prev cont : LTreeΣ)
    (HLT : tid < thl.length) :
    comp_sched_src prog tid
        ((thl.set tid prev).set tid
          (itreeV_itree (ModTr.handle_Guarantee P) ;;; cont))
        (pstore, rs) =
      Tau (comp_sched_src prog tid
        (((thl.set tid prev).set tid
            (itreeV_itree (ModTr.handle_Guarantee P) ;;; cont)).set tid
          (mr' <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
              (EventResource.{g+1} «Σ») (coreE.Choose (EventResource.{g+1} «Σ»)) ;;
            (guarantee (E := lmodE.{g+1} (GRAUR «Σ»))
                (✓ mr' ∧
                  ((Own rs : iProp «Σ») ⊢ iprop(|==> (P ∗ Own mr')))) ;;;
              ModTr.put_res mr') ;;;
            cont))
        (pstore, rs)) := by
  rw [comp_sched_src_handle_guarantee_get_res_seq prog tid
    ((thl.set tid prev).set tid (itreeV_itree (ModTr.handle_Guarantee P) ;;; cont))
    pstore rs P cont (List.getElem?_set_self (by simpa using HLT))]

private theorem comp_sched_src_prophecyA_body_choose
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (sp : specmap.{g+1} «Σ») (ktr : Any.t.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- ModTr.trans Any.t.{g+1}
          (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
        ktr x)) :
    comp_sched_src prog tid thl st =
      x <- ITree.trigger (E := coreE.{g+1}) Any.t.{g+1}
          (coreE.Choose Any.t.{g+1}) ;;
        Tau (comp_sched_src prog tid (thl.set tid (ktr x)) st) := by
  have LOOKUP' : thl[tid]? = some
      (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
          Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
        ktr x) := by
    simpa [prophecyA_trans_sandbox_smod_core] using LOOKUP
  exact comp_sched_src_core prog tid thl st
    (coreE.Choose Any.t.{g+1}) ktr LOOKUP'

private theorem comp_sched_src_put_res
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (mr : GRAUR «Σ») (ktr : EventUnit.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (x <- ModTr.put_res mr ;; ktr x)) :
    comp_sched_src prog tid thl st =
      Tau (Tau (comp_sched_src prog tid (thl.set tid (ktr PUnit.unit))
        (st.1, mr))) := by
  unfold ModTr.put_res at LOOKUP
  rw [itreeS.bind_bind] at LOOKUP
  rw [comp_sched_src_supdate prog tid thl st
    (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st))
    (fun st' : lstateT.{g+1} (GRAUR «Σ») =>
      x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
          EventUnit.{g+1}
          (sPut (st'.1, mr)) ;;
        ktr x) LOOKUP]
  have hlt : tid < thl.length := (List.getElem?_eq_some_iff.mp LOOKUP).1
  have LOOKUP' :
      (thl.set tid
        (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
            EventUnit.{g+1}
            (sPut (st.1, mr)) ;;
          ktr x))[tid]? =
        some
          (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
              EventUnit.{g+1}
              (sPut (st.1, mr)) ;;
            ktr x) := by
    exact List.getElem?_set_self hlt
  rw [comp_sched_src_supdate prog tid
    (thl.set tid
      (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
          EventUnit.{g+1}
          (sPut (st.1, mr)) ;;
        ktr x))
    st (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
      ((st.1, mr), PUnit.unit))
    ktr LOOKUP']
  simp only [Prod.fst, Prod.snd]
  rw [List.set_set]

private theorem comp_sched_tgt_put_res
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) (mr : GRAUR «Σ») (ktr : EventUnit.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (b, x <- ModTr.put_res mr ;; ktr x)) :
    comp_sched_tgt mn prog tid thl st =
      Tau (Tau (comp_sched_tgt mn prog tid (thl.set tid (b, ktr PUnit.unit))
        (st.1, mr))) := by
  unfold ModTr.put_res at LOOKUP
  rw [itreeS.bind_bind] at LOOKUP
  rw [comp_sched_tgt_supdate mn prog tid thl st b
    (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st))
    (fun st' : lstateT.{g+1} (GRAUR «Σ») =>
      x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
          EventUnit.{g+1}
          (sPut (st'.1, mr)) ;;
        ktr x) LOOKUP]
  have hlt : tid < thl.length := (List.getElem?_eq_some_iff.mp LOOKUP).1
  have LOOKUP' :
      (thl.set tid
        (b,
          x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
              EventUnit.{g+1}
              (sPut (st.1, mr)) ;;
            ktr x))[tid]? =
        some
          (b,
            x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
                EventUnit.{g+1}
                (sPut (st.1, mr)) ;;
              ktr x) := by
    exact List.getElem?_set_self hlt
  rw [comp_sched_tgt_supdate mn prog tid
    (thl.set tid
      (b,
        x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
            EventUnit.{g+1}
            (sPut (st.1, mr)) ;;
          ktr x))
    st b (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
      ((st.1, mr), PUnit.unit))
    ktr LOOKUP']
  simp only [Prod.fst, Prod.snd]
  rw [List.set_set]

private theorem comp_sched_src_call_some
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : Any.t.{g+1} → LTreeΣ)
    (bd : Any.t.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}
        (callE.Call fn arg) ;; ktr x))
    (FIND : prog fn = some bd) :
    comp_sched_src prog tid thl st =
      Tau (comp_sched_src prog tid
        (thl.set tid (x <- bd arg ;; Tau (ktr x))) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inl1 (callE.Call fn arg))
    (fun x : Any.t.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [unwrapU, itreeS.interp_state_tau, itreeS.bind_ret_l]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_src_call_none
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : Any.t.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}
        (callE.Call fn arg) ;; ktr x))
    (FIND : prog fn = none) :
    comp_sched_src prog tid thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inl1 (callE.Call fn arg))
    (fun x : Any.t.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  simp [unwrapU, impossibleU_bind]
  change ITree.map (fun out : lstateT.{g+1} (GRAUR «Σ») × Any.t.{g+1} => out.2)
      (LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
        (Tau (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := Any.t.{g+1}))) st) =
    Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))
  rw [comp_sched_map_interp_stateE_tau_triggerUB_direct]

private theorem comp_sched_tgt_call_some_false
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : Any.t.{g+1} → LTreeΣ)
    (bd : Any.t.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (false,
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}
        (callE.Call fn arg) ;; ktr x)))
    (FIND : prog fn = some bd) :
    comp_sched_tgt mn prog tid thl st =
      Tau (comp_sched_tgt mn prog tid
        (thl.set tid
          (if is_prophecy_fn mn fn then
            (true, proph_call_marker fn arg ;;; x <- bd arg ;; Tau (ktr x))
          else
            (false, x <- bd arg ;; Tau (ktr x)))) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (false, Vis (sum1.inl1 (callE.Call fn arg))
    (fun x : Any.t.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [unwrapU, itreeS.interp_state_tau, itreeS.bind_ret_l]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_tgt_call_none_false
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : Any.t.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (false,
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) Any.t.{g+1}
        (callE.Call fn arg) ;; ktr x)))
    (FIND : prog fn = none) :
    comp_sched_tgt mn prog tid thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (false, Vis (sum1.inl1 (callE.Call fn arg))
    (fun x : Any.t.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  simp [unwrapU, impossibleU_bind]
  change ITree.map (fun out : lstateT.{g+1} (GRAUR «Σ») × Any.t.{g+1} => out.2)
      (LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
        (Tau (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := Any.t.{g+1}))) st) =
    Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))
  rw [comp_sched_map_interp_stateE_tau_triggerUB_direct]

private theorem comp_sched_src_spawn_some
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : Nat → LTreeΣ)
    (bd : Any.t.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        (callE.Spawn fn arg) ;; ktr x.down))
    (FIND : prog fn = some bd) :
    comp_sched_src prog tid thl st =
      Tau (comp_sched_src prog tid ((thl.set tid (ktr thl.length)) ++ [bd arg]) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g+1} => ktr x.down)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [unwrapU, itreeS.interp_state_tau, itreeS.bind_ret_l]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_src_spawn_someU
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : EventNat.{g+1} → LTreeΣ)
    (bd : Any.t.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        (callE.Spawn fn arg) ;; ktr x))
    (FIND : prog fn = some bd) :
    comp_sched_src prog tid thl st =
      Tau (comp_sched_src prog tid
        ((thl.set tid (ktr (ULift.up thl.length))) ++ [bd arg]) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [unwrapU, itreeS.interp_state_tau, itreeS.bind_ret_l]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_src_spawn_none
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : Nat → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        (callE.Spawn fn arg) ;; ktr x.down))
    (FIND : prog fn = none) :
    comp_sched_src prog tid thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g+1} => ktr x.down)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  simp [unwrapU, impossibleU_bind]
  change ITree.map (fun out : lstateT.{g+1} (GRAUR «Σ») × Any.t.{g+1} => out.2)
      (LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
        (Tau (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := Any.t.{g+1}))) st) =
    Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))
  rw [comp_sched_map_interp_stateE_tau_triggerUB_direct]

private theorem comp_sched_src_spawn_noneU
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : EventNat.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        (callE.Spawn fn arg) ;; ktr x))
    (FIND : prog fn = none) :
    comp_sched_src prog tid thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  simp [unwrapU, impossibleU_bind]
  change ITree.map (fun out : lstateT.{g+1} (GRAUR «Σ») × Any.t.{g+1} => out.2)
      (LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
        (Tau (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := Any.t.{g+1}))) st) =
    Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))
  rw [comp_sched_map_interp_stateE_tau_triggerUB_direct]

private theorem comp_sched_tgt_spawn_some_false
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : Nat → LTreeΣ)
    (bd : Any.t.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (false,
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        (callE.Spawn fn arg) ;; ktr x.down)))
    (FIND : prog fn = some bd) :
    comp_sched_tgt mn prog tid thl st =
      Tau (comp_sched_tgt mn prog tid
        ((thl.set tid (false, ktr thl.length)) ++
          [if is_prophecy_fn mn fn then
            (true, proph_call_marker fn arg ;;; bd arg)
          else
            (false, bd arg)]) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (false, Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g+1} => ktr x.down)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [unwrapU, itreeS.interp_state_tau, itreeS.bind_ret_l]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_tgt_spawn_some_falseU
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : EventNat.{g+1} → LTreeΣ)
    (bd : Any.t.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (false,
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        (callE.Spawn fn arg) ;; ktr x)))
    (FIND : prog fn = some bd) :
    comp_sched_tgt mn prog tid thl st =
      Tau (comp_sched_tgt mn prog tid
        ((thl.set tid (false, ktr (ULift.up thl.length))) ++
          [if is_prophecy_fn mn fn then
            (true, proph_call_marker fn arg ;;; bd arg)
          else
            (false, bd arg)]) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (false, Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  unfold LModTr.interp_stateE
  simp [unwrapU, itreeS.interp_state_tau, itreeS.bind_ret_l]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_tgt_spawn_none_false
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : Nat → LTreeΣ)
    (LOOKUP : thl[tid]? = some (false,
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        (callE.Spawn fn arg) ;; ktr x.down)))
    (FIND : prog fn = none) :
    comp_sched_tgt mn prog tid thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (false, Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g+1} => ktr x.down)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  simp [unwrapU, impossibleU_bind]
  change ITree.map (fun out : lstateT.{g+1} (GRAUR «Σ») × Any.t.{g+1} => out.2)
      (LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
        (Tau (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := Any.t.{g+1}))) st) =
    Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))
  rw [comp_sched_map_interp_stateE_tau_triggerUB_direct]

private theorem comp_sched_tgt_spawn_none_falseU
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (fn : String) (arg : Any.t.{g+1}) (ktr : EventNat.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (false,
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        (callE.Spawn fn arg) ;; ktr x)))
    (FIND : prog fn = none) :
    comp_sched_tgt mn prog tid thl st =
      Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1})) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (false, Vis (sum1.inl1 (callE.Spawn fn arg))
    (fun x : EventNat.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, FIND, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  simp [unwrapU, impossibleU_bind]
  change ITree.map (fun out : lstateT.{g+1} (GRAUR «Σ») × Any.t.{g+1} => out.2)
      (LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
        (Tau (triggerUB (E := lstateE.{g+1} (GRAUR «Σ») +' coreE.{g+1})
          (A := Any.t.{g+1}))) st) =
    Tau (impossibleU (E := coreE.{g+1}) (A := Any.t.{g+1}))
  rw [comp_sched_map_interp_stateE_tau_triggerUB_direct]

private theorem comp_sched_src_yield
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (tid' : Nat) (ktr : Unit → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventUnit.{g+1}
        (callE.Yield tid') ;; ktr ())) :
    comp_sched_src prog tid thl st =
      Tau (comp_sched_src prog tid' (thl.set tid (ktr ())) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inl1 (callE.Yield tid'))
    (fun _ : EventUnit.{g+1} => ktr ())) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_tgt_yield
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) (tid' : Nat) (ktr : Unit → LTreeΣ)
    (LOOKUP : thl[tid]? = some (b,
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventUnit.{g+1}
        (callE.Yield tid') ;; ktr ()))) :
    comp_sched_tgt mn prog tid thl st =
      Tau (comp_sched_tgt mn prog tid' (thl.set tid (b, ktr ())) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (b, Vis (sum1.inl1 (callE.Yield tid'))
    (fun _ : EventUnit.{g+1} => ktr ())) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_src_gettid
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (ktr : Nat → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        callE.GetTid ;; ktr x.down)) :
    comp_sched_src prog tid thl st =
      Tau (comp_sched_src prog tid (thl.set tid (ktr tid)) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inl1 callE.GetTid)
    (fun x : EventNat.{g+1} => ktr x.down)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_src_gettidU
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List LTreeΣ) (st : lstateT.{g+1} (GRAUR «Σ»))
    (ktr : EventNat.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        callE.GetTid ;; ktr x)) :
    comp_sched_src prog tid thl st =
      Tau (comp_sched_src prog tid (thl.set tid (ktr (ULift.up tid))) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (Vis (sum1.inl1 callE.GetTid)
    (fun x : EventNat.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_src
  rw [unfold_iterV]
  simp [LModTr.handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_tgt_gettid
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) (ktr : Nat → LTreeΣ)
    (LOOKUP : thl[tid]? = some (b,
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        callE.GetTid ;; ktr x.down))) :
    comp_sched_tgt mn prog tid thl st =
      Tau (comp_sched_tgt mn prog tid (thl.set tid (b, ktr tid)) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (b, Vis (sum1.inl1 callE.GetTid)
    (fun x : EventNat.{g+1} => ktr x.down)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  rfl

private theorem comp_sched_tgt_gettidU
    (mn : String) (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (tid : Nat) (thl : List (Bool × LTreeΣ)) (st : lstateT.{g+1} (GRAUR «Σ»))
    (b : Bool) (ktr : EventNat.{g+1} → LTreeΣ)
    (LOOKUP : thl[tid]? = some (b,
      (x <- trigger (E := callE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»)) EventNat.{g+1}
        callE.GetTid ;; ktr x))) :
    comp_sched_tgt mn prog tid thl st =
      Tau (comp_sched_tgt mn prog tid (thl.set tid (b, ktr (ULift.up tid))) st) := by
  unfold trigger ITree.trigger at LOOKUP
  rw [itreeS.bind_vis] at LOOKUP
  simp [itreeS.bind_ret_l] at LOOKUP
  change thl[tid]? = some (b, Vis (sum1.inl1 callE.GetTid)
    (fun x : EventNat.{g+1} => ktr x)) at LOOKUP
  unfold comp_sched_tgt
  rw [unfold_iterV]
  simp [proph_handle_callE, LOOKUP, Tau, Vis, go, observe]
  unfold itreeV_itree
  rw [itreeS.bind_tau]
  rw [itreeS.bind_ret_l]
  unfold LModTr.interp_stateE
  rw [itreeS.interp_state_tau]
  rw [itreeS.map_tau]
  rfl

private theorem List_forall_set {A : Type u} {P : A → Prop}
    {xs : List A} {i : Nat} {x : A}
    (H : List.Forall P xs) (Hx : P x) : List.Forall P (xs.set i x) := by
  rw [List.forall_iff_forall_mem] at H ⊢
  intro y hy
  rcases List.mem_or_eq_of_mem_set hy with hy' | rfl
  · exact H y hy'
  · exact Hx

private theorem List_forall₂_set {A : Type u} {B : Type v} {R : A → B → Prop}
    {xs : List A} {ys : List B} {i : Nat} {x : A} {y : B}
    (H : List.Forall₂ R xs ys) (Hxy : R x y) :
    List.Forall₂ R (xs.set i x) (ys.set i y) := by
  apply List.forall₂_of_length_eq_of_get
  · simp [List.length_set, H.length_eq]
  · intro j hjx hjy
    by_cases hij : i = j
    · subst j
      by_cases hltx : i < xs.length
      · have hlty : i < ys.length := by simpa [H.length_eq] using hltx
        simpa [List.getElem_set, hltx, hlty] using Hxy
      · exact False.elim (hltx (by simpa [List.length_set] using hjx))
    · have hjx0 : j < xs.length := by simpa [List.length_set] using hjx
      have hjy0 : j < ys.length := by simpa [List.length_set] using hjy
      simpa [List.getElem_set, hij] using H.get hjx0 hjy0

private theorem List_forall_append_singleton {A : Type u} {P : A → Prop}
    {xs : List A} {x : A}
    (H : List.Forall P xs) (Hx : P x) : List.Forall P (xs ++ [x]) := by
  rw [List.forall_iff_forall_mem] at H ⊢
  intro y hy
  rcases List.mem_append.mp hy with hy' | hy'
  · exact H y hy'
  · have hyx : y = x := by
      simpa using hy'
    subst y
    exact Hx

private theorem List_forall₂_append_singleton {A : Type u} {B : Type v}
    {R : A → B → Prop} {xs : List A} {ys : List B} {x : A} {y : B}
    (H : List.Forall₂ R xs ys) (Hxy : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction H with
  | nil =>
      constructor
      · exact Hxy
      · constructor
  | cons h _ ih =>
      constructor
      · exact h
      · exact ih

private theorem map_snd_set (xs : List (Bool × LTreeΣ)) (i : Nat) (b : Bool)
    (x : LTreeΣ) :
    List.map Prod.snd (xs.set i (b, x)) = (List.map Prod.snd xs).set i x := by
  induction xs generalizing i with
  | nil =>
      cases i <;> rfl
  | cons hd tl ih =>
      cases i with
      | zero => rfl
      | succ i => simp [List.set, ih]

private theorem getElem?_omap_id {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} (m : GMap K (Option A)) (k : K) :
    (omap_id m)[k]? = (m[k]?).bind id := by
  simpa [PartialMap.get?] using (lookup_omap_id m k)

private theorem getElem?_insert {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} {m : GMap K A} {k : K} {x : A} :
    (PartialMap.insert m k x)[k]? = some x := by
  simpa [PartialMap.get?] using (Iris.Std.lookup_insert (M := GMap K) (K := K))

private theorem getElem?_insert_ne {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} {m : GMap K A} {i j : K} {x : A} (h : i ≠ j) :
    (PartialMap.insert m i x)[j]? = m[j]? := by
  simpa [PartialMap.get?] using (Iris.Std.lookup_insert_ne (M := GMap K) (K := K)
    (m := m) (i := i) (j := j) (x := x) h)

private theorem getElem?_singleton {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {A : Type v} {k : K} {x : A} :
    (PartialMap.singleton k x : GMap K A)[k]? = some x := by
  simpa [PartialMap.get?] using (Iris.Std.lookup_singleton (M := GMap K) (K := K)
    (i := k) (x := x))

private theorem getElem?_singleton_ne {K : Type u} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] {A : Type v} {i j : K} {x : A} (h : i ≠ j) :
    (PartialMap.singleton i x : GMap K A)[j]? = none := by
  simpa [PartialMap.get?] using (Iris.Std.lookup_singleton_ne (M := GMap K) (K := K)
    (i := i) (j := j) (x := x) h)

omit [prophGS «Σ»] in
private theorem proph_newI_tau_ret (arg : Any.t.{g+1}) :
    proph_newI (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») arg =
      Tau (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny) := by
  unfold proph_newI ModTr.trans_fnsem ModTr.trans SB.sandbox_body SModTr.trans_fnsem
  unfold ProphecyI.«new» unitAny
  simp [SModTr.HoareFun, SBRed.tau, SRed.ret, SBRed.ret, interpV_tau, interpV_ret]

omit [prophGS «Σ»] in
private theorem proph_resolveI_tau_ret (arg : Any.t.{g+1}) :
    proph_resolveI (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») arg =
      Tau (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny) := by
  unfold proph_resolveI ModTr.trans_fnsem ModTr.trans SB.sandbox_body SModTr.trans_fnsem
  unfold ProphecyI.resolve unitAny
  simp [SModTr.HoareFun, SBRed.tau, SRed.ret, SBRed.ret, interpV_tau, interpV_ret]

omit [prophGS «Σ»] in
private theorem proph_closeI_tau_ret (arg : Any.t.{g+1}) :
    proph_closeI (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») arg =
      Tau (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny) := by
  unfold proph_closeI ModTr.trans_fnsem ModTr.trans SB.sandbox_body SModTr.trans_fnsem
  unfold ProphecyI.close unitAny
  simp [SModTr.HoareFun, SBRed.tau, SRed.ret, SBRed.ret, interpV_tau, interpV_ret]

omit [prophGS «Σ»] in
private theorem prophecyI_direct_lookup_tau_ret
    (mn fn : String) (r : GRAUR «Σ»)
    (bd : Any.t.{g+1} → LTreeΣ) (arg : Any.t.{g+1})
    (Hprop : is_prophecy_fn mn fn)
    (FIND : LMod.prog (Mod.to_lmod
      (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r) fn = some bd) :
    bd arg = Tau (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny) := by
  rcases Hprop with hnew | hresolve | hclose
  · subst fn
    unfold LMod.prog Mod.to_lmod LMod.fnsems ProphecyI.t SMod.to_mod Mod.fnsems
      SMod.fnsems ProphecyI.Mod ProphecyI.fnsems at FIND
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND
    simp [PartialMap.get?, getElem?_insert, getElem?_insert_ne, getElem?_singleton,
      Prophecy.«new», Prophecy.resolve, Prophecy.close,
      fn_name, fnsig, SMod.fnsem_to_mod, proph_newI, proph_closeI] at FIND
    subst bd
    exact proph_newI_tau_ret (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») arg
  · subst fn
    unfold LMod.prog Mod.to_lmod LMod.fnsems ProphecyI.t SMod.to_mod Mod.fnsems
      SMod.fnsems ProphecyI.Mod ProphecyI.fnsems at FIND
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND
    simp [PartialMap.get?, getElem?_insert, getElem?_insert_ne, getElem?_singleton,
      Prophecy.«new», Prophecy.resolve, Prophecy.close,
      fn_name, fnsig, SMod.fnsem_to_mod, proph_newI, proph_closeI] at FIND
    subst bd
    exact proph_newI_tau_ret (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») arg
  · subst fn
    unfold LMod.prog Mod.to_lmod LMod.fnsems ProphecyI.t SMod.to_mod Mod.fnsems
      SMod.fnsems ProphecyI.Mod ProphecyI.fnsems at FIND
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND
    simp [PartialMap.get?, getElem?_insert, getElem?_insert_ne, getElem?_singleton,
      Prophecy.«new», Prophecy.resolve, Prophecy.close,
      fn_name, fnsig, SMod.fnsem_to_mod, proph_newI, proph_closeI] at FIND
    subst bd
    exact proph_closeI_tau_ret (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») arg

omit [prophGS «Σ»] in
private theorem prophecyI_lmod_lookup_tau_ret
    (md : Mod.t.{g+1} «Σ») (mn fn : String) (r : GRAUR «Σ»)
    (bd : Any.t.{g+1} → LTreeΣ) (arg : Any.t.{g+1})
    (WF : Mod.wf
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
    (Hprop : is_prophecy_fn mn fn)
    (FIND : LMod.prog (Mod.to_lmod
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r) fn =
        some bd) :
    bd arg = Tau (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny) := by
  unfold LMod.prog at FIND
  rw [Mod.to_lmod_fnsems] at FIND
  cases hraw : PartialMap.get?
      (Mod.fnsems
        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
      (fname.funid fn) with
  | none =>
      simp [hraw] at FIND
  | some opt =>
      cases opt with
      | none =>
          simp [hraw] at FIND
      | some kb =>
          simp [hraw] at FIND
          subst bd
          have hinv := lookup_fnsems_inv md
            (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
            (fname.funid fn) (some kb) WF hraw
          rcases hinv with hleft | hright
          · rcases hleft with ⟨_, hI_none⟩
            have hnone : LMod.prog (Mod.to_lmod
                (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r) fn =
                none := by
              unfold LMod.prog
              rw [Mod.to_lmod_fnsems, hI_none]
              rfl
            rcases Hprop with hnew | hresolve | hclose
            · subst fn
              unfold LMod.prog Mod.to_lmod LMod.fnsems ProphecyI.t SMod.to_mod
                Mod.fnsems SMod.fnsems ProphecyI.Mod ProphecyI.fnsems at hnone
              simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at hnone
              simp [PartialMap.get?, getElem?_insert, getElem?_insert_ne, getElem?_singleton,
                Prophecy.«new», Prophecy.resolve, Prophecy.close,
                fn_name, fnsig, SMod.fnsem_to_mod, proph_newI, proph_closeI] at hnone
            · subst fn
              unfold LMod.prog Mod.to_lmod LMod.fnsems ProphecyI.t SMod.to_mod
                Mod.fnsems SMod.fnsems ProphecyI.Mod ProphecyI.fnsems at hnone
              simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at hnone
              simp [PartialMap.get?, getElem?_insert, getElem?_insert_ne, getElem?_singleton,
                Prophecy.«new», Prophecy.resolve, Prophecy.close,
                fn_name, fnsig, SMod.fnsem_to_mod, proph_newI, proph_closeI] at hnone
            · subst fn
              unfold LMod.prog Mod.to_lmod LMod.fnsems ProphecyI.t SMod.to_mod
                Mod.fnsems SMod.fnsems ProphecyI.Mod ProphecyI.fnsems at hnone
              simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at hnone
              simp [PartialMap.get?, getElem?_insert, getElem?_insert_ne, getElem?_singleton,
                Prophecy.«new», Prophecy.resolve, Prophecy.close,
                fn_name, fnsig, SMod.fnsem_to_mod, proph_newI, proph_closeI] at hnone
          · rcases hright with ⟨_, hI⟩
            have hIprog : LMod.prog (Mod.to_lmod
                (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r) fn =
                some (ModTr.trans_fnsem (SB.sandbox_body kb)) := by
              unfold LMod.prog
              rw [Mod.to_lmod_fnsems, hI]
              rfl
            exact prophecyI_direct_lookup_tau_ret (Γ := Γ) (α := α) (β := β)
              (τ := τ) («Σ» := «Σ») mn fn r
              (ModTr.trans_fnsem (SB.sandbox_body kb)) arg Hprop hIprog

private theorem mod_proph_comp_sim_sched
    (prog : String → Option (Any.t.{g+1} → LTreeΣ))
    (FUN_TAKE : ∀ fn bd arg, prog fn = some bd → take_is_prop (bd arg))
    (FUN_PROP_TAU : ∀ fn bd arg,
      is_prophecy_fn mn fn → prog fn = some bd →
        bd arg = Tau (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny))
    (tid : Nat) (thl_src : List LTreeΣ) (thl_tgt : List (Bool × LTreeΣ))
    (st : lstateT.{g+1} (GRAUR «Σ»))
    (REL : List.Forall₂ thread_rel thl_src thl_tgt)
    (WFS : List.Forall take_is_prop thl_src)
    (WFT : List.Forall take_is_prop (List.map Prod.snd thl_tgt)) :
    comp_sim (comp_sched_src prog tid thl_src st)
      (comp_sched_tgt mn prog tid thl_tgt st) := by
  let gf := @_comp_sim.{g+1}
  let Rel : Beh.L.{g+1} → Beh.L.{g+1} → Prop :=
    fun src tgt =>
      ∃ tid thl_src thl_tgt st,
        src = comp_sched_src prog tid thl_src st ∧
        tgt = comp_sched_tgt mn prog tid thl_tgt st ∧
        List.Forall₂ thread_rel thl_src thl_tgt ∧
        List.Forall take_is_prop thl_src ∧
        List.Forall take_is_prop (List.map Prod.snd thl_tgt)
  have hmain : Rel <2= comp_sim := by
    change Rel <2= paco2 gf Bot2
    apply paco2_acc gf Rel Bot2
    intro rr hbase hco src tgt hrel
    rcases hrel with
      ⟨tid, thl_src, thl_tgt, st, rfl, rfl, REL, WFS, WFT⟩
    cases hsrc : thl_src[tid]? with
    | none =>
        have htgt : thl_tgt[tid]? = none := by
          apply Iris.Std.List.lookup_ge_None_2
          have hge := Iris.Std.List.lookup_ge_None_1 hsrc
          have hlen := List.Forall₂.length_eq REL
          omega
        rw [comp_sched_src_none prog tid thl_src st hsrc]
        rw [comp_sched_tgt_none mn prog tid thl_tgt st htgt]
        exact paco2_mon gf _ _ Bot2 rr comp_sim_tau_impossibleU hbase
    | some itr_src =>
        rcases thread_rel_load REL tid itr_src hsrc with
          ⟨⟨b, itr_tgt⟩, htgt, Hrel⟩
        cases b with
        | false =>
            have heq : itr_src = itr_tgt := Hrel
            subst itr_tgt
            have Hcur := take_is_prop_load WFS tid itr_src hsrc
            have Hstep := paco1_unfold _take_is_prop take_is_prop_mon Bot1 itr_src Hcur
            cases Hstep with
            | take_is_prop_ret retv =>
                cases tid with
                | zero =>
                    rw [comp_sched_src_ret_zero prog thl_src st retv hsrc]
                    rw [comp_sched_tgt_ret_zero mn prog thl_tgt st false retv htgt]
                    apply paco2_fold
                    apply _comp_sim.comp_tau
                    exact Or.inl (paco2_fold gf rr _ _ (_comp_sim.comp_ret retv))
                | succ tid =>
                    rw [comp_sched_src_ret_succ prog tid thl_src st retv hsrc]
                    rw [comp_sched_tgt_ret_succ mn prog tid thl_tgt st false retv htgt]
                    exact paco2_mon gf _ _ Bot2 rr comp_sim_tau_impossibleU hbase
            | take_is_prop_tau itr NEXT =>
                rw [comp_sched_src_tau prog tid thl_src st itr hsrc]
                rw [comp_sched_tgt_tau mn prog tid thl_tgt st false itr htgt]
                apply paco2_fold
                apply _comp_sim.comp_tau
                apply Or.inr
                apply hco
                exact ⟨tid, thl_src.set tid itr, thl_tgt.set tid (false, itr), st,
                  rfl, rfl, List_forall₂_set REL rfl,
                  List_forall_set WFS (take_is_prop_of_upaco_bot NEXT), by
                    rw [map_snd_set]
                    exact List_forall_set WFT (take_is_prop_of_upaco_bot NEXT)⟩
            | take_is_prop_callE X e ktr NEXT =>
                cases e with
                | Call fn arg =>
                    cases hfind : prog fn with
                    | none =>
                        rw [comp_sched_src_call_none prog tid thl_src st fn arg ktr hsrc hfind]
                        rw [comp_sched_tgt_call_none_false mn prog tid thl_tgt st fn arg ktr
                          htgt hfind]
                        exact paco2_mon gf _ _ Bot2 rr comp_sim_tau_impossibleU hbase
                    | some bd =>
                        rw [comp_sched_src_call_some prog tid thl_src st fn arg ktr bd
                          hsrc hfind]
                        rw [comp_sched_tgt_call_some_false mn prog tid thl_tgt st fn arg ktr
                          bd htgt hfind]
                        have Hbody : take_is_prop (x <- bd arg ;; Tau (ktr x)) := by
                          apply take_is_prop_bind
                          · exact FUN_TAKE fn bd arg hfind
                          · intro x
                            apply paco1_fold
                            exact _take_is_prop.take_is_prop_tau (ktr x) (NEXT x)
                        by_cases Hprop : is_prophecy_fn mn fn
                        · rw [ite_eq_left Hprop]
                          have Hbd := FUN_PROP_TAU fn bd arg Hprop hfind
                          have Hthread : thread_rel (x <- bd arg ;; Tau (ktr x))
                              (true,
                                proph_call_marker fn arg ;;; x <- bd arg ;; Tau (ktr x)) := by
                            unfold thread_rel
                            left
                            refine ⟨fn, arg, ktr unitAny, ?_, ?_⟩
                            · simp [Hbd, itreeS.bind_tau, itreeS.bind_ret_l]
                            · simp [Hbd, itreeS.bind_tau, itreeS.bind_ret_l]
                          have Htarget : take_is_prop
                              (proph_call_marker fn arg ;;; x <- bd arg ;; Tau (ktr x)) := by
                            unfold proph_call_marker
                            apply paco1_fold
                            apply _take_is_prop.take_is_prop_io
                            intro _
                            exact Or.inl Hbody
                          apply paco2_fold
                          apply _comp_sim.comp_tau
                          apply Or.inr
                          apply hco
                          exact ⟨tid, thl_src.set tid (x <- bd arg ;; Tau (ktr x)),
                            thl_tgt.set tid
                              (true,
                                proph_call_marker fn arg ;;; x <- bd arg ;; Tau (ktr x)),
                            st, rfl, rfl, List_forall₂_set REL Hthread,
                            List_forall_set WFS Hbody, by
                              rw [map_snd_set]
                              exact List_forall_set WFT Htarget⟩
                        · rw [ite_eq_right Hprop]
                          apply paco2_fold
                          apply _comp_sim.comp_tau
                          apply Or.inr
                          apply hco
                          exact ⟨tid, thl_src.set tid (x <- bd arg ;; Tau (ktr x)),
                            thl_tgt.set tid (false, x <- bd arg ;; Tau (ktr x)),
                            st, rfl, rfl, List_forall₂_set REL rfl,
                            List_forall_set WFS Hbody, by
                              rw [map_snd_set]
                              exact List_forall_set WFT Hbody⟩
                | Spawn fn arg =>
                    cases hfind : prog fn with
                    | none =>
                        rw [comp_sched_src_spawn_noneU prog tid thl_src st fn arg ktr
                          hsrc hfind]
                        rw [comp_sched_tgt_spawn_none_falseU mn prog tid thl_tgt st fn arg
                          ktr htgt hfind]
                        exact paco2_mon gf _ _ Bot2 rr comp_sim_tau_impossibleU hbase
                    | some bd =>
                        rw [comp_sched_src_spawn_someU prog tid thl_src st fn arg ktr bd
                          hsrc hfind]
                        rw [comp_sched_tgt_spawn_some_falseU mn prog tid thl_tgt st fn arg ktr
                          bd htgt hfind]
                        have hlen : thl_src.length = thl_tgt.length :=
                          List.Forall₂.length_eq REL
                        have HcurRel : thread_rel (ktr (ULift.up thl_src.length))
                            (false, ktr (ULift.up thl_tgt.length)) := by
                          simpa [thread_rel, hlen]
                        have HcurSrc : take_is_prop (ktr (ULift.up thl_src.length)) :=
                          take_is_prop_of_upaco_bot (NEXT (ULift.up thl_src.length))
                        have HcurTgt : take_is_prop (ktr (ULift.up thl_tgt.length)) :=
                          take_is_prop_of_upaco_bot (NEXT (ULift.up thl_tgt.length))
                        by_cases Hprop : is_prophecy_fn mn fn
                        · rw [ite_eq_left Hprop]
                          have Hbd := FUN_PROP_TAU fn bd arg Hprop hfind
                          have HnewRel : thread_rel (bd arg)
                              (true, proph_call_marker fn arg ;;; bd arg) := by
                            unfold thread_rel
                            right
                            refine ⟨fn, arg, ?_, ?_⟩
                            · simp [Hbd, (show unitAny = CRIS.unitAny.{g+1} by rfl)]
                            · simp [Hbd, (show unitAny = CRIS.unitAny.{g+1} by rfl)]
                          have HnewTgt : take_is_prop
                              (proph_call_marker fn arg ;;; bd arg) := by
                            unfold proph_call_marker
                            apply paco1_fold
                            apply _take_is_prop.take_is_prop_io
                            intro _
                            exact Or.inl (FUN_TAKE fn bd arg hfind)
                          apply paco2_fold
                          apply _comp_sim.comp_tau
                          apply Or.inr
                          apply hco
                          exact ⟨tid,
                            (thl_src.set tid (ktr (ULift.up thl_src.length))) ++ [bd arg],
                            (thl_tgt.set tid (false, ktr (ULift.up thl_tgt.length))) ++
                              [(true, proph_call_marker fn arg ;;; bd arg)],
                            st, rfl, rfl,
                            List_forall₂_append_singleton
                              (List_forall₂_set REL HcurRel) HnewRel,
                            List_forall_append_singleton
                              (List_forall_set WFS HcurSrc) (FUN_TAKE fn bd arg hfind), by
                              rw [List.map_append, map_snd_set]
                              exact List_forall_append_singleton
                                (List_forall_set WFT HcurTgt) HnewTgt⟩
                        · rw [ite_eq_right Hprop]
                          apply paco2_fold
                          apply _comp_sim.comp_tau
                          apply Or.inr
                          apply hco
                          exact ⟨tid,
                            (thl_src.set tid (ktr (ULift.up thl_src.length))) ++ [bd arg],
                            (thl_tgt.set tid (false, ktr (ULift.up thl_tgt.length))) ++
                              [(false, bd arg)],
                            st, rfl, rfl,
                            List_forall₂_append_singleton
                              (List_forall₂_set REL HcurRel) rfl,
                            List_forall_append_singleton
                              (List_forall_set WFS HcurSrc) (FUN_TAKE fn bd arg hfind), by
                              rw [List.map_append, map_snd_set]
                              exact List_forall_append_singleton
                                (List_forall_set WFT HcurTgt) (FUN_TAKE fn bd arg hfind)⟩
                | Yield tid' =>
                    rw [comp_sched_src_yield prog tid thl_src st tid'
                      (fun _ : Unit => ktr PUnit.unit) hsrc]
                    rw [comp_sched_tgt_yield mn prog tid thl_tgt st false tid'
                      (fun _ : Unit => ktr PUnit.unit) htgt]
                    apply paco2_fold
                    apply _comp_sim.comp_tau
                    apply Or.inr
                    apply hco
                    exact ⟨tid', thl_src.set tid (ktr PUnit.unit),
                      thl_tgt.set tid (false, ktr PUnit.unit), st, rfl, rfl,
                      List_forall₂_set REL rfl,
                      List_forall_set WFS (take_is_prop_of_upaco_bot (NEXT PUnit.unit)), by
                        rw [map_snd_set]
                        exact List_forall_set WFT
                          (take_is_prop_of_upaco_bot (NEXT PUnit.unit))⟩
                | GetTid =>
                    rw [comp_sched_src_gettidU prog tid thl_src st ktr hsrc]
                    rw [comp_sched_tgt_gettidU mn prog tid thl_tgt st false ktr htgt]
                    apply paco2_fold
                    apply _comp_sim.comp_tau
                    apply Or.inr
                    apply hco
                    exact ⟨tid, thl_src.set tid (ktr (ULift.up tid)),
                      thl_tgt.set tid (false, ktr (ULift.up tid)), st, rfl, rfl,
                      List_forall₂_set REL rfl,
                      List_forall_set WFS
                        (take_is_prop_of_upaco_bot (NEXT (ULift.up tid))), by
                        rw [map_snd_set]
                        exact List_forall_set WFT
                          (take_is_prop_of_upaco_bot (NEXT (ULift.up tid)))⟩
            | take_is_prop_stateE X e ktr NEXT =>
                cases e with
                | SUpdate run =>
                    rw [comp_sched_src_supdate prog tid thl_src st run ktr hsrc]
                    rw [comp_sched_tgt_supdate mn prog tid thl_tgt st false run ktr htgt]
                    apply paco2_fold
                    apply _comp_sim.comp_tau
                    apply Or.inr
                    apply hco
                    exact ⟨tid, thl_src.set tid (ktr (run st).2),
                      thl_tgt.set tid (false, ktr (run st).2), (run st).1,
                      rfl, rfl, List_forall₂_set REL rfl,
                      List_forall_set WFS
                        (take_is_prop_of_upaco_bot (NEXT (run st).2)), by
                        rw [map_snd_set]
                        exact List_forall_set WFT
                          (take_is_prop_of_upaco_bot (NEXT (run st).2))⟩
            | take_is_prop_choose X ktr NEXT =>
                rw [comp_sched_src_core prog tid thl_src st (coreE.Choose X) ktr hsrc]
                rw [comp_sched_tgt_choose mn prog tid thl_tgt st false ktr htgt]
                apply paco2_fold
                apply _comp_sim.comp_choose
                intro x
                apply Or.inl
                apply paco2_fold
                apply _comp_sim.comp_tau
                apply Or.inr
                apply hco
                exact ⟨tid, thl_src.set tid (ktr x), thl_tgt.set tid (false, ktr x),
                  st, rfl, rfl, List_forall₂_set REL rfl,
                  List_forall_set WFS (take_is_prop_of_upaco_bot (NEXT x)), by
                    rw [map_snd_set]
                    exact List_forall_set WFT (take_is_prop_of_upaco_bot (NEXT x))⟩
            | take_is_prop_take X ktr e NEXT =>
                rcases e with ⟨P, rfl⟩
                rw [comp_sched_src_core prog tid thl_src st
                  (coreE.Take (EventProp.{g+1} P)) ktr hsrc]
                rw [comp_sched_tgt_take mn prog tid thl_tgt st false ktr htgt]
                apply paco2_fold
                apply _comp_sim.comp_take
                intro x
                apply Or.inl
                apply paco2_fold
                apply _comp_sim.comp_tau
                apply Or.inr
                apply hco
                exact ⟨tid, thl_src.set tid (ktr x), thl_tgt.set tid (false, ktr x),
                  st, rfl, rfl, List_forall₂_set REL rfl,
                  List_forall_set WFS (take_is_prop_of_upaco_bot (NEXT x)), by
                    rw [map_snd_set]
                    exact List_forall_set WFT (take_is_prop_of_upaco_bot (NEXT x))⟩
            | take_is_prop_io I O fn args ktr NEXT =>
                rw [comp_sched_src_core prog tid thl_src st
                  (coreE.IO (O := O) (I := I) fn args) ktr hsrc]
                rw [comp_sched_tgt_io_false mn prog tid thl_tgt st fn args ktr htgt]
                apply paco2_fold
                apply _comp_sim.comp_io
                intro x
                apply Or.inl
                apply paco2_fold
                apply _comp_sim.comp_tau
                apply Or.inr
                apply hco
                exact ⟨tid, thl_src.set tid (ktr x), thl_tgt.set tid (false, ktr x),
                  st, rfl, rfl, List_forall₂_set REL rfl,
                  List_forall_set WFS (take_is_prop_of_upaco_bot (NEXT x)), by
                    rw [map_snd_set]
                    exact List_forall_set WFT (take_is_prop_of_upaco_bot (NEXT x))⟩
        | true =>
            rcases Hrel with Hmarker | Hret
            · rcases Hmarker with ⟨fn, arg, itr_cont, htgt_eq, hsrc_eq⟩
              have hsrc' : thl_src[tid]? =
                  some (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) (Tau itr_cont)) := by
                simpa [hsrc_eq] using hsrc
              have htgt' : thl_tgt[tid]? =
                  some (true,
                    proph_call_marker.{g+1} fn arg ;;;
                      Tau (E := lmodE.{g+1} (GRAUR «Σ»)) (Tau itr_cont)) := by
                simpa [htgt_eq] using htgt
              have Hcur := take_is_prop_load WFS tid
                (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) (Tau itr_cont)) hsrc'
              have Hwf : take_is_prop (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr_cont) :=
                take_is_prop_tau_inv Hcur
              rw [comp_sched_src_tau prog tid thl_src st
                (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr_cont) hsrc']
              rw [comp_sched_tgt_prophecy_marker_tau mn prog tid thl_tgt st
                fn arg (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr_cont) htgt']
              apply paco2_fold
              apply _comp_sim.comp_prophecy
              apply Or.inr
              apply hco
              exact ⟨tid,
                thl_src.set tid (Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr_cont),
                thl_tgt.set tid (false, Tau (E := lmodE.{g+1} (GRAUR «Σ»)) itr_cont),
                st, rfl, rfl, List_forall₂_set REL rfl,
                List_forall_set WFS Hwf, by
                  rw [map_snd_set]
                  exact List_forall_set WFT Hwf⟩
            · rcases Hret with ⟨fn, arg, htgt_eq, hsrc_eq⟩
              have hsrc' : thl_src[tid]? =
                  some (Tau (E := lmodE.{g+1} (GRAUR «Σ»))
                    (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny)) := by
                simpa [hsrc_eq] using! hsrc
              have htgt' : thl_tgt[tid]? =
                  some (true,
                    proph_call_marker.{g+1} fn arg ;;;
                      Tau (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny)) := by
                simpa [htgt_eq] using! htgt
              have Hwf : take_is_prop (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny) := by
                apply paco1_fold
                exact _take_is_prop.take_is_prop_ret unitAny
              rw [comp_sched_src_tau prog tid thl_src st
                (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny) hsrc']
              rw [comp_sched_tgt_prophecy_marker_tau mn prog tid thl_tgt st
                fn arg (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny) htgt']
              apply paco2_fold
              apply _comp_sim.comp_prophecy
              apply Or.inr
              apply hco
              exact ⟨tid,
                thl_src.set tid (Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny),
                thl_tgt.set tid (false, Ret (E := lmodE.{g+1} (GRAUR «Σ»)) unitAny),
                st, rfl, rfl, List_forall₂_set REL rfl,
                List_forall_set WFS Hwf, by
                  rw [map_snd_set]
                  exact List_forall_set WFT Hwf⟩
  exact hmain _ _ ⟨tid, thl_src, thl_tgt, st, rfl, rfl, REL, WFS, WFT⟩

@[rocq_alias ProphIA.src_mod_wf]
theorem src_mod_wf (sp : specmap.{g+1} «Σ»)
    (WF : Mod.wf
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) :
    Mod.wf
      (md ★
        ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp) := by
  rcases Mod.add_wf_inv md
      (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) WF with
    ⟨WFmd, _WFI, DISJ, ND⟩
  apply Mod.add_wf
  · exact WFmd
  · constructor
    · intro f x hx
      cases x with
      | none =>
          exact False.elim (prophecyA_fnsems_not_none (mn := mn) sp f hx)
      | some _ =>
          rfl
    · simp [Mod.scopes, ProphecyA.t, SMod.to_mod, SMod.scopes, ProphecyA.Mod,
        ProphecyA.scopes]
  · intro f hboth
    rcases hboth with ⟨hmd, hA⟩
    apply DISJ f
    constructor
    · exact hmd
    · exact prophecyA_fnsems_dom_to_initial (mn := mn) sp f hA
  · simpa [Mod.scopes, ProphecyI.t, ProphecyA.t, SMod.to_mod, SMod.scopes, ProphecyI.Mod,
      ProphecyA.Mod, ProphecyI.scopes, ProphecyA.scopes] using ND

@[rocq_alias ProphIA.mod_proph_comp_sim]
theorem mod_proph_comp_sim
    (Hreal : real_mod md)
    (WF : Mod.wf
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) :
    ∀ (arg : Any.t.{g+1}) (r : GRAUR «Σ»),
      comp_sim
        (LMod.compile (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r) arg)
        (proph_compile (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r) mn arg) := by
  intro arg r
  cases hentry : PartialMap.get?
      (LMod.fnsems
        (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r))
      fname.entry with
  | none =>
      unfold LMod.compile proph_compile
      simp [hentry, unwrapU, impossibleU_bind]
      exact comp_sim_impossibleU
  | some i =>
      unfold LMod.compile proph_compile
      rw [hentry]
      simp [unwrapU, itreeS.bind_ret_l]
      change comp_sim
        (comp_sched_src (LMod.prog
          (Mod.to_lmod
            (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r))
          0 [i arg]
          (LMod.initial_st
            (Mod.to_lmod
              (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r)))
        (comp_sched_tgt mn (LMod.prog
          (Mod.to_lmod
            (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r))
          0 [(false, i arg)]
          (LMod.initial_st
            (Mod.to_lmod
              (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r)))
      apply mod_proph_comp_sim_sched
      · intro fn bd arg FIND
        exact mod_take_is_prop (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
          (md := md) (mn := mn) r (fname.funid fn) bd arg Hreal (by
            unfold LMod.prog at FIND
            exact FIND)
      · intro fn bd arg Hprop FIND
        exact prophecyI_lmod_lookup_tau_ret (Γ := Γ) (α := α) (β := β)
          (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) (fn := fn) r bd arg
          WF Hprop (by
            unfold LMod.prog at FIND
            exact FIND)
      · constructor
        · rfl
        · constructor
      · rw [List.forall_iff_forall_mem]
        intro itr hitr
        simp at hitr
        subst itr
        exact mod_take_is_prop (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
          (md := md) (mn := mn) r fname.entry i arg Hreal hentry
      · rw [List.forall_iff_forall_mem]
        intro bitr hitr
        simp at hitr
        subst bitr
        exact mod_take_is_prop (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
          (md := md) (mn := mn) r fname.entry i arg Hreal hentry

@[rocq_alias ProphIA.prophecy_tgt_exbeh_exists]
theorem prophecy_tgt_exbeh_exists
    (Hreal : real_mod md)
    (WF : Mod.wf
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) :
    ∀ (arg : Any.t.{g+1}) (r : GRAUR «Σ») (tr : Tr.t.{g+1}),
      Beh.of_itree
        (LMod.compile (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r) arg)
        tr →
      ∃ extr : ExTr.t.{g+1},
        tr_extr_relation tr extr ∧
          ExBeh.of_itree
            (proph_compile (Mod.to_lmod
              (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r)
              mn arg)
            extr := by
  intro arg r tr BEH
  exact comp_sim_tgt_extr_exists
    (LMod.compile (Mod.to_lmod
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r) arg)
    (proph_compile (Mod.to_lmod
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) r) mn arg)
    tr BEH
    (mod_proph_comp_sim (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
      (md := md) (mn := mn) Hreal WF arg r)

private theorem prophecyA_entry_fnsems_none (sp : specmap.{g+1} «Σ») :
    PartialMap.get?
        (Mod.fnsems
          (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp))
        fname.entry = none := by
  unfold ProphecyA.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyA.Mod ProphecyA.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id]
  rw [getElem?_insert_ne (h := by intro h; cases h)]
  rw [getElem?_insert_ne (h := by intro h; cases h)]
  rw [getElem?_singleton_ne (h := by intro h; cases h)]
  rfl

private theorem prophecyI_entry_fnsems_none :
    PartialMap.get?
        (Mod.fnsems (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
        fname.entry = none := by
  unfold ProphecyI.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyI.Mod ProphecyI.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id]
  rw [getElem?_insert_ne (h := by intro h; cases h)]
  rw [getElem?_insert_ne (h := by intro h; cases h)]
  rw [getElem?_singleton_ne (h := by intro h; cases h)]
  rfl

private theorem prophecyIA_entry_lmod_fnsems_eq
    (sp : specmap.{g+1} «Σ») (r_src r_tgt : GRAUR «Σ») :
    PartialMap.get?
        (LMod.fnsems
          (Mod.to_lmod
            (md ★
              ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                («Σ» := «Σ») mn sp)
            r_src))
        fname.entry =
      PartialMap.get?
        (LMod.fnsems
          (Mod.to_lmod
            (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
            r_tgt))
        fname.entry := by
  rw [Mod.to_lmod_fnsems, Mod.to_lmod_fnsems]
  rw [Mod.fnsems_add, Mod.fnsems_add]
  rw [lookup_union_with_uwnd, lookup_union_with_uwnd]
  rw [prophecyA_entry_fnsems_none (Γ := Γ) (α := α) (β := β) (τ := τ)
      («Σ» := «Σ») (mn := mn) sp]
  rw [prophecyI_entry_fnsems_none (Γ := Γ) (α := α) (β := β)
      («Σ» := «Σ») (mn := mn)]

private theorem prophecyIA_initial_st_eq (sp : specmap.{g+1} «Σ») :
    Mod.initial_st
        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn) =
      Mod.initial_st
        (md ★
          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp) := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro k
  unfold Mod.add Mod.initial_st ProphecyI.t ProphecyA.t SMod.to_mod SMod.initial_st
    ProphecyI.Mod ProphecyA.Mod
  change (union_with_uwnd (Mod.initial_st md) (∅ : initMap.{g+1}))[k]? =
    (union_with_uwnd (Mod.initial_st md) (∅ : initMap.{g+1}))[k]?
  rfl

private theorem prophecyI_entry_lmod_lookup_from_md (r : GRAUR «Σ»)
    {i : Any.t.{g+1} → LTreeΣ}
    (FIND :
      PartialMap.get?
          (LMod.fnsems
            (Mod.to_lmod
              (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
              r))
          fname.entry = some i) :
    (Std.ExtTreeMap.map
        (fun _ kb => ModTr.trans_fnsem (SB.sandbox_body kb))
        (omap_id (Mod.fnsems md)))[fname.entry]? = some i := by
  rw [Mod.to_lmod_fnsems] at FIND
  rw [Mod.fnsems_add, lookup_union_with_uwnd,
    prophecyI_entry_fnsems_none (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
      (mn := mn)] at FIND
  cases hmd : PartialMap.get? (Mod.fnsems md) fname.entry with
  | none =>
      rw [hmd] at FIND
      simp at FIND
  | some v =>
      rw [hmd] at FIND
      cases v with
      | none =>
          simp at FIND
      | some kb =>
          rcases kb with ⟨msk, bd⟩
          simp at FIND
          subst i
          have hmd' : (Mod.fnsems md)[fname.entry]? = some (some (msk, bd)) := by
            simpa [PartialMap.get?] using hmd
          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id, hmd']

private theorem prophecyA_new_lmod_lookup (sp : specmap.{g+1} «Σ»)
    (r : GRAUR «Σ»)
    (WF : Mod.wf
      (md ★ ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ») mn sp)) :
    LMod.prog
        (Mod.to_lmod
          (md ★
            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp)
          r)
        (fn_name (Prophecy.«new».{g} mn)) =
      some (proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ») sp) := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  have hrawA :
      PartialMap.get?
          (Mod.fnsems
            (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp))
          (fname.funid (fn_name (Prophecy.«new».{g} mn))) =
        some (some
          (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp
            (ProphecyA.mask («Σ» := «Σ»),
              (fsp_some (ProphecyA.new_spec («Σ» := «Σ»)),
                fbody_trivial («Σ» := «Σ»))))) := by
    unfold ProphecyA.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyA.Mod
      ProphecyA.fnsems
    simp [PartialMap.get?, getElem?_insert]
  have hraw := Mod.lookup_add_r md
    (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp)
    (fname.funid (fn_name (Prophecy.«new».{g} mn)))
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp
      (ProphecyA.mask («Σ» := «Σ»),
        (fsp_some (ProphecyA.new_spec («Σ» := «Σ»)), fbody_trivial («Σ» := «Σ»))))
    WF hrawA
  simp [hraw, proph_newA, SMod.fnsem_to_mod]

private theorem proph_newI_eq_resolveI :
    proph_newI (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») =
      proph_resolveI (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») := by
  funext arg
  rw [proph_newI_tau_ret (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») arg,
    proph_resolveI_tau_ret (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») arg]

private theorem prophecyI_new_eq_resolve :
    ProphecyI.«new» («Σ» := «Σ») =
      ProphecyI.resolve («Σ» := «Σ») := by
  funext arg
  rfl

private theorem prophecyA_resolve_lmod_lookup (sp : specmap.{g+1} «Σ»)
    (r : GRAUR «Σ»)
    (WF : Mod.wf
      (md ★ ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ») mn sp)) :
    LMod.prog
        (Mod.to_lmod
          (md ★
            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp)
          r)
        (fn_name (Prophecy.resolve.{g} mn)) =
      some (proph_resolveA (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ») sp) := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  have hrawA :
      PartialMap.get?
          (Mod.fnsems
            (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp))
          (fname.funid (fn_name (Prophecy.resolve.{g} mn))) =
        some (some
          (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp
            (ProphecyA.mask («Σ» := «Σ»),
              (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)),
                fbody_trivial («Σ» := «Σ»))))) := by
    unfold ProphecyA.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyA.Mod
      ProphecyA.fnsems
    have hne_new :
        fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
          fname.funid (fn_name (Prophecy.resolve.{g} mn)) := by
      intro h
      injection h with hfn
      simp [fn_name, fnsig, Prophecy.«new», Prophecy.resolve] at hfn
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
    rw [getElem?_insert_ne (h := hne_new)]
    rw [getElem?_insert]
    simp [SMod.fnsem_to_mod]
  have hraw := Mod.lookup_add_r md
    (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp)
    (fname.funid (fn_name (Prophecy.resolve.{g} mn)))
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp
      (ProphecyA.mask («Σ» := «Σ»),
        (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)), fbody_trivial («Σ» := «Σ»))))
    WF hrawA
  simp [hraw, proph_resolveA, SMod.fnsem_to_mod]

private theorem prophecyA_close_lmod_lookup (sp : specmap.{g+1} «Σ»)
    (r : GRAUR «Σ»)
    (WF : Mod.wf
      (md ★ ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ») mn sp)) :
    LMod.prog
        (Mod.to_lmod
          (md ★
            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp)
          r)
        (fn_name (Prophecy.close.{g} mn)) =
      some (proph_closeA (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ») sp) := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  have hrawA :
      PartialMap.get?
          (Mod.fnsems
            (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp))
          (fname.funid (fn_name (Prophecy.close.{g} mn))) =
        some (some
          (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp
            (ProphecyA.mask («Σ» := «Σ»),
              (fsp_some (ProphecyA.close_spec («Σ» := «Σ»)),
                fbody_trivial («Σ» := «Σ»))))) := by
    unfold ProphecyA.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyA.Mod
      ProphecyA.fnsems
    have hne_new :
        fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
          fname.funid (fn_name (Prophecy.close.{g} mn)) := by
      intro h
      injection h with hfn
      simp [fn_name, fnsig, Prophecy.«new», Prophecy.close] at hfn
    have hne_resolve :
        fname.funid (fn_name (Prophecy.resolve.{g} mn)) ≠
          fname.funid (fn_name (Prophecy.close.{g} mn)) := by
      intro h
      injection h with hfn
      simp [fn_name, fnsig, Prophecy.resolve, Prophecy.close] at hfn
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
    rw [getElem?_insert_ne (h := hne_new)]
    rw [getElem?_insert_ne (h := hne_resolve)]
    rw [getElem?_singleton]
    simp [SMod.fnsem_to_mod]
  have hraw := Mod.lookup_add_r md
    (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp)
    (fname.funid (fn_name (Prophecy.close.{g} mn)))
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp
      (ProphecyA.mask («Σ» := «Σ»),
        (fsp_some (ProphecyA.close_spec («Σ» := «Σ»)), fbody_trivial («Σ» := «Σ»))))
    WF hrawA
  simp [hraw, proph_closeA, SMod.fnsem_to_mod]

private theorem prophecyI_new_lmod_lookup (r : GRAUR «Σ»)
    (WF : Mod.wf
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) :
    LMod.prog
        (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
          r)
        (fn_name (Prophecy.«new».{g} mn)) =
      some (proph_newI (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ»)) := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  have hrawI :
      PartialMap.get?
          (Mod.fnsems
            (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
          (fname.funid (fn_name (Prophecy.«new».{g} mn))) =
        some (some
          (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (ProphecyI.mask («Σ» := «Σ»),
              (none, ProphecyI.«new» («Σ» := «Σ»))))) := by
    unfold ProphecyI.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyI.Mod
      ProphecyI.fnsems
    simp [PartialMap.get?, getElem?_insert]
  have hraw := Mod.lookup_add_r md
    (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
    (fname.funid (fn_name (Prophecy.«new».{g} mn)))
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (ProphecyI.mask («Σ» := «Σ»), (none, ProphecyI.«new» («Σ» := «Σ»))))
    WF hrawI
  simp [hraw, proph_newI, SMod.fnsem_to_mod]

private theorem prophecyI_resolve_lmod_lookup (r : GRAUR «Σ»)
    (WF : Mod.wf
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) :
    LMod.prog
        (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
          r)
        (fn_name (Prophecy.resolve.{g} mn)) =
      some (proph_resolveI (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ»)) := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  have hrawI :
      PartialMap.get?
          (Mod.fnsems
            (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
          (fname.funid (fn_name (Prophecy.resolve.{g} mn))) =
        some (some
          (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (ProphecyI.mask («Σ» := «Σ»),
              (none, ProphecyI.«new» («Σ» := «Σ»))))) := by
    unfold ProphecyI.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyI.Mod
      ProphecyI.fnsems
    have hne_new :
        fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
          fname.funid (fn_name (Prophecy.resolve.{g} mn)) := by
      intro h
      injection h with hfn
      simp [fn_name, fnsig, Prophecy.«new», Prophecy.resolve] at hfn
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
    rw [getElem?_insert_ne (h := hne_new)]
    rw [getElem?_insert]
    simp [SMod.fnsem_to_mod]
  have hraw := Mod.lookup_add_r md
    (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
    (fname.funid (fn_name (Prophecy.resolve.{g} mn)))
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (ProphecyI.mask («Σ» := «Σ»), (none, ProphecyI.«new» («Σ» := «Σ»))))
    WF hrawI
  simp [hraw, proph_resolveI, SMod.fnsem_to_mod]
  rw [prophecyI_new_eq_resolve («Σ» := «Σ»)]

private theorem prophecyI_close_lmod_lookup (r : GRAUR «Σ»)
    (WF : Mod.wf
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)) :
    LMod.prog
        (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
          r)
        (fn_name (Prophecy.close.{g} mn)) =
      some (proph_closeI (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ»)) := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  have hrawI :
      PartialMap.get?
          (Mod.fnsems
            (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
          (fname.funid (fn_name (Prophecy.close.{g} mn))) =
        some (some
          (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (ProphecyI.mask («Σ» := «Σ»),
              (none, ProphecyI.close («Σ» := «Σ»))))) := by
    unfold ProphecyI.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyI.Mod
      ProphecyI.fnsems
    have hne_new :
        fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
          fname.funid (fn_name (Prophecy.close.{g} mn)) := by
      intro h
      injection h with hfn
      simp [fn_name, fnsig, Prophecy.«new», Prophecy.close] at hfn
    have hne_resolve :
        fname.funid (fn_name (Prophecy.resolve.{g} mn)) ≠
          fname.funid (fn_name (Prophecy.close.{g} mn)) := by
      intro h
      injection h with hfn
      simp [fn_name, fnsig, Prophecy.resolve, Prophecy.close] at hfn
    simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
    rw [getElem?_insert_ne (h := hne_new)]
    rw [getElem?_insert_ne (h := hne_resolve)]
    rw [getElem?_singleton]
    simp [SMod.fnsem_to_mod]
  have hraw := Mod.lookup_add_r md
    (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
    (fname.funid (fn_name (Prophecy.close.{g} mn)))
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (ProphecyI.mask («Σ» := «Σ»), (none, ProphecyI.close («Σ» := «Σ»))))
    WF hrawI
  simp [hraw, proph_closeI, SMod.fnsem_to_mod]

private theorem prophecyA_fnsems_none_of_not_prop (sp : specmap.{g+1} «Σ»)
    {fn : String} (Hnot : ¬ is_prophecy_fn mn fn) :
    PartialMap.get?
        (Mod.fnsems
          (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
            («Σ» := «Σ») mn sp))
        (fname.funid fn) = none := by
  unfold ProphecyA.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyA.Mod
    ProphecyA.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  rw [getElem?_insert_ne (h := by
    intro h
    injection h with hfn
    exact Hnot (Or.inl (Eq.symm hfn)))]
  rw [getElem?_insert_ne (h := by
    intro h
    injection h with hfn
    exact Hnot (Or.inr (Or.inl (Eq.symm hfn))))]
  rw [getElem?_singleton_ne (h := by
    intro h
    injection h with hfn
    exact Hnot (Or.inr (Or.inr (Eq.symm hfn))))]
  rfl

private theorem prophecyI_fnsems_none_of_not_prop {fn : String}
    (Hnot : ¬ is_prophecy_fn mn fn) :
    PartialMap.get?
        (Mod.fnsems (ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
        (fname.funid fn) = none := by
  unfold ProphecyI.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyI.Mod
    ProphecyI.fnsems
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map]
  rw [getElem?_insert_ne (h := by
    intro h
    injection h with hfn
    exact Hnot (Or.inl (Eq.symm hfn)))]
  rw [getElem?_insert_ne (h := by
    intro h
    injection h with hfn
    exact Hnot (Or.inr (Or.inl (Eq.symm hfn))))]
  rw [getElem?_singleton_ne (h := by
    intro h
    injection h with hfn
    exact Hnot (Or.inr (Or.inr (Eq.symm hfn))))]
  rfl

private theorem prophecyA_lmod_lookup_md_some_of_not_prop
    (sp : specmap.{g+1} «Σ») (r : GRAUR «Σ») {fn : String}
    {bd : Any.t.{g+1} → LTreeΣ} (Hnot : ¬ is_prophecy_fn mn fn)
    (FIND :
      (Std.ExtTreeMap.map
          (fun _ kb => ModTr.trans_fnsem (SB.sandbox_body kb))
          (omap_id (Mod.fnsems md)))[fname.funid fn]? = some bd) :
    LMod.prog
        (Mod.to_lmod
          (md ★
            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp)
          r)
        fn = some bd := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  rw [Mod.fnsems_add, lookup_union_with_uwnd,
    prophecyA_fnsems_none_of_not_prop (Γ := Γ) (α := α) (β := β) (τ := τ)
      («Σ» := «Σ») (mn := mn) sp Hnot]
  rw [Std.ExtTreeMap.getElem?_map] at FIND
  rw [getElem?_omap_id] at FIND
  cases hmd : (Mod.fnsems md)[fname.funid fn]? with
  | none =>
      have hmd_get : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = none := by
        simpa [PartialMap.get?] using hmd
      rw [hmd] at FIND
      rw [hmd_get]
      simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND
  | some opt =>
      have hmd_get : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = some opt := by
        simpa [PartialMap.get?] using hmd
      rw [hmd] at FIND
      rw [hmd_get]
      cases opt with
      | none =>
          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND
      | some kb =>
          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND ⊢
          exact FIND

private theorem prophecyI_lmod_lookup_md_some_of_not_prop (r : GRAUR «Σ»)
    {fn : String} {bd : Any.t.{g+1} → LTreeΣ} (Hnot : ¬ is_prophecy_fn mn fn)
    (FIND :
      (Std.ExtTreeMap.map
          (fun _ kb => ModTr.trans_fnsem (SB.sandbox_body kb))
          (omap_id (Mod.fnsems md)))[fname.funid fn]? = some bd) :
    LMod.prog
        (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
          r)
        fn = some bd := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  rw [Mod.fnsems_add, lookup_union_with_uwnd,
    prophecyI_fnsems_none_of_not_prop (Γ := Γ) (α := α) (β := β)
      («Σ» := «Σ») (mn := mn) Hnot]
  rw [Std.ExtTreeMap.getElem?_map] at FIND
  rw [getElem?_omap_id] at FIND
  cases hmd : (Mod.fnsems md)[fname.funid fn]? with
  | none =>
      have hmd_get : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = none := by
        simpa [PartialMap.get?] using hmd
      rw [hmd] at FIND
      rw [hmd_get]
      simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND
  | some opt =>
      have hmd_get : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = some opt := by
        simpa [PartialMap.get?] using hmd
      rw [hmd] at FIND
      rw [hmd_get]
      cases opt with
      | none =>
          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND
      | some kb =>
          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND ⊢
          exact FIND

private theorem prophecyA_lmod_lookup_md_none_of_not_prop
    (sp : specmap.{g+1} «Σ») (r : GRAUR «Σ») {fn : String}
    (Hnot : ¬ is_prophecy_fn mn fn)
    (FIND :
      (Std.ExtTreeMap.map
          (fun _ kb => ModTr.trans_fnsem (SB.sandbox_body kb))
          (omap_id (Mod.fnsems md)))[fname.funid fn]? = none) :
    LMod.prog
        (Mod.to_lmod
          (md ★
            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp)
          r)
        fn = none := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  rw [Mod.fnsems_add, lookup_union_with_uwnd,
    prophecyA_fnsems_none_of_not_prop (Γ := Γ) (α := α) (β := β) (τ := τ)
      («Σ» := «Σ») (mn := mn) sp Hnot]
  rw [Std.ExtTreeMap.getElem?_map] at FIND
  rw [getElem?_omap_id] at FIND
  cases hmd : (Mod.fnsems md)[fname.funid fn]? with
  | none =>
      have hmd_get : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = none := by
        simpa [PartialMap.get?] using hmd
      rw [hmd] at FIND
      rw [hmd_get]
      simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND ⊢
  | some opt =>
      have hmd_get : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = some opt := by
        simpa [PartialMap.get?] using hmd
      rw [hmd] at FIND
      rw [hmd_get]
      cases opt with
      | none =>
          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND ⊢
      | some kb =>
          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND

private theorem prophecyI_lmod_lookup_md_none_of_not_prop (r : GRAUR «Σ»)
    {fn : String} (Hnot : ¬ is_prophecy_fn mn fn)
    (FIND :
      (Std.ExtTreeMap.map
          (fun _ kb => ModTr.trans_fnsem (SB.sandbox_body kb))
          (omap_id (Mod.fnsems md)))[fname.funid fn]? = none) :
    LMod.prog
        (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
          r)
        fn = none := by
  unfold LMod.prog
  rw [Mod.to_lmod_fnsems]
  rw [Mod.fnsems_add, lookup_union_with_uwnd,
    prophecyI_fnsems_none_of_not_prop (Γ := Γ) (α := α) (β := β)
      («Σ» := «Σ») (mn := mn) Hnot]
  rw [Std.ExtTreeMap.getElem?_map] at FIND
  rw [getElem?_omap_id] at FIND
  cases hmd : (Mod.fnsems md)[fname.funid fn]? with
  | none =>
      have hmd_get : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = none := by
        simpa [PartialMap.get?] using hmd
      rw [hmd] at FIND
      rw [hmd_get]
      simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND ⊢
  | some opt =>
      have hmd_get : PartialMap.get? (Mod.fnsems md) (fname.funid fn) = some opt := by
        simpa [PartialMap.get?] using hmd
      rw [hmd] at FIND
      rw [hmd_get]
      cases opt with
      | none =>
          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND ⊢
      | some kb =>
          simp [PartialMap.get?, Std.ExtTreeMap.getElem?_map, getElem?_omap_id] at FIND

set_option maxHeartbeats 8000000 in
@[rocq_alias ProphIA.adequacy_aux]
theorem adequacy_aux
    (sp : specmap.{g+1} «Σ»)
    (rs_src rs_tgt rs_proph rs_prog_tgt rs_prog_src : GRAUR «Σ»)
    (proph_map : Prophecy.ID.{g} → ProphInst.{g})
    (free_ids : Prophecy.ID.{g} → Prop)
    (extr : ExTr.t.{g+1}) (thidx : Nat)
    (thl_src : List LTreeΣ) (thl_tgt : List (Bool × LTreeΣ))
    (pstore : GMap key (Option Any.t.{g+1}))
    (Hreal : real_mod md)
    (WFMODT : Mod.wf
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
    (VALID : ✓ rs_src)
    (REQ : rs_src ~~>₀ rs_tgt • rs_proph)
    (RS : rs_proph =
      iRes_singleton (prophGS.proph_name «Σ»)
        (proph_auth_r free_ids proph_map))
    (WF : List.Forall₂
      (wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      thl_src thl_tgt)
    (INV : ∀ id, ¬ free_ids id →
      ∃ obs_str,
        extrace_obs_stream_relation mn id (proph_map id).1 extr obs_str ∧
          ∀ i',
            consistent_sany (proph_map id).1
              (Prophecy.firstn
                (fun i => nth
                  (stream_app
                    (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                    (stream_map SAny.upcast obs_str)) i) i')
              (proph_map id).2.1)
    (TBEH :
      paco2 ExBeh._of_itreeF Bot2
        (x <-
          LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
            (iterV
              (proph_handle_callE mn
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
                    rs_prog_tgt)))
              (thidx, thl_tgt))
            (pstore, rs_tgt) ;;
          Ret (E := coreE.{g+1}) x.2)
        extr) :
    simg_ex false false extr
      (x <-
        LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
          (iterV
            (LModTr.handle_callE
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src)))
            (thidx, thl_src))
          (pstore, rs_src) ;;
        Ret (E := coreE.{g+1}) x.2)
      (x <-
        LModTr.interp_stateE (E := coreE.{g+1}) Any.t.{g+1}
          (iterV
            (proph_handle_callE mn
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
                  rs_prog_tgt)))
            (thidx, thl_tgt))
          (pstore, rs_tgt) ;;
        Ret (E := coreE.{g+1}) x.2) := by
  have WFMODS : Mod.wf
      (md ★
        ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn sp) :=
    src_mod_wf (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
      (md := md) (mn := mn) sp WFMODT
  let Rel : SimGExRel.{g+1} := fun ps pt extr0 src tgt =>
    (ps = false ∧ pt = false ∧
      ∃ (rs_src rs_tgt rs_proph rs_prog_tgt rs_prog_src : GRAUR «Σ»)
        (proph_map : Prophecy.ID.{g} → ProphInst.{g})
        (free_ids : Prophecy.ID.{g} → Prop)
        (thidx : Nat) (thl_src : List LTreeΣ) (thl_tgt : List (Bool × LTreeΣ))
        (pstore : GMap key (Option Any.t.{g+1})),
        src =
          comp_sched_src
            (LMod.prog
              (Mod.to_lmod
                (md ★
                  ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                    («Σ» := «Σ») mn sp)
                rs_prog_src))
            thidx thl_src (pstore, rs_src) ∧
        tgt =
          comp_sched_tgt mn
            (LMod.prog
              (Mod.to_lmod
                (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
                rs_prog_tgt))
            thidx thl_tgt (pstore, rs_tgt) ∧
        ✓ rs_src ∧
        rs_src ~~>₀ rs_tgt • rs_proph ∧
        rs_proph =
          iRes_singleton (prophGS.proph_name «Σ»)
            (proph_auth_r free_ids proph_map) ∧
        List.Forall₂
          (wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
          thl_src thl_tgt ∧
        (∀ id, ¬ free_ids id →
          ∃ obs_str,
            extrace_obs_stream_relation mn id (proph_map id).1 extr0 obs_str ∧
              ∀ i',
                consistent_sany (proph_map id).1
                  (Prophecy.firstn
                    (fun i => nth
                      (stream_app
                        (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                        (stream_map SAny.upcast obs_str)) i) i')
                  (proph_map id).2.1) ∧
        paco2 ExBeh._of_itreeF Bot2 tgt extr0)
  have hmain : Rel <5= simg_ex := by
    change Rel <5= paco5 _simg_ex Bot5
    apply paco5_acc _simg_ex Rel Bot5
    intro rr hbase hco ps pt extr0 src tgt hrel
    rcases hrel with
      ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
        proph_map, free_ids, thidx, thl_src, thl_tgt, pstore,
        rfl, rfl, VALID, REQ, RS, WF, INV, TBEH⟩
    cases hsrc : thl_src[thidx]?
    · rw [comp_sched_src_none
        (LMod.prog
          (Mod.to_lmod
            (md ★
              ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                («Σ» := «Σ») mn sp)
            rs_prog_src))
        thidx thl_src (pstore, rs_src) hsrc]
      exact wsimg_tau_impossibleU_src rr false false extr0
        (comp_sched_tgt mn
          (LMod.prog
            (Mod.to_lmod
              (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
              rs_prog_tgt))
          thidx thl_tgt (pstore, rs_tgt)) TBEH
    · rename_i itr_src
      rcases thread_list_load_relation (Γ := Γ) (α := α) (β := β) (τ := τ)
          («Σ» := «Σ») (mn := mn) WF thidx itr_src hsrc with
        ⟨bitr_tgt, htgt, Hwf⟩
      have Hwfstep := paco2_unfold
        (_wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) (mn := mn))
        (wf_sim_mon (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
          (mn := mn))
        Bot2 itr_src bitr_tgt Hwf
      cases Hwfstep with
      | wf_ret retv =>
          cases thidx with
          | zero =>
              rw [comp_sched_src_ret_zero
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thl_src (pstore, rs_src) retv hsrc]
              rw [comp_sched_tgt_ret_zero mn
                (LMod.prog
                  (Mod.to_lmod
                    (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                      («Σ» := «Σ») mn)
                    rs_prog_tgt))
                thl_tgt (pstore, rs_tgt) false retv htgt] at TBEH ⊢
              have Hws : wsimg rr false false extr0
                  (Tau (Ret (E := coreE.{g+1}) retv))
                  (Tau (Ret (E := coreE.{g+1}) retv)) := by
                apply wsimg_tau_src
                apply wsimg_tau_tgt
                intro extr' _
                exact wsimg_ret rr true true retv extr'
              exact Hws TBEH
          | succ thidx' =>
              rw [comp_sched_src_ret_succ
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thidx' thl_src (pstore, rs_src)
                retv hsrc]
              exact wsimg_tau_impossibleU_src rr false false extr0
                (comp_sched_tgt mn
                  (LMod.prog
                    (Mod.to_lmod
                      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                        («Σ» := «Σ») mn)
                      rs_prog_tgt))
                  thidx'.succ thl_tgt (pstore, rs_tgt))
                TBEH
      | wf_tau itr_src0 itr_tgt0 NEXT =>
          rw [comp_sched_src_tau
            (LMod.prog
              (Mod.to_lmod
                (md ★
                  ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                    («Σ» := «Σ») mn sp)
                rs_prog_src))
            thidx thl_src (pstore, rs_src)
            itr_src0 hsrc]
          rw [comp_sched_tgt_tau mn
            (LMod.prog
              (Mod.to_lmod
                (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
                rs_prog_tgt))
            thidx thl_tgt (pstore, rs_tgt)
            false itr_tgt0 htgt] at TBEH ⊢
          have NEXTwf :
              wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                itr_src0 (false, itr_tgt0) := by
            cases NEXT with
            | inl h => exact h
            | inr hbot => cases hbot
          have Hws : wsimg rr false false extr0
              (Tau
                (comp_sched_src
                  (LMod.prog
                    (Mod.to_lmod
                      (md ★
                        ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                          («Σ» := «Σ») mn sp)
                      rs_prog_src))
                  thidx (thl_src.set thidx itr_src0)
                  (pstore, rs_src)))
              (Tau
                (comp_sched_tgt mn
                  (LMod.prog
                    (Mod.to_lmod
                      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                        («Σ» := «Σ») mn)
                      rs_prog_tgt))
                  thidx (thl_tgt.set thidx (false, itr_tgt0))
                  (pstore, rs_tgt))) := by
            apply wsimg_tau_src
            apply wsimg_tau_tgt
            intro extr' EQ
            subst EQ
            have INV' : ∀ id, ¬ free_ids id →
                ∃ obs_str,
                  extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                    ∀ i',
                      consistent_sany (proph_map id).1
                        (Prophecy.firstn
                          (fun i => nth
                            (stream_app
                              (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                              (stream_map SAny.upcast obs_str)) i) i')
                        (proph_map id).2.1 := by
              intro id NOTFREE
              rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
              exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel, Hcons⟩
            apply wsimg_endsim
            intro HTGT
            apply hco
            exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
              proph_map, free_ids, thidx, thl_src.set thidx itr_src0,
              thl_tgt.set thidx (false, itr_tgt0), pstore, rfl, rfl, VALID, REQ,
              RS, List_forall₂_set WF NEXTwf, INV', HTGT⟩
          exact Hws TBEH
      | wf_coreE X e ktr_src ktr_tgt NEXT =>
          cases e with
          | Choose X =>
              rw [comp_sched_src_core
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thidx thl_src (pstore, rs_src)
                (coreE.Choose X) ktr_src hsrc]
              rw [comp_sched_tgt_choose mn
                (LMod.prog
                  (Mod.to_lmod
                    (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                      («Σ» := «Σ») mn)
                    rs_prog_tgt))
                thidx thl_tgt (pstore, rs_tgt)
                false ktr_tgt htgt] at TBEH ⊢
              apply (wsimg_choose_tgt rr false false extr0 X
                (x <- ITree.trigger (E := coreE.{g+1}) X (coreE.Choose X) ;;
                  Tau
                    (comp_sched_src
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★
                            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                              («Σ» := «Σ») mn sp)
                          rs_prog_src))
                      thidx (thl_src.set thidx (ktr_src x))
                      (pstore, rs_src)))
                (fun x =>
                  Tau
                    (comp_sched_tgt mn
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                            («Σ» := «Σ») mn)
                          rs_prog_tgt))
                      thidx (thl_tgt.set thidx (false, ktr_tgt x))
                      (pstore, rs_tgt))) ?_) TBEH
              intro x extr' EQ
              subst EQ
              apply wsimg_choose_src
              refine ⟨x, ?_⟩
              apply wsimg_tau_src
              apply wsimg_tau_tgt
              intro extr'' EQ
              subst EQ
              have NEXTwf :
                  wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                    (ktr_src x) (false, ktr_tgt x) := by
                cases NEXT x with
                | inl h => exact h
                | inr hbot => cases hbot
              have INV' : ∀ id, ¬ free_ids id →
                  ∃ obs_str,
                    extrace_obs_stream_relation mn id (proph_map id).1 extr'' obs_str ∧
                      ∀ i',
                        consistent_sany (proph_map id).1
                          (Prophecy.firstn
                            (fun i => nth
                              (stream_app
                                (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                                (stream_map SAny.upcast obs_str)) i) i')
                          (proph_map id).2.1 := by
                intro id NOTFREE
                rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                exact ⟨obs_str,
                  extrace_obs_stream_relation_tau_inv (mn := mn)
                    (extrace_obs_stream_relation_choose_inv (mn := mn) Hrel),
                  Hcons⟩
              apply wsimg_endsim
              intro HTGT
              apply hco
              exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                proph_map, free_ids, thidx, thl_src.set thidx (ktr_src x),
                thl_tgt.set thidx (false, ktr_tgt x), pstore, rfl, rfl, VALID, REQ,
                RS, List_forall₂_set WF NEXTwf, INV', HTGT⟩
          | Take X =>
              rw [comp_sched_src_core
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thidx thl_src (pstore, rs_src)
                (coreE.Take X) ktr_src hsrc]
              rw [comp_sched_tgt_take mn
                (LMod.prog
                  (Mod.to_lmod
                    (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                      («Σ» := «Σ») mn)
                    rs_prog_tgt))
                thidx thl_tgt (pstore, rs_tgt)
                false ktr_tgt htgt] at TBEH ⊢
              apply (wsimg_take_src rr false false extr0 X
                (fun x =>
                  Tau
                    (comp_sched_src
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★
                            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                              («Σ» := «Σ») mn sp)
                          rs_prog_src))
                      thidx (thl_src.set thidx (ktr_src x))
                      (pstore, rs_src)))
                (x <- ITree.trigger (E := coreE.{g+1}) X (coreE.Take X) ;;
                  Tau
                    (comp_sched_tgt mn
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                            («Σ» := «Σ») mn)
                          rs_prog_tgt))
                      thidx (thl_tgt.set thidx (false, ktr_tgt x))
                      (pstore, rs_tgt))) ?_) TBEH
              intro x
              apply wsimg_take_tgt
              intro extr' EQ
              subst EQ
              refine ⟨x, ?_⟩
              apply wsimg_tau_src
              apply wsimg_tau_tgt
              intro extr'' EQ
              subst EQ
              have NEXTwf :
                  wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                    (ktr_src x) (false, ktr_tgt x) := by
                cases NEXT x with
                | inl h => exact h
                | inr hbot => cases hbot
              have INV' : ∀ id, ¬ free_ids id →
                  ∃ obs_str,
                    extrace_obs_stream_relation mn id (proph_map id).1 extr'' obs_str ∧
                      ∀ i',
                        consistent_sany (proph_map id).1
                          (Prophecy.firstn
                            (fun i => nth
                              (stream_app
                                (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                                (stream_map SAny.upcast obs_str)) i) i')
                          (proph_map id).2.1 := by
                intro id NOTFREE
                rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                exact ⟨obs_str,
                  extrace_obs_stream_relation_tau_inv (mn := mn)
                    (extrace_obs_stream_relation_take_inv (mn := mn) Hrel),
                  Hcons⟩
              apply wsimg_endsim
              intro HTGT
              apply hco
              exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                proph_map, free_ids, thidx, thl_src.set thidx (ktr_src x),
                thl_tgt.set thidx (false, ktr_tgt x), pstore, rfl, rfl, VALID, REQ,
                RS, List_forall₂_set WF NEXTwf, INV', HTGT⟩
          | @IO O I fn args =>
              rw [comp_sched_src_core
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thidx thl_src (pstore, rs_src)
                (coreE.IO (O := O) (I := X) fn args) ktr_src hsrc]
              rw [comp_sched_tgt_io_false mn
                (LMod.prog
                  (Mod.to_lmod
                    (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                      («Σ» := «Σ») mn)
                    rs_prog_tgt))
                thidx thl_tgt (pstore, rs_tgt)
                fn args ktr_tgt htgt] at TBEH ⊢
              apply (wsimg_io_normal rr false false extr0 fn O X args
                (fun x =>
                  Tau
                    (comp_sched_src
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★
                            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                              («Σ» := «Σ») mn sp)
                          rs_prog_src))
                      thidx (thl_src.set thidx (ktr_src x))
                      (pstore, rs_src)))
                (fun x =>
                  Tau
                    (comp_sched_tgt mn
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                            («Σ» := «Σ») mn)
                          rs_prog_tgt))
                      thidx (thl_tgt.set thidx (false, ktr_tgt x))
                      (pstore, rs_tgt))) ?_) TBEH
              intro extr' ret EQ
              subst EQ
              apply wsimg_tau_src
              apply wsimg_tau_tgt
              intro extr'' EQ
              subst EQ
              have NEXTwf :
                  wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                    (ktr_src ret) (false, ktr_tgt ret) := by
                cases NEXT ret with
                | inl h => exact h
                | inr hbot => cases hbot
              have INV' : ∀ id, ¬ free_ids id →
                  ∃ obs_str,
                    extrace_obs_stream_relation mn id (proph_map id).1 extr'' obs_str ∧
                      ∀ i',
                        consistent_sany (proph_map id).1
                          (Prophecy.firstn
                            (fun i => nth
                              (stream_app
                                (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                                (stream_map SAny.upcast obs_str)) i) i')
                          (proph_map id).2.1 := by
                intro id NOTFREE
                rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                exact ⟨obs_str,
                  extrace_obs_stream_relation_tau_inv (mn := mn)
                    (extrace_obs_stream_relation_io_normal_inv (mn := mn) Hrel),
                  Hcons⟩
              apply wsimg_endsim
              intro HTGT
              apply hco
              exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                proph_map, free_ids, thidx, thl_src.set thidx (ktr_src ret),
                thl_tgt.set thidx (false, ktr_tgt ret), pstore, rfl, rfl, VALID, REQ,
                RS, List_forall₂_set WF NEXTwf, INV', HTGT⟩
      | wf_callE X e ktr_src ktr_tgt NEXT =>
          cases e with
          | Call fn arg =>
              by_cases Hprop : is_prophecy_fn mn fn
              · rcases Hprop with hnew | hresolve | hclose
                · subst fn
                  rw [comp_sched_src_call_some
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★
                          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») mn sp)
                        rs_prog_src))
                    thidx thl_src (pstore, rs_src)
                    (fn_name (Prophecy.«new».{g} mn)) arg ktr_src
                    (proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») sp)
                    hsrc
                    (prophecyA_new_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) sp rs_prog_src
                      WFMODS)]
                  rw [comp_sched_tgt_call_some_false mn
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                          («Σ» := «Σ») mn)
                        rs_prog_tgt))
                    thidx thl_tgt (pstore, rs_tgt)
                    (fn_name (Prophecy.«new».{g} mn)) arg ktr_tgt
                    (proph_newI (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ»))
                    htgt
                    (prophecyI_new_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) rs_prog_tgt
                      WFMODT)] at TBEH ⊢
                  simp [is_prophecy_fn] at TBEH ⊢
                  exact (show wsimg rr false false extr0 _ _ from by
                    apply wsimg_tau_src
                    apply wsimg_tau_tgt
                    intro extr' EQ
                    subst EQ
                    have NEXTtau :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (Tau (ktr_src unitAny)) (false, Tau (ktr_tgt unitAny)) := by
                      apply paco2_fold
                      apply _wf_sim.wf_tau
                      exact NEXT unitAny
                    have NEXTwf :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (x <- proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») sp arg ;; Tau (ktr_src x))
                          (true,
                            proph_call_marker.{g+1}
                              (fn_name (Prophecy.«new».{g} mn)) arg ;;;
                            x <- proph_newI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg ;;
                            Tau (ktr_tgt x)) := by
                      apply paco2_fold
                      apply _wf_sim.wf_prophecy_new
                      exact Or.inl NEXTtau
                    have INV' : ∀ id, ¬ free_ids id →
                        ∃ obs_str,
                          extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                            ∀ i',
                              consistent_sany (proph_map id).1
                                (Prophecy.firstn
                                  (fun i => nth
                                    (stream_app
                                      (List.map SAny.upcast
                                        (proph_map id).2.2 |>.reverse)
                                      (stream_map SAny.upcast obs_str)) i) i')
                                (proph_map id).2.1 := by
                      intro id NOTFREE
                      rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                      exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel,
                        Hcons⟩
                    apply wsimg_endsim
                    intro HTGT
                    apply hco
                    exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                      proph_map, free_ids, thidx,
                      thl_src.set thidx
                        (x <- proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
                          («Σ» := «Σ») sp arg ;; Tau (ktr_src x)),
                      thl_tgt.set thidx
                        (true,
                          proph_call_marker.{g+1}
                            (fn_name (Prophecy.«new».{g} mn)) arg ;;;
                          x <- proph_newI (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») arg ;;
                          Tau (ktr_tgt x)),
                      pstore, rfl, (by
                        congr
                        exact ite_eq_left (Or.inl rfl)), VALID, REQ, RS,
                      List_forall₂_set WF NEXTwf,
                      INV', HTGT⟩) TBEH
                · rw [hresolve] at hsrc htgt Hwf
                  rw [comp_sched_src_call_some
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★
                          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») mn sp)
                        rs_prog_src))
                    thidx thl_src (pstore, rs_src)
                    (fn_name (Prophecy.resolve.{g} mn)) arg ktr_src
                    (proph_resolveA (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») sp)
                    hsrc
                    (prophecyA_resolve_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) sp rs_prog_src
                      WFMODS)]
                  rw [comp_sched_tgt_call_some_false mn
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                          («Σ» := «Σ») mn)
                        rs_prog_tgt))
                    thidx thl_tgt (pstore, rs_tgt)
                    (fn_name (Prophecy.resolve.{g} mn)) arg ktr_tgt
                    (proph_resolveI (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ»))
                    htgt
                    (prophecyI_resolve_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) rs_prog_tgt
                      WFMODT)] at TBEH ⊢
                  simp [is_prophecy_fn] at TBEH ⊢
                  exact (show wsimg rr false false extr0 _ _ from by
                    apply wsimg_tau_src
                    apply wsimg_tau_tgt
                    intro extr' EQ
                    subst EQ
                    have NEXTtau :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (Tau (ktr_src unitAny)) (false, Tau (ktr_tgt unitAny)) := by
                      apply paco2_fold
                      apply _wf_sim.wf_tau
                      exact NEXT unitAny
                    have NEXTwf :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (x <- proph_resolveA (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») sp arg ;; Tau (ktr_src x))
                          (true,
                            proph_call_marker.{g+1}
                              (fn_name (Prophecy.resolve.{g} mn)) arg ;;;
                            x <- proph_resolveI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg ;;
                            Tau (ktr_tgt x)) := by
                      apply paco2_fold
                      apply _wf_sim.wf_prophecy_resolve
                      exact Or.inl NEXTtau
                    have INV' : ∀ id, ¬ free_ids id →
                        ∃ obs_str,
                          extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                            ∀ i',
                              consistent_sany (proph_map id).1
                                (Prophecy.firstn
                                  (fun i => nth
                                    (stream_app
                                      (List.map SAny.upcast
                                        (proph_map id).2.2 |>.reverse)
                                      (stream_map SAny.upcast obs_str)) i) i')
                                (proph_map id).2.1 := by
                      intro id NOTFREE
                      rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                      exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel,
                        Hcons⟩
                    apply wsimg_endsim
                    intro HTGT
                    apply hco
                    exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                      proph_map, free_ids, thidx,
                      thl_src.set thidx
                        (x <- proph_resolveA (Γ := Γ) (α := α) (β := β)
                          (τ := τ) («Σ» := «Σ») sp arg ;; Tau (ktr_src x)),
                      thl_tgt.set thidx
                        (true,
                          proph_call_marker.{g+1}
                            (fn_name (Prophecy.resolve.{g} mn)) arg ;;;
                          x <- proph_resolveI (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») arg ;;
                          Tau (ktr_tgt x)),
                      pstore, rfl, (by
                        congr
                        exact ite_eq_left (Or.inr (Or.inl rfl))), VALID,
                      REQ, RS,
                      List_forall₂_set WF NEXTwf,
                      INV', HTGT⟩) TBEH
                · rw [hclose] at hsrc htgt Hwf
                  rw [comp_sched_src_call_some
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★
                          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») mn sp)
                        rs_prog_src))
                    thidx thl_src (pstore, rs_src)
                    (fn_name (Prophecy.close.{g} mn)) arg ktr_src
                    (proph_closeA (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») sp)
                    hsrc
                    (prophecyA_close_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) sp rs_prog_src
                      WFMODS)]
                  rw [comp_sched_tgt_call_some_false mn
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                          («Σ» := «Σ») mn)
                        rs_prog_tgt))
                    thidx thl_tgt (pstore, rs_tgt)
                    (fn_name (Prophecy.close.{g} mn)) arg ktr_tgt
                    (proph_closeI (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ»))
                    htgt
                    (prophecyI_close_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) rs_prog_tgt
                      WFMODT)] at TBEH ⊢
                  simp [is_prophecy_fn] at TBEH ⊢
                  exact (show wsimg rr false false extr0 _ _ from by
                    apply wsimg_tau_src
                    apply wsimg_tau_tgt
                    intro extr' EQ
                    subst EQ
                    have NEXTtau :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (Tau (ktr_src unitAny)) (false, Tau (ktr_tgt unitAny)) := by
                      apply paco2_fold
                      apply _wf_sim.wf_tau
                      exact NEXT unitAny
                    have NEXTwf :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (x <- proph_closeA (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») sp arg ;; Tau (ktr_src x))
                          (true,
                            proph_call_marker.{g+1}
                              (fn_name (Prophecy.close.{g} mn)) arg ;;;
                            x <- proph_closeI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg ;;
                            Tau (ktr_tgt x)) := by
                      apply paco2_fold
                      apply _wf_sim.wf_prophecy_close
                      exact Or.inl NEXTtau
                    have INV' : ∀ id, ¬ free_ids id →
                        ∃ obs_str,
                          extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                            ∀ i',
                              consistent_sany (proph_map id).1
                                (Prophecy.firstn
                                  (fun i => nth
                                    (stream_app
                                      (List.map SAny.upcast
                                        (proph_map id).2.2 |>.reverse)
                                      (stream_map SAny.upcast obs_str)) i) i')
                                (proph_map id).2.1 := by
                      intro id NOTFREE
                      rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                      exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel,
                        Hcons⟩
                    apply wsimg_endsim
                    intro HTGT
                    apply hco
                    exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                      proph_map, free_ids, thidx,
                      thl_src.set thidx
                        (x <- proph_closeA (Γ := Γ) (α := α) (β := β)
                          (τ := τ) («Σ» := «Σ») sp arg ;; Tau (ktr_src x)),
                      thl_tgt.set thidx
                        (true,
                          proph_call_marker.{g+1}
                            (fn_name (Prophecy.close.{g} mn)) arg ;;;
                          x <- proph_closeI (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») arg ;;
                          Tau (ktr_tgt x)),
                      pstore, rfl, (by
                        congr
                        exact ite_eq_left (Or.inr (Or.inr rfl))), VALID,
                      REQ, RS,
                      List_forall₂_set WF NEXTwf,
                      INV', HTGT⟩) TBEH
              · cases hfind :
                    (Std.ExtTreeMap.map
                        (fun _ kb => ModTr.trans_fnsem (SB.sandbox_body kb))
                        (omap_id (Mod.fnsems md)))[fname.funid fn]? with
                | none =>
                    have hsrcfind := prophecyA_lmod_lookup_md_none_of_not_prop
                      (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
                      (md := md) (mn := mn) sp rs_prog_src Hprop hfind
                    rw [comp_sched_src_call_none
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★
                            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                              («Σ» := «Σ») mn sp)
                          rs_prog_src))
                      thidx thl_src (pstore, rs_src)
                      fn arg ktr_src hsrc hsrcfind]
                    exact wsimg_tau_impossibleU_src rr false false extr0
                      (comp_sched_tgt mn
                        (LMod.prog
                          (Mod.to_lmod
                            (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                              («Σ» := «Σ») mn)
                            rs_prog_tgt))
                        thidx thl_tgt (pstore, rs_tgt))
                      TBEH
                | some bd =>
                    have hsrcfind := prophecyA_lmod_lookup_md_some_of_not_prop
                      (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
                      (md := md) (mn := mn) sp rs_prog_src Hprop hfind
                    have htgtfind := prophecyI_lmod_lookup_md_some_of_not_prop
                      (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
                      (md := md) (mn := mn) rs_prog_tgt Hprop hfind
                    rw [comp_sched_src_call_some
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★
                            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                              («Σ» := «Σ») mn sp)
                          rs_prog_src))
                      thidx thl_src (pstore, rs_src)
                      fn arg ktr_src bd hsrc hsrcfind]
                    rw [comp_sched_tgt_call_some_false mn
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                            («Σ» := «Σ») mn)
                          rs_prog_tgt))
                      thidx thl_tgt (pstore, rs_tgt)
                      fn arg ktr_tgt bd htgt htgtfind] at TBEH ⊢
                    rw [ite_eq_right Hprop] at TBEH ⊢
                    exact (show wsimg rr false false extr0 _ _ from by
                      apply wsimg_tau_src
                      apply wsimg_tau_tgt
                      intro extr' EQ
                      subst EQ
                      have NEXTtau : ∀ x,
                          wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                            (τ := τ) mn
                            (Tau (ktr_src x)) (false, Tau (ktr_tgt x)) := by
                        intro x
                        apply paco2_fold
                        apply _wf_sim.wf_tau
                        exact NEXT x
                      have NEXTwf :
                          wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                            (τ := τ) mn
                            (x <- bd arg ;; Tau (ktr_src x))
                            (false, x <- bd arg ;; Tau (ktr_tgt x)) := by
                        exact wf_sim_bind (Γ := Γ) (α := α) (β := β) (τ := τ)
                          («Σ» := «Σ») (mn := mn)
                          (bd arg) (bd arg) (fun x => Tau (ktr_src x))
                          (fun x => Tau (ktr_tgt x))
                          (pmod_fun_wf_sim (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») (md := md) (mn := mn) (fname.funid fn) bd arg
                            Hreal hfind)
                          NEXTtau
                      have INV' : ∀ id, ¬ free_ids id →
                          ∃ obs_str,
                            extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                              ∀ i',
                                consistent_sany (proph_map id).1
                                  (Prophecy.firstn
                                    (fun i => nth
                                      (stream_app
                                        (List.map SAny.upcast
                                          (proph_map id).2.2 |>.reverse)
                                        (stream_map SAny.upcast obs_str)) i) i')
                                  (proph_map id).2.1 := by
                        intro id NOTFREE
                        rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                        exact ⟨obs_str,
                          extrace_obs_stream_relation_tau_inv (mn := mn) Hrel, Hcons⟩
                      apply wsimg_endsim
                      intro HTGT
                      apply hco
                      exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt,
                        rs_prog_src, proph_map, free_ids, thidx,
                        thl_src.set thidx (x <- bd arg ;; Tau (ktr_src x)),
                        thl_tgt.set thidx (false, x <- bd arg ;; Tau (ktr_tgt x)),
                        pstore, rfl, rfl, VALID, REQ, RS, List_forall₂_set WF NEXTwf,
                        INV', HTGT⟩) TBEH
          | Spawn fn arg =>
              by_cases Hprop : is_prophecy_fn mn fn
              · rcases Hprop with hnew | hresolve | hclose
                · subst fn
                  rw [comp_sched_src_spawn_someU
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★
                          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») mn sp)
                        rs_prog_src))
                    thidx thl_src (pstore, rs_src)
                    (fn_name (Prophecy.«new».{g} mn)) arg ktr_src
                    (proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») sp)
                    hsrc
                    (prophecyA_new_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) sp rs_prog_src
                      WFMODS)]
                  rw [comp_sched_tgt_spawn_some_falseU mn
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                          («Σ» := «Σ») mn)
                        rs_prog_tgt))
                    thidx thl_tgt (pstore, rs_tgt)
                    (fn_name (Prophecy.«new».{g} mn)) arg ktr_tgt
                    (proph_newI (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ»))
                    htgt
                    (prophecyI_new_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) rs_prog_tgt
                      WFMODT)] at TBEH ⊢
                  simp [is_prophecy_fn] at TBEH ⊢
                  exact (show wsimg rr false false extr0 _ _ from by
                    apply wsimg_tau_src
                    apply wsimg_tau_tgt
                    intro extr' EQ
                    subst EQ
                    have hlen : thl_src.length = thl_tgt.length :=
                      List.Forall₂.length_eq WF
                    have Hcur :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (ktr_src (ULift.up thl_src.length))
                          (false, ktr_tgt (ULift.up thl_tgt.length)) := by
                      cases NEXT (ULift.up thl_src.length) with
                      | inl h => simpa [hlen.symm] using! h
                      | inr hbot => cases hbot
                    have Hnew :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») sp arg)
                          (true,
                            proph_call_marker.{g+1}
                              (fn_name (Prophecy.«new».{g} mn)) arg ;;;
                            proph_newI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg) := by
                      rw [show proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») sp arg =
                          (x <- proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») sp arg ;;
                            Ret (E := lmodE.{g+1} (GRAUR «Σ»)) x) by
                        rw [itreeS.bind_ret_r]]
                      rw [show
                          (proph_call_marker.{g+1}
                              (fn_name (Prophecy.«new».{g} mn)) arg ;;;
                            proph_newI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg) =
                          (proph_call_marker.{g+1}
                              (fn_name (Prophecy.«new».{g} mn)) arg ;;;
                            x <- proph_newI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg ;;
                            Ret (E := lmodE.{g+1} (GRAUR «Σ»)) x) by
                        rw [itreeS.bind_ret_r]]
                      apply paco2_fold
                      apply _wf_sim.wf_prophecy_new
                      apply Or.inl
                      apply paco2_fold
                      apply _wf_sim.wf_ret
                    have INV' : ∀ id, ¬ free_ids id →
                        ∃ obs_str,
                          extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                            ∀ i',
                              consistent_sany (proph_map id).1
                                (Prophecy.firstn
                                  (fun i => nth
                                    (stream_app
                                      (List.map SAny.upcast
                                        (proph_map id).2.2 |>.reverse)
                                      (stream_map SAny.upcast obs_str)) i) i')
                                (proph_map id).2.1 := by
                      intro id NOTFREE
                      rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                      exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel,
                        Hcons⟩
                    apply wsimg_endsim
                    intro HTGT
                    apply hco
                    exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                      proph_map, free_ids, thidx,
                      (thl_src.set thidx (ktr_src (ULift.up thl_src.length))) ++
                        [proph_newA (Γ := Γ) (α := α) (β := β) (τ := τ)
                          («Σ» := «Σ») sp arg],
                      (thl_tgt.set thidx
                          (false, ktr_tgt (ULift.up thl_tgt.length))) ++
                        [(true,
                          proph_call_marker.{g+1}
                            (fn_name (Prophecy.«new».{g} mn)) arg ;;;
                          proph_newI (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») arg)],
                      pstore, rfl, (by
                        congr
                        exact ite_eq_left (Or.inl rfl)), VALID, REQ, RS,
                      List_forall₂_append_singleton (List_forall₂_set WF Hcur) Hnew,
                      INV', HTGT⟩) TBEH
                · rw [hresolve] at hsrc htgt Hwf
                  rw [comp_sched_src_spawn_someU
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★
                          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») mn sp)
                        rs_prog_src))
                    thidx thl_src (pstore, rs_src)
                    (fn_name (Prophecy.resolve.{g} mn)) arg ktr_src
                    (proph_resolveA (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») sp)
                    hsrc
                    (prophecyA_resolve_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) sp rs_prog_src
                      WFMODS)]
                  rw [comp_sched_tgt_spawn_some_falseU mn
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                          («Σ» := «Σ») mn)
                        rs_prog_tgt))
                    thidx thl_tgt (pstore, rs_tgt)
                    (fn_name (Prophecy.resolve.{g} mn)) arg ktr_tgt
                    (proph_resolveI (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ»))
                    htgt
                    (prophecyI_resolve_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) rs_prog_tgt
                      WFMODT)] at TBEH ⊢
                  simp [is_prophecy_fn] at TBEH ⊢
                  exact (show wsimg rr false false extr0 _ _ from by
                    apply wsimg_tau_src
                    apply wsimg_tau_tgt
                    intro extr' EQ
                    subst EQ
                    have hlen : thl_src.length = thl_tgt.length :=
                      List.Forall₂.length_eq WF
                    have Hcur :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (ktr_src (ULift.up thl_src.length))
                          (false, ktr_tgt (ULift.up thl_tgt.length)) := by
                      cases NEXT (ULift.up thl_src.length) with
                      | inl h => simpa [hlen.symm] using! h
                      | inr hbot => cases hbot
                    have Hnew :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (proph_resolveA (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») sp arg)
                          (true,
                            proph_call_marker.{g+1}
                              (fn_name (Prophecy.resolve.{g} mn)) arg ;;;
                            proph_resolveI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg) := by
                      rw [show proph_resolveA (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») sp arg =
                          (x <- proph_resolveA (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») sp arg ;;
                            Ret (E := lmodE.{g+1} (GRAUR «Σ»)) x) by
                        rw [itreeS.bind_ret_r]]
                      rw [show
                          (proph_call_marker.{g+1}
                              (fn_name (Prophecy.resolve.{g} mn)) arg ;;;
                            proph_resolveI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg) =
                          (proph_call_marker.{g+1}
                              (fn_name (Prophecy.resolve.{g} mn)) arg ;;;
                            x <- proph_resolveI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg ;;
                            Ret (E := lmodE.{g+1} (GRAUR «Σ»)) x) by
                        rw [itreeS.bind_ret_r]]
                      apply paco2_fold
                      apply _wf_sim.wf_prophecy_resolve
                      apply Or.inl
                      apply paco2_fold
                      apply _wf_sim.wf_ret
                    have INV' : ∀ id, ¬ free_ids id →
                        ∃ obs_str,
                          extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                            ∀ i',
                              consistent_sany (proph_map id).1
                                (Prophecy.firstn
                                  (fun i => nth
                                    (stream_app
                                      (List.map SAny.upcast
                                        (proph_map id).2.2 |>.reverse)
                                      (stream_map SAny.upcast obs_str)) i) i')
                                (proph_map id).2.1 := by
                      intro id NOTFREE
                      rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                      exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel,
                        Hcons⟩
                    apply wsimg_endsim
                    intro HTGT
                    apply hco
                    exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                      proph_map, free_ids, thidx,
                      (thl_src.set thidx (ktr_src (ULift.up thl_src.length))) ++
                        [proph_resolveA (Γ := Γ) (α := α) (β := β) (τ := τ)
                          («Σ» := «Σ») sp arg],
                      (thl_tgt.set thidx
                          (false, ktr_tgt (ULift.up thl_tgt.length))) ++
                        [(true,
                          proph_call_marker.{g+1}
                            (fn_name (Prophecy.resolve.{g} mn)) arg ;;;
                          proph_resolveI (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») arg)],
                      pstore, rfl, (by
                        congr
                        exact ite_eq_left (Or.inr (Or.inl rfl))), VALID, REQ, RS,
                      List_forall₂_append_singleton (List_forall₂_set WF Hcur) Hnew,
                      INV', HTGT⟩) TBEH
                · rw [hclose] at hsrc htgt Hwf
                  rw [comp_sched_src_spawn_someU
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★
                          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                            («Σ» := «Σ») mn sp)
                        rs_prog_src))
                    thidx thl_src (pstore, rs_src)
                    (fn_name (Prophecy.close.{g} mn)) arg ktr_src
                    (proph_closeA (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») sp)
                    hsrc
                    (prophecyA_close_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) sp rs_prog_src
                      WFMODS)]
                  rw [comp_sched_tgt_spawn_some_falseU mn
                    (LMod.prog
                      (Mod.to_lmod
                        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                          («Σ» := «Σ») mn)
                        rs_prog_tgt))
                    thidx thl_tgt (pstore, rs_tgt)
                    (fn_name (Prophecy.close.{g} mn)) arg ktr_tgt
                    (proph_closeI (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ»))
                    htgt
                    (prophecyI_close_lmod_lookup (Γ := Γ) (α := α) (β := β)
                      (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) rs_prog_tgt
                      WFMODT)] at TBEH ⊢
                  simp [is_prophecy_fn] at TBEH ⊢
                  exact (show wsimg rr false false extr0 _ _ from by
                    apply wsimg_tau_src
                    apply wsimg_tau_tgt
                    intro extr' EQ
                    subst EQ
                    have hlen : thl_src.length = thl_tgt.length :=
                      List.Forall₂.length_eq WF
                    have Hcur :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (ktr_src (ULift.up thl_src.length))
                          (false, ktr_tgt (ULift.up thl_tgt.length)) := by
                      cases NEXT (ULift.up thl_src.length) with
                      | inl h => simpa [hlen.symm] using! h
                      | inr hbot => cases hbot
                    have Hnew :
                        wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                          (τ := τ) mn
                          (proph_closeA (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») sp arg)
                          (true,
                            proph_call_marker.{g+1}
                              (fn_name (Prophecy.close.{g} mn)) arg ;;;
                            proph_closeI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg) := by
                      rw [show proph_closeA (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») sp arg =
                          (x <- proph_closeA (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») sp arg ;;
                            Ret (E := lmodE.{g+1} (GRAUR «Σ»)) x) by
                        rw [itreeS.bind_ret_r]]
                      rw [show
                          (proph_call_marker.{g+1}
                              (fn_name (Prophecy.close.{g} mn)) arg ;;;
                            proph_closeI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg) =
                          (proph_call_marker.{g+1}
                              (fn_name (Prophecy.close.{g} mn)) arg ;;;
                            x <- proph_closeI (Γ := Γ) (α := α) (β := β)
                              (τ := τ) («Σ» := «Σ») arg ;;
                            Ret (E := lmodE.{g+1} (GRAUR «Σ»)) x) by
                        rw [itreeS.bind_ret_r]]
                      apply paco2_fold
                      apply _wf_sim.wf_prophecy_close
                      apply Or.inl
                      apply paco2_fold
                      apply _wf_sim.wf_ret
                    have INV' : ∀ id, ¬ free_ids id →
                        ∃ obs_str,
                          extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                            ∀ i',
                              consistent_sany (proph_map id).1
                                (Prophecy.firstn
                                  (fun i => nth
                                    (stream_app
                                      (List.map SAny.upcast
                                        (proph_map id).2.2 |>.reverse)
                                      (stream_map SAny.upcast obs_str)) i) i')
                                (proph_map id).2.1 := by
                      intro id NOTFREE
                      rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                      exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel,
                        Hcons⟩
                    apply wsimg_endsim
                    intro HTGT
                    apply hco
                    exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                      proph_map, free_ids, thidx,
                      (thl_src.set thidx (ktr_src (ULift.up thl_src.length))) ++
                        [proph_closeA (Γ := Γ) (α := α) (β := β) (τ := τ)
                          («Σ» := «Σ») sp arg],
                      (thl_tgt.set thidx
                          (false, ktr_tgt (ULift.up thl_tgt.length))) ++
                        [(true,
                          proph_call_marker.{g+1}
                            (fn_name (Prophecy.close.{g} mn)) arg ;;;
                          proph_closeI (Γ := Γ) (α := α) (β := β)
                            (τ := τ) («Σ» := «Σ») arg)],
                      pstore, rfl, (by
                        congr
                        exact ite_eq_left (Or.inr (Or.inr rfl))), VALID, REQ, RS,
                      List_forall₂_append_singleton (List_forall₂_set WF Hcur) Hnew,
                      INV', HTGT⟩) TBEH
              · cases hfind :
                    (Std.ExtTreeMap.map
                        (fun _ kb => ModTr.trans_fnsem (SB.sandbox_body kb))
                        (omap_id (Mod.fnsems md)))[fname.funid fn]? with
                | none =>
                    have hsrcfind := prophecyA_lmod_lookup_md_none_of_not_prop
                      (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
                      (md := md) (mn := mn) sp rs_prog_src Hprop hfind
                    rw [comp_sched_src_spawn_noneU
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★
                            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                              («Σ» := «Σ») mn sp)
                          rs_prog_src))
                      thidx thl_src (pstore, rs_src)
                      fn arg ktr_src hsrc hsrcfind]
                    exact wsimg_tau_impossibleU_src rr false false extr0
                      (comp_sched_tgt mn
                        (LMod.prog
                          (Mod.to_lmod
                            (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                              («Σ» := «Σ») mn)
                            rs_prog_tgt))
                        thidx thl_tgt (pstore, rs_tgt))
                      TBEH
                | some bd =>
                    have hsrcfind := prophecyA_lmod_lookup_md_some_of_not_prop
                      (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
                      (md := md) (mn := mn) sp rs_prog_src Hprop hfind
                    have htgtfind := prophecyI_lmod_lookup_md_some_of_not_prop
                      (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
                      (md := md) (mn := mn) rs_prog_tgt Hprop hfind
                    rw [comp_sched_src_spawn_someU
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★
                            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                              («Σ» := «Σ») mn sp)
                          rs_prog_src))
                      thidx thl_src (pstore, rs_src)
                      fn arg ktr_src bd hsrc hsrcfind]
                    rw [comp_sched_tgt_spawn_some_falseU mn
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                            («Σ» := «Σ») mn)
                          rs_prog_tgt))
                      thidx thl_tgt (pstore, rs_tgt)
                      fn arg ktr_tgt bd htgt htgtfind] at TBEH ⊢
                    rw [ite_eq_right Hprop] at TBEH ⊢
                    exact (show wsimg rr false false extr0 _ _ from by
                      apply wsimg_tau_src
                      apply wsimg_tau_tgt
                      intro extr' EQ
                      subst EQ
                      have hlen : thl_src.length = thl_tgt.length :=
                        List.Forall₂.length_eq WF
                      have Hcur :
                          wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                            (τ := τ) mn
                            (ktr_src (ULift.up thl_src.length))
                            (false, ktr_tgt (ULift.up thl_tgt.length)) := by
                        cases NEXT (ULift.up thl_src.length) with
                        | inl h => simpa [hlen.symm] using! h
                        | inr hbot => cases hbot
                      have Hnew :
                          wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                            (τ := τ) mn
                            (bd arg) (false, bd arg) := by
                        exact pmod_fun_wf_sim (Γ := Γ) (α := α) (β := β) (τ := τ)
                          («Σ» := «Σ») (md := md) (mn := mn) (fname.funid fn) bd arg
                          Hreal hfind
                      have INV' : ∀ id, ¬ free_ids id →
                          ∃ obs_str,
                            extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                              ∀ i',
                                consistent_sany (proph_map id).1
                                  (Prophecy.firstn
                                    (fun i => nth
                                      (stream_app
                                        (List.map SAny.upcast
                                          (proph_map id).2.2 |>.reverse)
                                        (stream_map SAny.upcast obs_str)) i) i')
                                  (proph_map id).2.1 := by
                        intro id NOTFREE
                        rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                        exact ⟨obs_str,
                          extrace_obs_stream_relation_tau_inv (mn := mn) Hrel, Hcons⟩
                      apply wsimg_endsim
                      intro HTGT
                      apply hco
                      exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt,
                        rs_prog_src, proph_map, free_ids, thidx,
                        (thl_src.set thidx (ktr_src (ULift.up thl_src.length))) ++
                          [bd arg],
                        (thl_tgt.set thidx
                            (false, ktr_tgt (ULift.up thl_tgt.length))) ++
                          [(false, bd arg)],
                        pstore, rfl, rfl, VALID, REQ, RS,
                        List_forall₂_append_singleton (List_forall₂_set WF Hcur) Hnew,
                        INV', HTGT⟩) TBEH
          | Yield tid' =>
              rw [comp_sched_src_yield
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thidx thl_src (pstore, rs_src)
                tid' (fun _ : Unit => ktr_src PUnit.unit) hsrc]
              rw [comp_sched_tgt_yield mn
                (LMod.prog
                  (Mod.to_lmod
                    (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                      («Σ» := «Σ») mn)
                    rs_prog_tgt))
                thidx thl_tgt (pstore, rs_tgt)
                false tid' (fun _ : Unit => ktr_tgt PUnit.unit) htgt] at TBEH ⊢
              exact (show wsimg rr false false extr0 _ _ from by
                apply wsimg_tau_src
                apply wsimg_tau_tgt
                intro extr' EQ
                subst EQ
                have NEXTwf :
                    wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                      (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit) := by
                  cases NEXT PUnit.unit with
                  | inl h => exact h
                  | inr hbot => cases hbot
                have INV' : ∀ id, ¬ free_ids id →
                    ∃ obs_str,
                      extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                        ∀ i',
                          consistent_sany (proph_map id).1
                            (Prophecy.firstn
                              (fun i => nth
                                (stream_app
                                  (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                                  (stream_map SAny.upcast obs_str)) i) i')
                            (proph_map id).2.1 := by
                  intro id NOTFREE
                  rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                  exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel,
                    Hcons⟩
                apply wsimg_endsim
                intro HTGT
                apply hco
                exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                  proph_map, free_ids, tid', thl_src.set thidx (ktr_src PUnit.unit),
                  thl_tgt.set thidx (false, ktr_tgt PUnit.unit), pstore, rfl, rfl, VALID,
                  REQ, RS, List_forall₂_set WF NEXTwf, INV', HTGT⟩) TBEH
          | GetTid =>
              rw [comp_sched_src_gettidU
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thidx thl_src (pstore, rs_src)
                ktr_src hsrc]
              rw [comp_sched_tgt_gettidU mn
                (LMod.prog
                  (Mod.to_lmod
                    (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                      («Σ» := «Σ») mn)
                    rs_prog_tgt))
                thidx thl_tgt (pstore, rs_tgt)
                false ktr_tgt htgt] at TBEH ⊢
              exact (show wsimg rr false false extr0 _ _ from by
                apply wsimg_tau_src
                apply wsimg_tau_tgt
                intro extr' EQ
                subst EQ
                have NEXTwf :
                    wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                      (ktr_src (ULift.up thidx)) (false, ktr_tgt (ULift.up thidx)) := by
                  cases NEXT (ULift.up thidx) with
                  | inl h => exact h
                  | inr hbot => cases hbot
                have INV' : ∀ id, ¬ free_ids id →
                    ∃ obs_str,
                      extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                        ∀ i',
                          consistent_sany (proph_map id).1
                            (Prophecy.firstn
                              (fun i => nth
                                (stream_app
                                  (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                                  (stream_map SAny.upcast obs_str)) i) i')
                            (proph_map id).2.1 := by
                  intro id NOTFREE
                  rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                  exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel,
                    Hcons⟩
                apply wsimg_endsim
                intro HTGT
                apply hco
                exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
                  proph_map, free_ids, thidx, thl_src.set thidx (ktr_src (ULift.up thidx)),
                  thl_tgt.set thidx (false, ktr_tgt (ULift.up thidx)), pstore, rfl, rfl,
                  VALID, REQ, RS, List_forall₂_set WF NEXTwf, INV', HTGT⟩) TBEH
      | wf_prophecy_new sp0 arg ktr_src ktr_tgt NEXT =>
          have htgt_marker :
              thl_tgt[thidx]? = some (true,
                proph_call_marker.{g+1} (fn_name (Prophecy.«new».{g} mn)) arg ;;;
                  Tau (ktr_tgt unitAny)) := by
            rw [proph_newI_tau_ret (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») arg] at htgt
            simpa [itreeS.bind_tau, itreeS.bind_ret_l, itreeS.bind_bind] using htgt
          rw [comp_sched_tgt_prophecy_marker_tau mn
            (LMod.prog
              (Mod.to_lmod
                (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                  («Σ» := «Σ») mn)
                rs_prog_tgt))
            thidx thl_tgt (pstore, rs_tgt)
            (fn_name (Prophecy.«new».{g} mn)) arg (ktr_tgt unitAny)
            htgt_marker] at TBEH ⊢
          exact ((show wsimg rr false false extr0
              (comp_sched_src
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thidx thl_src (pstore, rs_src))
              (proph_call_core.{g+1} (fn_name (Prophecy.«new».{g} mn)) arg ;;;
                Tau
                  (Tau
                    (comp_sched_tgt mn
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                            («Σ» := «Σ») mn)
                          rs_prog_tgt))
                      thidx (thl_tgt.set thidx (false, ktr_tgt unitAny))
                      (pstore, rs_tgt)))) from by
            unfold proph_call_core
            apply wsimg_io_proph
            intro extr_after_marker ret EQmarker
            subst EQmarker
            apply wsimg_tau_tgt
            intro extr_after_tau1 EQtau1
            subst EQtau1
            apply wsimg_tau_tgt
            intro extr_after_tau2 EQtau2
            subst EQtau2
            unfold proph_newA ModTr.trans_fnsem SB.sandbox_body SModTr.trans_fnsem
              SModTr.HoareFun at hsrc
            simp [fsp_some, SModTr.takeFSpec, SModTr.takeAny, SModTr.triggerAssume,
              fbody_trivial, SModTr.chooseAny, SModTr.triggerGuarantee, Red.bind,
              SBRed.bind, prophecyA_trans_sandbox_core, prophecyA_trans_sandbox_assume,
              prophecyA_trans_sandbox_guarantee, prophecyA_trans_sandbox_ret,
              itreeS.bind_bind, itreeS.bind_ret_l] at hsrc
            have hlt_src : thidx < thl_src.length :=
              (List.getElem?_eq_some_iff.mp hsrc).1
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx thl_src (pstore, rs_src)
              (coreE.Take (FSpec «Σ» (fspec_to_rel ProphecyA.new_spec))) _ hsrc]
            apply wsimg_take_src
            intro PQ
            apply wsimg_tau_src
            rcases PQ.related with ⟨spec_meta, HPQpre, HPQpost⟩
            rcases spec_meta with ⟨id_new, Pr⟩
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _ (pstore, rs_src)
              (coreE.Take Any.t.{g+1}) _ (List.getElem?_set_self hlt_src)]
            apply wsimg_take_src
            intro varg
            apply wsimg_tau_src
            rw [comp_sched_src_handle_assume_get_res_set_bind
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _ pstore rs_src (PQ.Precond varg arg)
              (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                  Any.t.{g+1} (coreE.Take Any.t.{g+1}) ;;
                itreeV_itree (ModTr.handle_Assume (PQ.Precond x arg)) ;;;
                  vret <- ModTr.trans Any.t.{g+1}
                      (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                          (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                            Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                    retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                      itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                        ktr_src retv)
              (fun _ : EventUnit.{g+1} =>
                vret <- ModTr.trans Any.t.{g+1}
                  (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                      (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                        Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                    Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                  itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                    ktr_src retv)
              hlt_src]
            apply wsimg_tau_src
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _ (pstore, rs_src)
              (coreE.Take (EventResource.{g+1} «Σ»)) _
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_take_src
            intro mr_src
            apply wsimg_tau_src
            rw [comp_sched_src_assume
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (pstore, rs_src)
              (✓ mr_src ∧
                ((Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Precond varg arg ∗ Own rs_src))))
              mr_src
              (fun _ : EventUnit.{g+1} =>
                vret <- ModTr.trans Any.t.{g+1}
                    (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                        (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                          Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                  retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                    itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                      ktr_src retv)
              (by
                simpa [itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_take_src
            intro srcAssume
            apply wsimg_tau_src
            rw [comp_sched_src_put_res
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (pstore, rs_src)
              mr_src
              (fun _ : EventUnit.{g+1} =>
                vret <- ModTr.trans Any.t.{g+1}
                    (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                        (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                          Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                  retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                    itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                      ktr_src retv)
              (by
                simpa [itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_tau_src
            apply wsimg_tau_src
            rw [comp_sched_src_prophecyA_body_choose
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              ((pstore, rs_src).1,
                mr_src)
              sp0
              (fun vret : Any.t.{g+1} =>
                retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                    Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                  itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                    ktr_src retv)
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_choose_src
            refine ⟨unitAny, ?_⟩
            apply wsimg_tau_src
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              (coreE.Choose Any.t.{g+1}) _
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_choose_src
            refine ⟨unitAny, ?_⟩
            apply wsimg_tau_src
            rw [comp_sched_src_handle_guarantee_get_res_seq
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              ((pstore, rs_src).1)
              mr_src
              (PQ.Postcond unitAny unitAny)
              (ktr_src unitAny)
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_tau_src
            have HpreTgt :
                (Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Precond varg arg ∗ Own (rs_tgt • rs_proph))) := by
              iintro Hmr
              imod srcAssume.down.down.2 $$ Hmr with ⟨Hpre, HsrcOwn⟩
              imod (Own_Upd REQ) $$ HsrcOwn with HtgtProph
              imodintro
              isplitl [Hpre]
              · iexact Hpre
              · iexact HtgtProph
            have HargEntail :
                (Own mr_src : iProp «Σ») ⊢
                  ⌜arg = ((id_new↑) : Any.t.{g+1})⌝ := by
              iintro Hmr
              imod HpreTgt $$ Hmr with ⟨Hpre, _⟩
              rw [HPQpre]
              simp only [ProphecyA.new_spec, fspec_simple]
              icases Hpre with ⟨%HvargArg, Hrest⟩
              icases Hrest with ⟨%HvargId, _Hfree⟩
              ipure_intro
              exact Eq.trans (Eq.symm HvargArg) HvargId
            have Harg : arg = ((id_new↑) : Any.t.{g+1}) :=
              Own_pure_soundness srcAssume.down.down.1 HargEntail
            have HownSplit :
                (Own (rs_tgt • rs_proph) : iProp «Σ») ⊢
                  iprop(Own rs_tgt ∗
                    own (prophGS.proph_name «Σ») (proph_auth_r free_ids proph_map)) := by
              rw [RS, Own_op, Own_iRes_singleton_eq_own]
            have HfreeAuthValid :
                ✓ (free_id_r (fun id' : Prophecy.ID.{g} => id' = id_new) •
                  proph_auth_r free_ids proph_map) := by
              apply Own_pure_soundness srcAssume.down.down.1
              iintro Hmr
              imod HpreTgt $$ Hmr with ⟨Hpre, Hown⟩
              ihave Hsplit := HownSplit $$ Hown
              icases Hsplit with ⟨_Htgt, Hauth⟩
              rw [HPQpre]
              simp only [ProphecyA.new_spec, fspec_simple]
              icases Hpre with ⟨_, Hrest⟩
              icases Hrest with ⟨_, Hfree⟩
              have HvalidEnt :
                  iprop(free_id («Σ» := «Σ»)
                      (fun id' : Prophecy.ID.{g} => id' = id_new) ∗
                    own (prophGS.proph_name «Σ»)
                      (proph_auth_r free_ids proph_map)) ⊢
                    ⌜✓ (free_id_r
                        (fun id' : Prophecy.ID.{g} => id' = id_new) •
                      proph_auth_r free_ids proph_map)⌝ := by
                unfold free_id
                exact own_valid_2 («Σ» := «Σ») (A := ProphRA.{g})
                  (prophGS.proph_name «Σ»)
                  (free_id_r (fun id' : Prophecy.ID.{g} => id' = id_new))
                  (proph_auth_r free_ids proph_map)
              iapply HvalidEnt
              isplitl [Hfree]
              · iexact Hfree
              · iexact Hauth
            have Hfree : free_ids id_new :=
              free_id_auth_valid free_ids proph_map id_new HfreeAuthValid
            rcases extrace_has_obs_stream (mn := mn) extr_after_tau2 id_new Pr with
              ⟨obs_str_new, Hrel_new⟩
            rcases Pr.coverage (fun i => nth obs_str_new i) with
              ⟨p_new, Hcov_new⟩
            let newInst : ProphInst.{g} := ⟨Pr, (p_new, [])⟩
            let proph_map' : Prophecy.ID.{g} → ProphInst.{g} :=
              fun id' => if _ : id' = id_new then newInst else proph_map id'
            let free_ids' : Prophecy.ID.{g} → Prop :=
              fun id' => free_ids id' ∧ id' ≠ id_new
            let rs_proph' : GRAUR «Σ» :=
              iRes_singleton (prophGS.proph_name «Σ»)
                (proph_auth_r free_ids' proph_map')
            have Hupd :
                free_id_r (fun id' : Prophecy.ID.{g} => id' = id_new) •
                    proph_auth_r free_ids proph_map ~~>₀
                  proph_r id_new newInst • proph_auth_r free_ids' proph_map' := by
              apply proph_new_update
              · exact Hfree
              · simp [proph_map', newInst]
              · intro id' hne
                simp [proph_map', hne]
            have HpostEntail :
                (Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Postcond unitAny unitAny ∗ Own (rs_tgt • rs_proph'))) := by
              iintro Hmr
              imod HpreTgt $$ Hmr with ⟨Hpre, Hown⟩
              ihave Hsplit := HownSplit $$ Hown
              icases Hsplit with ⟨Htgt, Hauth⟩
              rw [HPQpre]
              simp only [ProphecyA.new_spec, fspec_simple]
              icases Hpre with ⟨_, Hrest⟩
              icases Hrest with ⟨_, HfreeOwn⟩
              unfold free_id
              ihave HownPair :
                  iprop(own (prophGS.proph_name «Σ»)
                      (free_id_r (fun id' : Prophecy.ID.{g} => id' = id_new)) ∗
                    own (prophGS.proph_name «Σ»)
                      (proph_auth_r free_ids proph_map)) $$ [HfreeOwn Hauth]
              · isplitl [HfreeOwn]
                · iexact HfreeOwn
                · iexact Hauth
              imod (own_update_2 («Σ» := «Σ») (A := ProphRA.{g})
                  (prophGS.proph_name «Σ») Hupd) $$ HownPair with Hnew
              ieval (rewrite [own_op]) in Hnew
              icases Hnew with ⟨Hproph, HauthNew⟩
              imodintro
              isplitl [Hproph]
              · rw [HPQpost]
                simp only [ProphecyA.new_spec, fspec_simple]
                isplitl []
                · ipure_intro
                  trivial
                · iexists p_new
                  isplitl []
                  · ipure_intro
                    rfl
                  · unfold proph newInst
                    iexact Hproph
              · rw [Own_op]
                isplitl [Htgt]
                · iexact Htgt
                · unfold rs_proph'
                  rw [Own_iRes_singleton_eq_own]
                  iexact HauthNew
            have HsrcOwnFinal :
                (Own mr_src : iProp «Σ») ⊢
                  iprop(|==> Own (rs_tgt • rs_proph')) := by
              iintro Hmr
              imod HpostEntail $$ Hmr with ⟨_, Hown⟩
              imodintro
              iexact Hown
            have HfinalValid : ✓ (rs_tgt • rs_proph') :=
              Own_wand_valid HsrcOwnFinal srcAssume.down.down.1
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              (coreE.Choose (EventResource.{g+1} «Σ»)) _
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_choose_src
            refine ⟨rs_tgt • rs_proph', ?_⟩
            apply wsimg_tau_src
            let Psrc : Prop :=
              ✓ (rs_tgt • rs_proph') ∧
                ((Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Postcond unitAny unitAny ∗ Own (rs_tgt • rs_proph'))))
            rw [comp_sched_src_guarantee
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              Psrc (rs_tgt • rs_proph')
              (fun _ : EventUnit.{g+1} => ktr_src unitAny)
              (by
                simpa [Psrc, itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_choose_src
            refine ⟨(ULift.up (PLift.up ⟨HfinalValid, HpostEntail⟩) :
              EventProp.{g+1} Psrc), ?_⟩
            apply wsimg_tau_src
            rw [comp_sched_src_put_res
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              (rs_tgt • rs_proph')
              (fun _ : EventUnit.{g+1} => ktr_src unitAny)
              (by
                simpa [itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_tau_src
            apply wsimg_tau_src
            have NEXTwf :
                wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                  (ktr_src unitAny) (false, ktr_tgt unitAny) := by
              cases NEXT with
              | inl h => exact h
              | inr hbot => cases hbot
            have INV' : ∀ id, ¬ free_ids' id →
                ∃ obs_str,
                  extrace_obs_stream_relation mn id (proph_map' id).1
                    extr_after_tau2 obs_str ∧
                    ∀ i',
                      consistent_sany (proph_map' id).1
                        (Prophecy.firstn
                          (fun i => nth
                            (stream_app
                              (List.map SAny.upcast (proph_map' id).2.2 |>.reverse)
                              (stream_map SAny.upcast obs_str)) i) i')
                        (proph_map' id).2.1 := by
              intro id NOTFREE
              by_cases hid : id = id_new
              · subst id
                have Hmap_new : proph_map' id_new = newInst := by
                  simp [proph_map', newInst]
                rw [Hmap_new]
                refine ⟨obs_str_new, ?_, ?_⟩
                · simpa [newInst] using Hrel_new
                · intro i'
                  rcases consistent_sany_equiv Pr (fun i => nth obs_str_new i)
                      p_new Hcov_new i' with ⟨l, Hl, Hcons⟩
                  refine ⟨l, ?_, Hcons⟩
                  simpa [newInst, stream_app, stream_map] using! Hl.symm
              · have NOTFREEold : ¬ free_ids id := by
                  intro hfree
                  exact NOTFREE ⟨hfree, hid⟩
                rcases INV id NOTFREEold with ⟨obs_str, Hrel, Hcons⟩
                have Hmap_ne : proph_map' id = proph_map id := by
                  simp [proph_map', hid]
                rw [Hmap_ne]
                refine ⟨obs_str, ?_, Hcons⟩
                · have HrelArg :
                      extrace_obs_stream_relation mn id (proph_map id).1
                        (ExTr.interact
                          (outinE.obs_io
                            (prefix_proph ++ fn_name (Prophecy.«new».{g} mn))
                            Any.t.{g+1} prophUnit.{g+1}
                            ((id_new↑) : Any.t.{g+1}) ret)
                          (ExTr.tau (ExTr.tau extr_after_tau2))) obs_str := by
                    simpa [Harg] using Hrel
                  have Hrel1 :
                      extrace_obs_stream_relation mn id (proph_map id).1
                        (ExTr.tau (ExTr.tau extr_after_tau2)) obs_str :=
                    extrace_obs_stream_relation_new_close_other_inv (mn := mn)
                      (id := id) (id' := id_new) (Pr := (proph_map id).1)
                      (fn := fn_name (Prophecy.«new».{g} mn))
                      (O := prophUnit.{g+1}) (r := ret)
                      (HFN := by
                        left
                        simp [proph_new_name, Prophecy.«new», fn_name, fnsig])
                      (HNE := by
                        intro h
                        exact hid h.symm)
                      HrelArg
                  exact extrace_obs_stream_relation_tau_inv (mn := mn)
                    (extrace_obs_stream_relation_tau_inv (mn := mn) Hrel1)
            apply wsimg_endsim
            intro HTGT
            apply hco
            exact ⟨rfl, rfl, rs_tgt • rs_proph', rs_tgt, rs_proph',
              rs_prog_tgt, rs_prog_src, proph_map', free_ids', thidx,
              thl_src.set thidx (ktr_src unitAny),
              thl_tgt.set thidx (false, ktr_tgt unitAny), pstore,
              by simp [List.set_set], rfl, HfinalValid, Update.id, rfl,
              List_forall₂_set WF NEXTwf, INV', HTGT⟩) TBEH)
      | wf_prophecy_resolve sp0 arg ktr_src ktr_tgt NEXT =>
          have htgt_marker :
              thl_tgt[thidx]? = some (true,
                proph_call_marker.{g+1} (fn_name (Prophecy.resolve.{g} mn)) arg ;;;
                  Tau (ktr_tgt unitAny)) := by
            rw [proph_resolveI_tau_ret (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») arg] at htgt
            simpa [itreeS.bind_tau, itreeS.bind_ret_l, itreeS.bind_bind] using htgt
          rw [comp_sched_tgt_prophecy_marker_tau mn
            (LMod.prog
              (Mod.to_lmod
                (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                  («Σ» := «Σ») mn)
                rs_prog_tgt))
            thidx thl_tgt (pstore, rs_tgt)
            (fn_name (Prophecy.resolve.{g} mn)) arg (ktr_tgt unitAny)
            htgt_marker] at TBEH ⊢
          exact ((show wsimg rr false false extr0
              (comp_sched_src
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thidx thl_src (pstore, rs_src))
              (proph_call_core.{g+1} (fn_name (Prophecy.resolve.{g} mn)) arg ;;;
                Tau
                  (Tau
                    (comp_sched_tgt mn
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                            («Σ» := «Σ») mn)
                          rs_prog_tgt))
                      thidx (thl_tgt.set thidx (false, ktr_tgt unitAny))
                      (pstore, rs_tgt)))) from by
            unfold proph_call_core
            apply wsimg_io_proph
            intro extr_after_marker ret EQmarker
            subst EQmarker
            apply wsimg_tau_tgt
            intro extr_after_tau1 EQtau1
            subst EQtau1
            apply wsimg_tau_tgt
            intro extr_after_tau2 EQtau2
            subst EQtau2
            unfold proph_resolveA ModTr.trans_fnsem SB.sandbox_body SModTr.trans_fnsem
              SModTr.HoareFun at hsrc
            simp [fsp_some, SModTr.takeFSpec, SModTr.takeAny, SModTr.triggerAssume,
              fbody_trivial, SModTr.chooseAny, SModTr.triggerGuarantee, Red.bind,
              SBRed.bind, prophecyA_trans_sandbox_core, prophecyA_trans_sandbox_assume,
              prophecyA_trans_sandbox_guarantee, prophecyA_trans_sandbox_ret,
              itreeS.bind_bind, itreeS.bind_ret_l] at hsrc
            have hlt_src : thidx < thl_src.length :=
              (List.getElem?_eq_some_iff.mp hsrc).1
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx thl_src (pstore, rs_src)
              (coreE.Take (FSpec «Σ» (fspec_to_rel ProphecyA.resolve_spec))) _ hsrc]
            apply wsimg_take_src
            intro PQ
            apply wsimg_tau_src
            rcases PQ.related with ⟨spec_meta, HPQpre, HPQpost⟩
            rcases spec_meta with ⟨id_res, specRest⟩
            rcases specRest with ⟨Pr, rest⟩
            rcases rest with ⟨p_old, obs_pair⟩
            rcases obs_pair with ⟨obs_seq, obs_res⟩
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _ (pstore, rs_src)
              (coreE.Take Any.t.{g+1}) _ (List.getElem?_set_self hlt_src)]
            apply wsimg_take_src
            intro varg
            apply wsimg_tau_src
            rw [comp_sched_src_handle_assume_get_res_set_bind
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _ pstore rs_src (PQ.Precond varg arg)
              (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                  Any.t.{g+1} (coreE.Take Any.t.{g+1}) ;;
                itreeV_itree (ModTr.handle_Assume (PQ.Precond x arg)) ;;;
                  vret <- ModTr.trans Any.t.{g+1}
                      (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                          (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                            Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                    retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                      itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                        ktr_src retv)
              (fun _ : EventUnit.{g+1} =>
                vret <- ModTr.trans Any.t.{g+1}
                  (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                      (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                        Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                    Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                  itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                    ktr_src retv)
              hlt_src]
            apply wsimg_tau_src
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _ (pstore, rs_src)
              (coreE.Take (EventResource.{g+1} «Σ»)) _
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_take_src
            intro mr_src
            apply wsimg_tau_src
            rw [comp_sched_src_assume
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (pstore, rs_src)
              (✓ mr_src ∧
                ((Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Precond varg arg ∗ Own rs_src))))
              mr_src
              (fun _ : EventUnit.{g+1} =>
                vret <- ModTr.trans Any.t.{g+1}
                    (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                        (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                          Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                  retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                    itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                      ktr_src retv)
              (by
                simpa [itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_take_src
            intro srcAssume
            apply wsimg_tau_src
            rw [comp_sched_src_put_res
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (pstore, rs_src)
              mr_src
              (fun _ : EventUnit.{g+1} =>
                vret <- ModTr.trans Any.t.{g+1}
                    (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                        (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                          Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                  retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                    itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                      ktr_src retv)
              (by
                simpa [itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_tau_src
            apply wsimg_tau_src
            rw [comp_sched_src_prophecyA_body_choose
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              ((pstore, rs_src).1,
                mr_src)
              sp0
              (fun vret : Any.t.{g+1} =>
                retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                    Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                  itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                    ktr_src retv)
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_choose_src
            refine ⟨unitAny, ?_⟩
            apply wsimg_tau_src
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              (coreE.Choose Any.t.{g+1}) _
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_choose_src
            refine ⟨unitAny, ?_⟩
            apply wsimg_tau_src
            rw [comp_sched_src_handle_guarantee_get_res_seq
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              ((pstore, rs_src).1)
              mr_src
              (PQ.Postcond unitAny unitAny)
              (ktr_src unitAny)
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_tau_src
            let oldInst : ProphInst.{g} := ⟨Pr, (p_old, obs_seq)⟩
            let newInst : ProphInst.{g} := ⟨Pr, (p_old, obs_res :: obs_seq)⟩
            have HpreTgt :
                (Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Precond varg arg ∗ Own (rs_tgt • rs_proph))) := by
              iintro Hmr
              imod srcAssume.down.down.2 $$ Hmr with ⟨Hpre, HsrcOwn⟩
              imod (Own_Upd REQ) $$ HsrcOwn with HtgtProph
              imodintro
              isplitl [Hpre]
              · iexact Hpre
              · iexact HtgtProph
            have HargEntail :
                (Own mr_src : iProp «Σ») ⊢
                  ⌜arg =
                    ((((id_res, (obs_res↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
                      Any.t.{g+1})⌝ := by
              iintro Hmr
              imod HpreTgt $$ Hmr with ⟨Hpre, _⟩
              rw [HPQpre]
              simp only [ProphecyA.resolve_spec, fspec_simple]
              icases Hpre with ⟨%HvargArg, Hrest⟩
              icases Hrest with ⟨%HvargResolve, _Hproph⟩
              ipure_intro
              exact Eq.trans (Eq.symm HvargArg) HvargResolve
            have Harg : arg =
                ((((id_res, (obs_res↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) :
                  Any.t.{g+1}) :=
              Own_pure_soundness srcAssume.down.down.1 HargEntail
            have HownSplit :
                (Own (rs_tgt • rs_proph) : iProp «Σ») ⊢
                  iprop(Own rs_tgt ∗
                    own (prophGS.proph_name «Σ») (proph_auth_r free_ids proph_map)) := by
              rw [RS, Own_op, Own_iRes_singleton_eq_own]
            have HprophAuthValid :
                ✓ (proph_r id_res oldInst • proph_auth_r free_ids proph_map) := by
              apply Own_pure_soundness srcAssume.down.down.1
              iintro Hmr
              imod HpreTgt $$ Hmr with ⟨Hpre, Hown⟩
              ihave Hsplit := HownSplit $$ Hown
              icases Hsplit with ⟨_Htgt, Hauth⟩
              rw [HPQpre]
              simp only [ProphecyA.resolve_spec, fspec_simple]
              icases Hpre with ⟨_, Hrest⟩
              icases Hrest with ⟨_, HprophOwn⟩
              have HvalidEnt :
                  iprop(proph («Σ» := «Σ») id_res oldInst ∗
                    own (prophGS.proph_name «Σ»)
                      (proph_auth_r free_ids proph_map)) ⊢
                    ⌜✓ (proph_r id_res oldInst •
                      proph_auth_r free_ids proph_map)⌝ := by
                unfold proph
                exact own_valid_2 («Σ» := «Σ») (A := ProphRA.{g})
                  (prophGS.proph_name «Σ»)
                  (proph_r id_res oldInst)
                  (proph_auth_r free_ids proph_map)
              iapply HvalidEnt
              isplitl [HprophOwn]
              · iexact HprophOwn
              · iexact Hauth
            have HauthValid := proph_auth_valid free_ids proph_map id_res oldInst
              HprophAuthValid
            have Hnotfree : ¬ free_ids id_res := HauthValid.1
            have Hmap : proph_map id_res = oldInst := HauthValid.2
            let proph_map' : Prophecy.ID.{g} → ProphInst.{g} :=
              fun id' => if _ : id' = id_res then newInst else proph_map id'
            let rs_proph' : GRAUR «Σ» :=
              iRes_singleton (prophGS.proph_name «Σ»)
                (proph_auth_r free_ids proph_map')
            have Hupd :
                proph_r id_res oldInst • proph_auth_r free_ids proph_map ~~>₀
                  proph_r id_res newInst • proph_auth_r free_ids proph_map' := by
              apply proph_resolve_update
              · exact Hnotfree
              · exact Hmap
              · simp [proph_map', newInst]
              · intro id' hne
                simp [proph_map', hne]
            rcases INV id_res Hnotfree with ⟨obs_str_old, Hrel_old, Hcons_old⟩
            revert obs_str_old Hrel_old Hcons_old
            rw [Hmap]
            intro obs_str_old Hrel_old Hcons_old
            have HrelArgOld :
                extrace_obs_stream_relation mn id_res Pr
                  (ExTr.interact
                    (outinE.obs_io
                      (prefix_proph ++ proph_resolve_name mn) Any.t.{g+1}
                      prophUnit.{g+1}
                      ((((id_res, (obs_res↑↑)) :
                          Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1})
                      ret)
                    (ExTr.tau (ExTr.tau extr_after_tau2))) obs_str_old := by
              simpa [Harg, oldInst, proph_resolve_name, Prophecy.resolve,
                fn_name, fnsig] using Hrel_old
            rcases extrace_obs_stream_relation_resolve_self_inv (mn := mn)
                (id := id_res) (Pr := Pr) (obs_arg := obs_res)
                (O := prophUnit.{g+1}) (r := ret) HrelArgOld with
              ⟨obs_tail, HobsStr, Hrel_tail_tau⟩
            have Hrel_tail :
                extrace_obs_stream_relation mn id_res Pr extr_after_tau2 obs_tail :=
              extrace_obs_stream_relation_tau_inv (mn := mn)
                (extrace_obs_stream_relation_tau_inv (mn := mn) Hrel_tail_tau)
            have Hcons_old' : ∀ i',
                consistent_sany Pr
                  (Prophecy.firstn
                    (fun i => nth
                      (stream_app (List.map SAny.upcast obs_seq |>.reverse)
                        (stream_map SAny.upcast (scons obs_res obs_tail))) i) i')
              p_old := by
              intro i'
              have h := Hcons_old i'
              rw [HobsStr] at h
              simpa [oldInst] using h
            have Hconsistent : Pr.consistent (obs_res :: obs_seq) p_old := by
              have h := Hcons_old'
                (List.length (List.map SAny.upcast (obs_res :: obs_seq)).reverse)
              rw [firstn_resolved_cons Pr obs_seq obs_res obs_tail] at h
              rcases h with ⟨l, Hl, Hc⟩
              have Hl' : obs_res :: obs_seq = l := list_map_sany_upcast_inj Hl
              rw [← Hl'] at Hc
              exact Hc
            have Hcons_new : ∀ i',
                consistent_sany Pr
                  (Prophecy.firstn
                    (fun i => nth
                      (stream_app (List.map SAny.upcast (obs_res :: obs_seq) |>.reverse)
                        (stream_map SAny.upcast obs_tail)) i) i')
                  p_old := by
              intro i'
              have h := Hcons_old' i'
              rw [stream_map_scons] at h
              rw [stream_app_cons] at h
              have hlist :
                  (List.map SAny.upcast obs_seq).reverse ++ [SAny.upcast obs_res] =
                    (List.map SAny.upcast (obs_res :: obs_seq)).reverse := by
                simp
              rw [hlist] at h
              simpa using h
            have HpostEntail :
                (Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Postcond unitAny unitAny ∗ Own (rs_tgt • rs_proph'))) := by
              iintro Hmr
              imod HpreTgt $$ Hmr with ⟨Hpre, Hown⟩
              ihave Hsplit := HownSplit $$ Hown
              icases Hsplit with ⟨Htgt, Hauth⟩
              rw [HPQpre]
              simp only [ProphecyA.resolve_spec, fspec_simple]
              icases Hpre with ⟨_, Hrest⟩
              icases Hrest with ⟨_, HprophOwn⟩
              unfold proph
              ihave HownPair :
                  iprop(own (prophGS.proph_name «Σ»)
                      (proph_r id_res oldInst) ∗
                    own (prophGS.proph_name «Σ»)
                      (proph_auth_r free_ids proph_map)) $$ [HprophOwn Hauth]
              · isplitl [HprophOwn]
                · iexact HprophOwn
                · iexact Hauth
              imod (own_update_2 («Σ» := «Σ») (A := ProphRA.{g})
                  (prophGS.proph_name «Σ») Hupd) $$ HownPair with Hnew
              ieval (rewrite [own_op]) in Hnew
              icases Hnew with ⟨Hproph, HauthNew⟩
              imodintro
              isplitl [Hproph]
              · rw [HPQpost]
                simp only [ProphecyA.resolve_spec, fspec_simple]
                isplitl []
                · ipure_intro
                  trivial
                · isplitl []
                  · ipure_intro
                    exact ⟨rfl, Hconsistent⟩
                  · unfold proph newInst
                    iexact Hproph
              · rw [Own_op]
                isplitl [Htgt]
                · iexact Htgt
                · unfold rs_proph'
                  rw [Own_iRes_singleton_eq_own]
                  iexact HauthNew
            have HsrcOwnFinal :
                (Own mr_src : iProp «Σ») ⊢
                  iprop(|==> Own (rs_tgt • rs_proph')) := by
              iintro Hmr
              imod HpostEntail $$ Hmr with ⟨_, Hown⟩
              imodintro
              iexact Hown
            have HfinalValid : ✓ (rs_tgt • rs_proph') :=
              Own_wand_valid HsrcOwnFinal srcAssume.down.down.1
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              (coreE.Choose (EventResource.{g+1} «Σ»)) _
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_choose_src
            refine ⟨rs_tgt • rs_proph', ?_⟩
            apply wsimg_tau_src
            let Psrc : Prop :=
              ✓ (rs_tgt • rs_proph') ∧
                ((Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Postcond unitAny unitAny ∗ Own (rs_tgt • rs_proph'))))
            rw [comp_sched_src_guarantee
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              Psrc (rs_tgt • rs_proph')
              (fun _ : EventUnit.{g+1} => ktr_src unitAny)
              (by
                simpa [Psrc, itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_choose_src
            refine ⟨(ULift.up (PLift.up ⟨HfinalValid, HpostEntail⟩) :
              EventProp.{g+1} Psrc), ?_⟩
            apply wsimg_tau_src
            rw [comp_sched_src_put_res
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              (rs_tgt • rs_proph')
              (fun _ : EventUnit.{g+1} => ktr_src unitAny)
              (by
                simpa [itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_tau_src
            apply wsimg_tau_src
            have NEXTwf :
                wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                  (ktr_src unitAny) (false, ktr_tgt unitAny) := by
              cases NEXT with
              | inl h => exact h
              | inr hbot => cases hbot
            have INV' : ∀ id, ¬ free_ids id →
                ∃ obs_str,
                  extrace_obs_stream_relation mn id (proph_map' id).1
                    extr_after_tau2 obs_str ∧
                    ∀ i',
                      consistent_sany (proph_map' id).1
                        (Prophecy.firstn
                          (fun i => nth
                            (stream_app
                              (List.map SAny.upcast (proph_map' id).2.2 |>.reverse)
                              (stream_map SAny.upcast obs_str)) i) i')
                        (proph_map' id).2.1 := by
              intro id NOTFREE
              by_cases hid : id = id_res
              · subst id
                have Hmap_new : proph_map' id_res = newInst := by
                  simp [proph_map', newInst]
                rw [Hmap_new]
                refine ⟨obs_tail, ?_, ?_⟩
                · simpa [newInst] using Hrel_tail
                · intro i'
                  simpa [newInst] using Hcons_new i'
              · rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
                have Hmap_ne : proph_map' id = proph_map id := by
                  simp [proph_map', hid]
                rw [Hmap_ne]
                refine ⟨obs_str, ?_, Hcons⟩
                · have HrelArg :
                      extrace_obs_stream_relation mn id (proph_map id).1
                        (ExTr.interact
                          (outinE.obs_io
                            (prefix_proph ++ proph_resolve_name mn)
                            Any.t.{g+1} prophUnit.{g+1}
                            ((((id_res, (obs_res↑↑)) :
                                Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1})
                            ret)
                          (ExTr.tau (ExTr.tau extr_after_tau2))) obs_str := by
                    simpa [Harg, proph_resolve_name, Prophecy.resolve, fn_name, fnsig]
                      using Hrel
                  have Hrel1 :
                      extrace_obs_stream_relation mn id (proph_map id).1
                        (ExTr.tau (ExTr.tau extr_after_tau2)) obs_str :=
                    extrace_obs_stream_relation_resolve_other_inv (mn := mn)
                      (id := id) (id' := id_res) (Pr := (proph_map id).1)
                      (o := (obs_res↑↑ : SAny.t.{g}))
                      (O := prophUnit.{g+1}) (r := ret)
                      (HNE := by
                        intro h
                        exact hid h.symm)
                      HrelArg
                  exact extrace_obs_stream_relation_tau_inv (mn := mn)
                    (extrace_obs_stream_relation_tau_inv (mn := mn) Hrel1)
            apply wsimg_endsim
            intro HTGT
            apply hco
            exact ⟨rfl, rfl, rs_tgt • rs_proph', rs_tgt, rs_proph',
              rs_prog_tgt, rs_prog_src, proph_map', free_ids, thidx,
              thl_src.set thidx (ktr_src unitAny),
              thl_tgt.set thidx (false, ktr_tgt unitAny), pstore,
              by simp [List.set_set], rfl, HfinalValid, Update.id, rfl,
              List_forall₂_set WF NEXTwf, INV', HTGT⟩) TBEH)
      | wf_prophecy_close sp0 arg ktr_src ktr_tgt NEXT =>
          have htgt_marker :
              thl_tgt[thidx]? = some (true,
                proph_call_marker.{g+1} (fn_name (Prophecy.close.{g} mn)) arg ;;;
                  Tau (ktr_tgt unitAny)) := by
            rw [proph_closeI_tau_ret (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») arg] at htgt
            simpa [itreeS.bind_tau, itreeS.bind_ret_l, itreeS.bind_bind] using htgt
          rw [comp_sched_tgt_prophecy_marker_tau mn
            (LMod.prog
              (Mod.to_lmod
                (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                  («Σ» := «Σ») mn)
                rs_prog_tgt))
            thidx thl_tgt (pstore, rs_tgt)
            (fn_name (Prophecy.close.{g} mn)) arg (ktr_tgt unitAny)
            htgt_marker] at TBEH ⊢
          exact ((show wsimg rr false false extr0
              (comp_sched_src
                (LMod.prog
                  (Mod.to_lmod
                    (md ★
                      ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn sp)
                    rs_prog_src))
                thidx thl_src (pstore, rs_src))
              (proph_call_core.{g+1} (fn_name (Prophecy.close.{g} mn)) arg ;;;
                Tau
                  (Tau
                    (comp_sched_tgt mn
                      (LMod.prog
                        (Mod.to_lmod
                          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                            («Σ» := «Σ») mn)
                          rs_prog_tgt))
                      thidx (thl_tgt.set thidx (false, ktr_tgt unitAny))
                      (pstore, rs_tgt)))) from by
            unfold proph_call_core
            apply wsimg_io_proph
            intro extr_after_marker ret EQmarker
            subst EQmarker
            apply wsimg_tau_tgt
            intro extr_after_tau1 EQtau1
            subst EQtau1
            apply wsimg_tau_tgt
            intro extr_after_tau2 EQtau2
            subst EQtau2
            unfold proph_closeA ModTr.trans_fnsem SB.sandbox_body SModTr.trans_fnsem
              SModTr.HoareFun at hsrc
            simp [fsp_some, SModTr.takeFSpec, SModTr.takeAny, SModTr.triggerAssume,
              fbody_trivial, SModTr.chooseAny, SModTr.triggerGuarantee, Red.bind,
              SBRed.bind, prophecyA_trans_sandbox_core, prophecyA_trans_sandbox_assume,
              prophecyA_trans_sandbox_guarantee, prophecyA_trans_sandbox_ret,
              itreeS.bind_bind, itreeS.bind_ret_l] at hsrc
            have hlt_src : thidx < thl_src.length :=
              (List.getElem?_eq_some_iff.mp hsrc).1
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx thl_src (pstore, rs_src)
              (coreE.Take (FSpec «Σ» (fspec_to_rel ProphecyA.close_spec))) _ hsrc]
            apply wsimg_take_src
            intro PQ
            apply wsimg_tau_src
            rcases PQ.related with ⟨spec_meta, HPQpre, HPQpost⟩
            rcases spec_meta with ⟨id_close, oldInst⟩
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _ (pstore, rs_src)
              (coreE.Take Any.t.{g+1}) _ (List.getElem?_set_self hlt_src)]
            apply wsimg_take_src
            intro varg
            apply wsimg_tau_src
            rw [comp_sched_src_handle_assume_get_res_set_bind
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _ pstore rs_src (PQ.Precond varg arg)
              (x <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                  Any.t.{g+1} (coreE.Take Any.t.{g+1}) ;;
                itreeV_itree (ModTr.handle_Assume (PQ.Precond x arg)) ;;;
                  vret <- ModTr.trans Any.t.{g+1}
                      (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                          (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                            Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                    retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                        Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                      itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                        ktr_src retv)
              (fun _ : EventUnit.{g+1} =>
                vret <- ModTr.trans Any.t.{g+1}
                  (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                      (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                        Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                    Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                  itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                    ktr_src retv)
              hlt_src]
            apply wsimg_tau_src
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _ (pstore, rs_src)
              (coreE.Take (EventResource.{g+1} «Σ»)) _
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_take_src
            intro mr_src
            apply wsimg_tau_src
            rw [comp_sched_src_assume
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (pstore, rs_src)
              (✓ mr_src ∧
                ((Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Precond varg arg ∗ Own rs_src))))
              mr_src
              (fun _ : EventUnit.{g+1} =>
                vret <- ModTr.trans Any.t.{g+1}
                    (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                        (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                          Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                  retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                    itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                      ktr_src retv)
              (by
                simpa [itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_take_src
            intro srcAssume
            apply wsimg_tau_src
            rw [comp_sched_src_put_res
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (pstore, rs_src)
              mr_src
              (fun _ : EventUnit.{g+1} =>
                vret <- ModTr.trans Any.t.{g+1}
                    (SB.sandbox (ProphecyA.mask («Σ» := «Σ»))
                      (SModTr.trans (Γ := Γ) (α := α) (β := β) sp0
                        (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                          Any.t.{g+1} (coreE.Choose Any.t.{g+1})))) ;;
                  retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                      Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                    itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                      ktr_src retv)
              (by
                simpa [itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_tau_src
            apply wsimg_tau_src
            rw [comp_sched_src_prophecyA_body_choose
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              ((pstore, rs_src).1,
                mr_src)
              sp0
              (fun vret : Any.t.{g+1} =>
                retv <- trigger (E := coreE.{g+1}) (F := lmodE.{g+1} (GRAUR «Σ»))
                    Any.t.{g+1} (coreE.Choose Any.t.{g+1}) ;;
                  itreeV_itree (ModTr.handle_Guarantee (PQ.Postcond vret retv)) ;;;
                    ktr_src retv)
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_choose_src
            refine ⟨unitAny, ?_⟩
            apply wsimg_tau_src
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              (coreE.Choose Any.t.{g+1}) _
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_choose_src
            refine ⟨unitAny, ?_⟩
            apply wsimg_tau_src
            rw [comp_sched_src_handle_guarantee_get_res_seq
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              ((pstore, rs_src).1)
              mr_src
              (PQ.Postcond unitAny unitAny)
              (ktr_src unitAny)
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_tau_src
            have HpreTgt :
                (Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Precond varg arg ∗ Own (rs_tgt • rs_proph))) := by
              iintro Hmr
              imod srcAssume.down.down.2 $$ Hmr with ⟨Hpre, HsrcOwn⟩
              imod (Own_Upd REQ) $$ HsrcOwn with HtgtProph
              imodintro
              isplitl [Hpre]
              · iexact Hpre
              · iexact HtgtProph
            have HargEntail :
                (Own mr_src : iProp «Σ») ⊢
                  ⌜arg = ((id_close↑) : Any.t.{g+1})⌝ := by
              iintro Hmr
              imod HpreTgt $$ Hmr with ⟨Hpre, _⟩
              rw [HPQpre]
              simp only [ProphecyA.close_spec, fspec_simple]
              icases Hpre with ⟨%HvargArg, Hrest⟩
              icases Hrest with ⟨%HvargClose, _Hproph⟩
              ipure_intro
              exact Eq.trans (Eq.symm HvargArg) HvargClose
            have Harg : arg = ((id_close↑) : Any.t.{g+1}) :=
              Own_pure_soundness srcAssume.down.down.1 HargEntail
            have HownSplit :
                (Own (rs_tgt • rs_proph) : iProp «Σ») ⊢
                  iprop(Own rs_tgt ∗
                    own (prophGS.proph_name «Σ») (proph_auth_r free_ids proph_map)) := by
              rw [RS, Own_op, Own_iRes_singleton_eq_own]
            have HprophAuthValid :
                ✓ (proph_r id_close oldInst • proph_auth_r free_ids proph_map) := by
              apply Own_pure_soundness srcAssume.down.down.1
              iintro Hmr
              imod HpreTgt $$ Hmr with ⟨Hpre, Hown⟩
              ihave Hsplit := HownSplit $$ Hown
              icases Hsplit with ⟨_Htgt, Hauth⟩
              rw [HPQpre]
              simp only [ProphecyA.close_spec, fspec_simple]
              icases Hpre with ⟨_, Hrest⟩
              icases Hrest with ⟨_, HprophOwn⟩
              have HvalidEnt :
                  iprop(proph («Σ» := «Σ») id_close oldInst ∗
                    own (prophGS.proph_name «Σ»)
                      (proph_auth_r free_ids proph_map)) ⊢
                    ⌜✓ (proph_r id_close oldInst •
                      proph_auth_r free_ids proph_map)⌝ := by
                unfold proph
                exact own_valid_2 («Σ» := «Σ») (A := ProphRA.{g})
                  (prophGS.proph_name «Σ»)
                  (proph_r id_close oldInst)
                  (proph_auth_r free_ids proph_map)
              iapply HvalidEnt
              isplitl [HprophOwn]
              · iexact HprophOwn
              · iexact Hauth
            have HauthValid := proph_auth_valid free_ids proph_map id_close oldInst
              HprophAuthValid
            have Hnotfree : ¬ free_ids id_close := HauthValid.1
            have Hmap : proph_map id_close = oldInst := HauthValid.2
            let free_ids' : Prophecy.ID.{g} → Prop :=
              fun id' => free_ids id' ∨ id' = id_close
            let rs_proph' : GRAUR «Σ» :=
              iRes_singleton (prophGS.proph_name «Σ»)
                (proph_auth_r free_ids' proph_map)
            have Hupd :
                proph_r id_close oldInst • proph_auth_r free_ids proph_map ~~>₀
                  free_id_r (fun id' : Prophecy.ID.{g} => id' = id_close) •
                    proph_auth_r free_ids' proph_map := by
              apply proph_close_update
              · exact Hnotfree
              · exact Hmap
            have HpostEntail :
                (Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Postcond unitAny unitAny ∗ Own (rs_tgt • rs_proph'))) := by
              iintro Hmr
              imod HpreTgt $$ Hmr with ⟨Hpre, Hown⟩
              ihave Hsplit := HownSplit $$ Hown
              icases Hsplit with ⟨Htgt, Hauth⟩
              rw [HPQpre]
              simp only [ProphecyA.close_spec, fspec_simple]
              icases Hpre with ⟨_, Hrest⟩
              icases Hrest with ⟨_, HprophOwn⟩
              unfold proph
              ihave HownPair :
                  iprop(own (prophGS.proph_name «Σ»)
                      (proph_r id_close oldInst) ∗
                    own (prophGS.proph_name «Σ»)
                      (proph_auth_r free_ids proph_map)) $$ [HprophOwn Hauth]
              · isplitl [HprophOwn]
                · iexact HprophOwn
                · iexact Hauth
              imod (own_update_2 («Σ» := «Σ») (A := ProphRA.{g})
                  (prophGS.proph_name «Σ») Hupd) $$ HownPair with Hnew
              ieval (rewrite [own_op]) in Hnew
              icases Hnew with ⟨Hfree, HauthNew⟩
              imodintro
              isplitl [Hfree]
              · rw [HPQpost]
                simp only [ProphecyA.close_spec, fspec_simple]
                isplitl []
                · ipure_intro
                  trivial
                · isplitl []
                  · ipure_intro
                    rfl
                  · unfold free_id
                    iexact Hfree
              · rw [Own_op]
                isplitl [Htgt]
                · iexact Htgt
                · unfold rs_proph'
                  rw [Own_iRes_singleton_eq_own]
                  iexact HauthNew
            have HsrcOwnFinal :
                (Own mr_src : iProp «Σ») ⊢
                  iprop(|==> Own (rs_tgt • rs_proph')) := by
              iintro Hmr
              imod HpostEntail $$ Hmr with ⟨_, Hown⟩
              imodintro
              iexact Hown
            have HfinalValid : ✓ (rs_tgt • rs_proph') :=
              Own_wand_valid HsrcOwnFinal srcAssume.down.down.1
            rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              (coreE.Choose (EventResource.{g+1} «Σ»)) _
              (List.getElem?_set_self (by simpa using hlt_src))]
            apply wsimg_choose_src
            refine ⟨rs_tgt • rs_proph', ?_⟩
            apply wsimg_tau_src
            let Psrc : Prop :=
              ✓ (rs_tgt • rs_proph') ∧
                ((Own mr_src : iProp «Σ») ⊢
                  iprop(|==> (PQ.Postcond unitAny unitAny ∗ Own (rs_tgt • rs_proph'))))
            rw [comp_sched_src_guarantee
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              Psrc (rs_tgt • rs_proph')
              (fun _ : EventUnit.{g+1} => ktr_src unitAny)
              (by
                simpa [Psrc, itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_choose_src
            refine ⟨(ULift.up (PLift.up ⟨HfinalValid, HpostEntail⟩) :
              EventProp.{g+1} Psrc), ?_⟩
            apply wsimg_tau_src
            rw [comp_sched_src_put_res
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx _
              (((pstore, rs_src).1,
                mr_src))
              (rs_tgt • rs_proph')
              (fun _ : EventUnit.{g+1} => ktr_src unitAny)
              (by
                simpa [itreeS.bind_bind, itreeS.bind_ret_l] using
                  (List.getElem?_set_self (by simpa using hlt_src)))]
            apply wsimg_tau_src
            apply wsimg_tau_src
            have NEXTwf :
                wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                  (ktr_src unitAny) (false, ktr_tgt unitAny) := by
              cases NEXT with
              | inl h => exact h
              | inr hbot => cases hbot
            have INV' : ∀ id, ¬ free_ids' id →
                ∃ obs_str,
                  extrace_obs_stream_relation mn id (proph_map id).1
                    extr_after_tau2 obs_str ∧
                    ∀ i',
                      consistent_sany (proph_map id).1
                        (Prophecy.firstn
                          (fun i => nth
                            (stream_app
                              (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                              (stream_map SAny.upcast obs_str)) i) i')
                        (proph_map id).2.1 := by
              intro id NOTFREE
              have NOTFREEold : ¬ free_ids id := by
                intro hfree
                exact NOTFREE (Or.inl hfree)
              have Hne : id_close ≠ id := by
                intro h
                exact NOTFREE (Or.inr h.symm)
              rcases INV id NOTFREEold with ⟨obs_str, Hrel, Hcons⟩
              refine ⟨obs_str, ?_, Hcons⟩
              have HrelArg :
                  extrace_obs_stream_relation mn id (proph_map id).1
                    (ExTr.interact
                      (outinE.obs_io
                        (prefix_proph ++ fn_name (Prophecy.close.{g} mn))
                        Any.t.{g+1} prophUnit.{g+1}
                        ((id_close↑) : Any.t.{g+1}) ret)
                      (ExTr.tau (ExTr.tau extr_after_tau2))) obs_str := by
                simpa [Harg] using Hrel
              have Hrel1 :
                  extrace_obs_stream_relation mn id (proph_map id).1
                    (ExTr.tau (ExTr.tau extr_after_tau2)) obs_str :=
                extrace_obs_stream_relation_new_close_other_inv (mn := mn)
                  (id := id) (id' := id_close) (Pr := (proph_map id).1)
                  (fn := fn_name (Prophecy.close.{g} mn))
                  (O := prophUnit.{g+1}) (r := ret)
                  (HFN := by
                    right
                    simp [proph_close_name, Prophecy.close, fn_name, fnsig])
                  (HNE := Hne)
                  HrelArg
              exact extrace_obs_stream_relation_tau_inv (mn := mn)
                (extrace_obs_stream_relation_tau_inv (mn := mn) Hrel1)
            apply wsimg_endsim
            intro HTGT
            apply hco
            exact ⟨rfl, rfl, rs_tgt • rs_proph', rs_tgt, rs_proph',
              rs_prog_tgt, rs_prog_src, proph_map, free_ids', thidx,
              thl_src.set thidx (ktr_src unitAny),
              thl_tgt.set thidx (false, ktr_tgt unitAny), pstore,
              by simp [List.set_set], rfl, HfinalValid, Update.id, rfl,
              List_forall₂_set WF NEXTwf, INV', HTGT⟩) TBEH)
      | wf_sget key ktr_src ktr_tgt NEXT =>
          rw [show cris_sget («Σ» := «Σ») key =
              itreeV_itree (ModTr.handle_pgE Any.t.{g+1} (pgE.SGet key)) by rfl] at hsrc htgt
          unfold ModTr.handle_pgE ModTr.get_kv itreeV_itree at hsrc htgt
          rw [itreeS.bind_bind] at hsrc htgt
          simp only [itreeS.bind_ret_l] at hsrc htgt
          rw [comp_sched_src_supdate
            (LMod.prog
              (Mod.to_lmod
                (md ★
                  ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                    («Σ» := «Σ») mn sp)
                rs_prog_src))
            thidx thl_src (pstore, rs_src)
            (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ hsrc]
          rw [comp_sched_tgt_supdate mn
            (LMod.prog
              (Mod.to_lmod
                (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
                rs_prog_tgt))
            thidx thl_tgt (pstore, rs_tgt)
            false (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ htgt] at TBEH ⊢
          simp only [Prod.mk.eta, Prod.fst, Prod.snd] at TBEH ⊢
          exact (show wsimg rr false false extr0 _ _ from by
            apply wsimg_tau_src
            apply wsimg_tau_tgt
            intro extr' EQ
            subst EQ
            let v : Any.t.{g+1} :=
              match pstore[key]? with
              | some (some v) => v
              | _ => unitAny
            have NEXTwf :
                wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                  (ktr_src v) (false, ktr_tgt v) := by
              cases NEXT v with
              | inl h => exact h
              | inr hbot => cases hbot
            have INV' : ∀ id, ¬ free_ids id →
                ∃ obs_str,
                  extrace_obs_stream_relation mn id (proph_map id).1 extr' obs_str ∧
                    ∀ i',
                      consistent_sany (proph_map id).1
                        (Prophecy.firstn
                          (fun i => nth
                            (stream_app
                              (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                              (stream_map SAny.upcast obs_str)) i) i')
                        (proph_map id).2.1 := by
              intro id NOTFREE
              rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
              exact ⟨obs_str, extrace_obs_stream_relation_tau_inv (mn := mn) Hrel, Hcons⟩
            apply wsimg_endsim
            intro HTGT
            apply hco
            exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
              proph_map, free_ids, thidx, thl_src.set thidx (ktr_src v),
              thl_tgt.set thidx (false, ktr_tgt v), pstore, rfl, rfl, VALID, REQ,
              RS, List_forall₂_set WF NEXTwf, INV', HTGT⟩) TBEH
      | wf_sput key a ktr_src ktr_tgt NEXT =>
          have hlt_src : thidx < thl_src.length := (List.getElem?_eq_some_iff.mp hsrc).1
          have hlt_tgt : thidx < thl_tgt.length := (List.getElem?_eq_some_iff.mp htgt).1
          rw [show cris_sput («Σ» := «Σ») key a =
              itreeV_itree (ModTr.handle_pgE EventUnit.{g+1} (pgE.SPut key a)) by rfl]
            at hsrc htgt
          unfold ModTr.handle_pgE ModTr.put_kv itreeV_itree at hsrc htgt
          rw [itreeS.bind_bind] at hsrc htgt
          rw [comp_sched_src_supdate
            (LMod.prog
              (Mod.to_lmod
                (md ★
                  ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                    («Σ» := «Σ») mn sp)
                rs_prog_src))
            thidx thl_src (pstore, rs_src)
            (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ hsrc]
          rw [comp_sched_tgt_supdate mn
            (LMod.prog
              (Mod.to_lmod
                (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
                rs_prog_tgt))
            thidx thl_tgt (pstore, rs_tgt)
            false (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ htgt] at TBEH ⊢
          simp only [Prod.mk.eta, Prod.fst, Prod.snd] at TBEH ⊢
          exact (show wsimg rr false false extr0 _ _ from by
            simp only [sPut] at TBEH ⊢
            have hsrc2 :
                (thl_src.set thidx
                  (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
                    EventUnit.{g+1}
                    (lstateE.SUpdate
                      (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                        ((PartialMap.insert pstore key (some a),
                          rs_src), PUnit.unit))) ;;
                    ktr_src x))[thidx]? =
                  some
                    (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
                      EventUnit.{g+1}
                      (lstateE.SUpdate
                        (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                          ((PartialMap.insert pstore key (some a),
                            rs_src), PUnit.unit))) ;;
                      ktr_src x) := by
              exact List.getElem?_set_self hlt_src
            have htgt2 :
                (thl_tgt.set thidx
                  (false,
                    x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
                      EventUnit.{g+1}
                      (lstateE.SUpdate
                        (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                          ((PartialMap.insert pstore key (some a),
                            rs_tgt), PUnit.unit))) ;;
                      ktr_tgt x))[thidx]? =
                  some
                    (false,
                      x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
                        EventUnit.{g+1}
                        (lstateE.SUpdate
                          (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                            ((PartialMap.insert pstore key (some a),
                              rs_tgt), PUnit.unit))) ;;
                        ktr_tgt x) := by
              exact List.getElem?_set_self hlt_tgt
            rw [comp_sched_src_supdate
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx
              (thl_src.set thidx
                (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
                  EventUnit.{g+1}
                  (lstateE.SUpdate
                    (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                      ((PartialMap.insert pstore key (some a),
                        rs_src), PUnit.unit))) ;;
                  ktr_src x))
              (pstore, rs_src)
              (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                ((PartialMap.insert pstore key (some a),
                  rs_src), PUnit.unit))
              ktr_src hsrc2]
            rw [comp_sched_tgt_supdate mn
              (LMod.prog
                (Mod.to_lmod
                  (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                    («Σ» := «Σ») mn)
                  rs_prog_tgt))
              thidx
              (thl_tgt.set thidx
                (false,
                  x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
                    EventUnit.{g+1}
                    (lstateE.SUpdate
                      (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                        ((PartialMap.insert pstore key (some a),
                          rs_tgt), PUnit.unit))) ;;
                    ktr_tgt x))
              (pstore, rs_tgt)
              false
              (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                ((PartialMap.insert pstore key (some a),
                  rs_tgt), PUnit.unit))
              ktr_tgt htgt2] at TBEH ⊢
            simp only [Prod.fst, Prod.snd] at TBEH ⊢
            apply wsimg_tau_src
            apply wsimg_tau_tgt
            intro extr' EQ
            subst EQ
            apply wsimg_tau_src
            apply wsimg_tau_tgt
            intro extr'' EQ
            subst EQ
            have NEXTwf :
                wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                  (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit) := by
              cases NEXT with
              | inl h => exact h
              | inr hbot => cases hbot
            have INV' : ∀ id, ¬ free_ids id →
                ∃ obs_str,
                  extrace_obs_stream_relation mn id (proph_map id).1 extr'' obs_str ∧
                    ∀ i',
                      consistent_sany (proph_map id).1
                        (Prophecy.firstn
                          (fun i => nth
                            (stream_app
                              (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                              (stream_map SAny.upcast obs_str)) i) i')
                        (proph_map id).2.1 := by
              intro id NOTFREE
              rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
              exact ⟨obs_str,
                extrace_obs_stream_relation_tau_inv (mn := mn)
                  (extrace_obs_stream_relation_tau_inv (mn := mn) Hrel),
                Hcons⟩
            have hsrc_setset :
                (thl_src.set thidx
                    (x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
                      EventUnit.{g+1}
                      (lstateE.SUpdate
                        (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                          ((PartialMap.insert pstore key (some a),
                            rs_src), PUnit.unit))) ;;
                      ktr_src x)).set thidx (ktr_src PUnit.unit) =
                  thl_src.set thidx (ktr_src PUnit.unit) := by
              rw [List.set_set]
            have htgt_setset :
                (thl_tgt.set thidx
                    (false,
                      x <- trigger (E := lstateE.{g+1} (GRAUR «Σ»)) (F := lmodE.{g+1} (GRAUR «Σ»))
                        EventUnit.{g+1}
                        (lstateE.SUpdate
                          (fun _ : lstateT.{g+1} (GRAUR «Σ») =>
                            ((PartialMap.insert pstore key (some a),
                              rs_tgt), PUnit.unit))) ;;
                        ktr_tgt x)).set thidx (false, ktr_tgt PUnit.unit) =
                  thl_tgt.set thidx (false, ktr_tgt PUnit.unit) := by
              rw [List.set_set]
            apply wsimg_endsim
            intro HTGT
            apply hco
            exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
              proph_map, free_ids, thidx, thl_src.set thidx (ktr_src PUnit.unit),
              thl_tgt.set thidx (false, ktr_tgt PUnit.unit),
              PartialMap.insert pstore key (some a), by rw [hsrc_setset],
              by rw [htgt_setset], VALID, REQ, RS, List_forall₂_set WF NEXTwf, INV',
              HTGT⟩) TBEH
      | wf_Guarantee iP ktr_src ktr_tgt NEXT =>
          rw [show cris_guarantee («Σ» := «Σ») iP =
              itreeV_itree (ModTr.handle_Guarantee iP) by rfl] at hsrc htgt
          unfold ModTr.handle_Guarantee ModTr.get_res itreeV_itree at hsrc htgt
          rw [itreeS.bind_bind] at hsrc htgt
          rw [comp_sched_src_supdate
            (LMod.prog
              (Mod.to_lmod
                (md ★
                  ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                    («Σ» := «Σ») mn sp)
                rs_prog_src))
            thidx thl_src (pstore, rs_src)
            (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ hsrc]
          rw [comp_sched_tgt_supdate mn
            (LMod.prog
              (Mod.to_lmod
                (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                  («Σ» := «Σ») mn)
                rs_prog_tgt))
            thidx thl_tgt (pstore, rs_tgt)
            false (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ htgt] at TBEH ⊢
          simp only [Prod.fst, Prod.snd] at TBEH ⊢
          refine (wsimg_tau_src rr false false extr0 _ _ ?_) TBEH
          apply wsimg_tau_tgt
          intro extr' EQ
          subst EQ
          rw [itreeS.bind_bind] at TBEH ⊢
          have hlt_src : thidx < thl_src.length :=
            (List.getElem?_eq_some_iff.mp hsrc).1
          have hlt_tgt : thidx < thl_tgt.length :=
            (List.getElem?_eq_some_iff.mp htgt).1
          let srcChooseTree : LTreeΣ :=
            mr' <- strigger (coreE.Choose (EventResource «Σ»)) ;;
              x <- guarantee
                  (✓ mr' ∧ (Own rs_src ⊢ |==> (iP ∗ Own mr'))) ;;;
                ModTr.put_res mr' ;;
              ktr_src x
          let tgtChooseTree : Bool × LTreeΣ :=
            (false,
              mr' <- strigger (coreE.Choose (EventResource «Σ»)) ;;
                x <- guarantee
                    (✓ mr' ∧ (Own rs_tgt ⊢ |==> (iP ∗ Own mr'))) ;;;
                  ModTr.put_res mr' ;;
                ktr_tgt x)
          have hsrc_choose :
                (thl_src.set thidx srcChooseTree)[thidx]? =
                  some srcChooseTree := by
            exact List.getElem?_set_self hlt_src
          have htgt_choose :
                (thl_tgt.set thidx tgtChooseTree)[thidx]? =
                  some tgtChooseTree := by
            exact List.getElem?_set_self hlt_tgt
          rw [comp_sched_src_core
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx
              (thl_src.set thidx srcChooseTree)
              (pstore, rs_src)
              (coreE.Choose (EventResource «Σ»))
              (fun mr' : EventResource «Σ» =>
                x <- guarantee
                    (✓ mr' ∧ (Own rs_src ⊢ |==> (iP ∗ Own mr'))) ;;;
                  ModTr.put_res mr' ;;
                ktr_src x) hsrc_choose]
          rw [comp_sched_tgt_choose mn
              (LMod.prog
                (Mod.to_lmod
                  (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                    («Σ» := «Σ») mn)
                  rs_prog_tgt))
              thidx
              (thl_tgt.set thidx tgtChooseTree)
              (pstore, rs_tgt)
              false
              (fun mr' : EventResource «Σ» =>
                x <- guarantee
                    (✓ mr' ∧ (Own rs_tgt ⊢ |==> (iP ∗ Own mr'))) ;;;
                  ModTr.put_res mr' ;;
                ktr_tgt x) htgt_choose] at TBEH
          rw [itreeS.bind_bind]
          rw [comp_sched_tgt_choose mn
              (LMod.prog
                (Mod.to_lmod
                  (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                    («Σ» := «Σ») mn)
                  rs_prog_tgt))
              thidx
              (thl_tgt.set thidx tgtChooseTree)
              (pstore, rs_tgt)
              false
              (fun mr' : EventResource «Σ» =>
                x <- guarantee
                    (✓ mr' ∧ (Own rs_tgt ⊢ |==> (iP ∗ Own mr'))) ;;;
                  ModTr.put_res mr' ;;
                ktr_tgt x) htgt_choose]
          apply wsimg_choose_tgt
          intro mr_tgt extr_choose EQchoose
          subst EQchoose
          apply wsimg_choose_src
          refine ⟨mr_tgt • rs_proph, ?_⟩
          apply wsimg_tau_src
          apply wsimg_tau_tgt
          intro extr_after_choose EQchoose_tau
          subst EQchoose_tau
          simp only [EventResource]
          let Psrc : Prop :=
            ✓ (mr_tgt • rs_proph) ∧
              ((Own rs_src : iProp «Σ») ⊢
                iprop(|==> (iP ∗ Own (mr_tgt • rs_proph))))
          let Ptgt : Prop :=
            ✓ mr_tgt ∧
              ((Own rs_tgt : iProp «Σ») ⊢ iprop(|==> (iP ∗ Own mr_tgt)))
          let srcGuaranteeTree : LTreeΣ :=
            x <- (guarantee (E := lmodE.{g+1} (GRAUR «Σ»)) Psrc ;;;
                ModTr.put_res (mr_tgt • rs_proph)) ;;
              ktr_src x
          let tgtGuaranteeTree : Bool × LTreeΣ :=
            (false,
              x <- (guarantee (E := lmodE.{g+1} (GRAUR «Σ»)) Ptgt ;;;
                  ModTr.put_res mr_tgt) ;;
                ktr_tgt x)
          have hsrc_guarantee :
                ((thl_src.set thidx srcChooseTree).set thidx srcGuaranteeTree)[thidx]? =
                  some srcGuaranteeTree := by
            exact List.getElem?_set_self (by simpa using hlt_src)
          have htgt_guarantee :
                ((thl_tgt.set thidx tgtChooseTree).set thidx tgtGuaranteeTree)[thidx]? =
                  some tgtGuaranteeTree := by
            exact List.getElem?_set_self (by simpa using hlt_tgt)
          rw [comp_sched_src_guarantee
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx
              ((thl_src.set thidx srcChooseTree).set thidx srcGuaranteeTree)
              (pstore, rs_src)
              Psrc (mr_tgt • rs_proph) ktr_src hsrc_guarantee]
          rw [comp_sched_tgt_guarantee mn
              (LMod.prog
                (Mod.to_lmod
                  (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                    («Σ» := «Σ») mn)
                  rs_prog_tgt))
              thidx
              ((thl_tgt.set thidx tgtChooseTree).set thidx tgtGuaranteeTree)
              (pstore, rs_tgt)
              false Ptgt mr_tgt ktr_tgt htgt_guarantee]
          apply wsimg_choose_tgt
          intro targetProof extr_after_guarantee EQguarantee
          subst EQguarantee
          have targetValid : ✓ mr_tgt := targetProof.down.down.1
          have targetEntail :
              (Own rs_tgt : iProp «Σ») ⊢
                iprop(|==> (iP ∗ Own mr_tgt)) := targetProof.down.down.2
          have Hcomb :
              (Own (rs_tgt • rs_proph) : iProp «Σ») ⊢
                iprop(|==> (iP ∗ Own (mr_tgt • rs_proph))) := by
            rw [Own_op]
            iintro H
            icases H with ⟨Htgt, Hproph⟩
            imod targetEntail $$ Htgt with ⟨HP, HnewTgt⟩
            imodintro
            isplitl [HP]
            · iexact HP
            · rw [Own_op]
              isplitl [HnewTgt]
              · iexact HnewTgt
              · iexact Hproph
          have HsrcPost :
              (Own rs_src : iProp «Σ») ⊢
                iprop(|==> (iP ∗ Own (mr_tgt • rs_proph))) := by
            iintro Hsrc
            imod (Own_Upd REQ) $$ Hsrc with Htgt
            imod Hcomb $$ Htgt with Hres
            imodintro
            iexact Hres
          have HsrcOwn :
              (Own rs_src : iProp «Σ») ⊢
                iprop(|==> Own (mr_tgt • rs_proph)) := by
            iintro Hsrc
            imod HsrcPost $$ Hsrc with ⟨_, Hown⟩
            imodintro
            iexact Hown
          have HsrcValid : ✓ (mr_tgt • rs_proph) :=
            Own_wand_valid HsrcOwn VALID
          apply wsimg_choose_src
          refine ⟨(ULift.up (PLift.up ⟨HsrcValid, HsrcPost⟩) : EventProp.{g+1} Psrc), ?_⟩
          apply wsimg_tau_src
          apply wsimg_tau_tgt
          intro extr_after_guarantee_tau EQguarantee_tau
          subst EQguarantee_tau
          let srcPutTree : LTreeΣ :=
            x <- ModTr.put_res (mr_tgt • rs_proph) ;; ktr_src x
          let tgtPutTree : Bool × LTreeΣ :=
            (false, x <- ModTr.put_res mr_tgt ;; ktr_tgt x)
          have hsrc_put :
                (((thl_src.set thidx srcChooseTree).set thidx srcGuaranteeTree).set thidx
                    srcPutTree)[thidx]? =
                  some srcPutTree := by
            exact List.getElem?_set_self (by simpa using hlt_src)
          have htgt_put :
                (((thl_tgt.set thidx tgtChooseTree).set thidx tgtGuaranteeTree).set thidx
                    tgtPutTree)[thidx]? =
                  some tgtPutTree := by
            exact List.getElem?_set_self (by simpa using hlt_tgt)
          rw [comp_sched_src_put_res
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx
              (((thl_src.set thidx srcChooseTree).set thidx srcGuaranteeTree).set thidx
                srcPutTree)
              (pstore, rs_src)
              (mr_tgt • rs_proph) ktr_src hsrc_put]
          rw [comp_sched_tgt_put_res mn
              (LMod.prog
                (Mod.to_lmod
                  (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                    («Σ» := «Σ») mn)
                  rs_prog_tgt))
              thidx
              (((thl_tgt.set thidx tgtChooseTree).set thidx tgtGuaranteeTree).set thidx
                tgtPutTree)
              (pstore, rs_tgt)
              false mr_tgt ktr_tgt htgt_put]
          apply wsimg_tau_src
          apply wsimg_tau_tgt
          intro extr_after_put1 EQput1
          subst EQput1
          apply wsimg_tau_src
          apply wsimg_tau_tgt
          intro extr_after_put2 EQput2
          subst EQput2
          have NEXTwf :
              wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit) := by
            cases NEXT with
            | inl h => exact h
            | inr hbot => cases hbot
          have INV' : ∀ id, ¬ free_ids id →
              ∃ obs_str,
                extrace_obs_stream_relation mn id (proph_map id).1
                  extr_after_put2 obs_str ∧
                  ∀ i',
                    consistent_sany (proph_map id).1
                      (Prophecy.firstn
                        (fun i => nth
                          (stream_app
                            (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                            (stream_map SAny.upcast obs_str)) i) i')
                      (proph_map id).2.1 := by
            intro id NOTFREE
            rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
            exact ⟨obs_str,
              extrace_obs_stream_relation_tau_inv (mn := mn)
                (extrace_obs_stream_relation_tau_inv (mn := mn)
                  (extrace_obs_stream_relation_tau_inv (mn := mn)
                    (extrace_obs_stream_relation_choose_inv (mn := mn)
                      (extrace_obs_stream_relation_tau_inv (mn := mn)
                        (extrace_obs_stream_relation_choose_inv (mn := mn)
                          (extrace_obs_stream_relation_tau_inv (mn := mn) Hrel)))))),
              Hcons⟩
          have hsrc_setset :
              (((thl_src.set thidx srcChooseTree).set thidx srcGuaranteeTree).set thidx
                  srcPutTree).set
                thidx (ktr_src PUnit.unit) =
                thl_src.set thidx (ktr_src PUnit.unit) := by
            rw [List.set_set, List.set_set, List.set_set]
          have htgt_setset :
              (((thl_tgt.set thidx tgtChooseTree).set thidx tgtGuaranteeTree).set thidx
                  tgtPutTree).set
                thidx (false, ktr_tgt PUnit.unit) =
                thl_tgt.set thidx (false, ktr_tgt PUnit.unit) := by
            rw [List.set_set, List.set_set, List.set_set]
          apply wsimg_endsim
          intro HTGT
          apply hco
          exact ⟨rfl, rfl, mr_tgt • rs_proph, mr_tgt, rs_proph,
            rs_prog_tgt, rs_prog_src, proph_map, free_ids, thidx,
            thl_src.set thidx (ktr_src PUnit.unit),
            thl_tgt.set thidx (false, ktr_tgt PUnit.unit),
            pstore, by rw [hsrc_setset], by rw [htgt_setset], HsrcValid,
            Update.id, RS, List_forall₂_set WF NEXTwf, INV', HTGT⟩
      | wf_AssumePrecise r ktr_src ktr_tgt NEXT =>
          rw [show cris_assumeRes («Σ» := «Σ») r =
              itreeV_itree (ModTr.handle_AssumeRes r) by rfl] at hsrc htgt
          unfold ModTr.handle_AssumeRes ModTr.get_res itreeV_itree at hsrc htgt
          rw [itreeS.bind_bind] at hsrc htgt
          rw [comp_sched_src_supdate
            (LMod.prog
              (Mod.to_lmod
                (md ★
                  ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                    («Σ» := «Σ») mn sp)
                rs_prog_src))
            thidx thl_src (pstore, rs_src)
            (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ hsrc]
          rw [comp_sched_tgt_supdate mn
            (LMod.prog
              (Mod.to_lmod
                (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                  («Σ» := «Σ») mn)
                rs_prog_tgt))
            thidx thl_tgt (pstore, rs_tgt)
            false (fun st : lstateT.{g+1} (GRAUR «Σ») => (st, st)) _ htgt] at TBEH ⊢
          simp only [Prod.fst, Prod.snd] at TBEH ⊢
          refine (wsimg_tau_src rr false false extr0 _ _ ?_) TBEH
          apply wsimg_tau_tgt
          intro extr_after_get EQget
          subst EQget
          rw [itreeS.bind_bind] at TBEH ⊢
          have hlt_src : thidx < thl_src.length :=
            (List.getElem?_eq_some_iff.mp hsrc).1
          have hlt_tgt : thidx < thl_tgt.length :=
            (List.getElem?_eq_some_iff.mp htgt).1
          let Psrc : Prop := ✓ (r • rs_src)
          let Ptgt : Prop := ✓ (r • rs_tgt)
          let srcAssumeTree : LTreeΣ :=
            assume (E := lmodE.{g+1} (GRAUR «Σ»)) Psrc ;;;
              x <- ModTr.put_res (r • rs_src) ;;
                ktr_src x
          let tgtAssumeTree : Bool × LTreeΣ :=
            (false,
              assume (E := lmodE.{g+1} (GRAUR «Σ»)) Ptgt ;;;
                x <- ModTr.put_res (r • rs_tgt) ;;
                  ktr_tgt x)
          have hsrc_assume :
                (thl_src.set thidx srcAssumeTree)[thidx]? =
                  some
                    (x <- (assume (E := lmodE.{g+1} (GRAUR «Σ»)) Psrc ;;;
                        ModTr.put_res (r • rs_src)) ;;
                      ktr_src x) := by
            simpa [srcAssumeTree, itreeS.bind_bind] using
              (List.getElem?_set_self (l := thl_src) (a := srcAssumeTree) hlt_src)
          have htgt_assume :
                (thl_tgt.set thidx tgtAssumeTree)[thidx]? =
                  some (false,
                    x <- (assume (E := lmodE.{g+1} (GRAUR «Σ»)) Ptgt ;;;
                        ModTr.put_res (r • rs_tgt)) ;;
                      ktr_tgt x) := by
            simpa [tgtAssumeTree, itreeS.bind_bind] using
              (List.getElem?_set_self (l := thl_tgt) (a := tgtAssumeTree) hlt_tgt)
          rw [comp_sched_src_assume
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx (thl_src.set thidx srcAssumeTree)
              (pstore, rs_src)
              Psrc (r • rs_src) ktr_src hsrc_assume]
          have htgt_assume_list :
              thl_tgt.set thidx
                  (false,
                    x <- (assume (E := lmodE.{g+1} (GRAUR «Σ»)) Ptgt ;;;
                        ModTr.put_res (r • rs_tgt)) ;;
                      ktr_tgt x) =
                thl_tgt.set thidx tgtAssumeTree := by
            simp [tgtAssumeTree, itreeS.bind_bind]
          rw [htgt_assume_list]
          rw [comp_sched_tgt_assume mn
              (LMod.prog
                (Mod.to_lmod
                  (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                    («Σ» := «Σ») mn)
                  rs_prog_tgt))
              thidx (thl_tgt.set thidx tgtAssumeTree)
              (pstore, rs_tgt)
              false Ptgt (r • rs_tgt) ktr_tgt htgt_assume] at TBEH ⊢
          apply wsimg_take_src
          intro srcProof
          have HtargetFullValid : ✓ (r • (rs_tgt • rs_proph)) := by
            have Hupd : r • rs_src ~~>₀ r • (rs_tgt • rs_proph) :=
              Update.op Update.id REQ
            exact Hupd none srcProof.down.down
          have HtargetValid : ✓ (r • rs_tgt) := by
            have hvalidAssoc : ✓ ((r • rs_tgt) • rs_proph) := by
              simpa [Discrete.CMRA.assoc] using HtargetFullValid
            exact Discrete.CMRA.valid_op_left hvalidAssoc
          apply wsimg_take_tgt
          intro extr_after_tgt_take EQtgtTake
          subst EQtgtTake
          refine ⟨(ULift.up (PLift.up HtargetValid) : EventProp.{g+1} Ptgt), ?_⟩
          apply wsimg_tau_src
          apply wsimg_tau_tgt
          intro extr_after_assume EQassume
          subst EQassume
          let srcPutTree : LTreeΣ :=
            x <- ModTr.put_res (r • rs_src) ;; ktr_src x
          let tgtPutTree : Bool × LTreeΣ :=
            (false, x <- ModTr.put_res (r • rs_tgt) ;; ktr_tgt x)
          have hsrc_put :
                ((thl_src.set thidx srcAssumeTree).set thidx srcPutTree)[thidx]? =
                  some srcPutTree := by
            exact List.getElem?_set_self (by simpa using hlt_src)
          have htgt_put :
                ((thl_tgt.set thidx tgtAssumeTree).set thidx tgtPutTree)[thidx]? =
                  some tgtPutTree := by
            exact List.getElem?_set_self (by simpa using hlt_tgt)
          rw [comp_sched_src_put_res
              (LMod.prog
                (Mod.to_lmod
                  (md ★
                    ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn sp)
                  rs_prog_src))
              thidx ((thl_src.set thidx srcAssumeTree).set thidx srcPutTree)
              (pstore, rs_src)
              (r • rs_src) ktr_src hsrc_put]
          rw [comp_sched_tgt_put_res mn
              (LMod.prog
                (Mod.to_lmod
                  (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                    («Σ» := «Σ») mn)
                  rs_prog_tgt))
              thidx ((thl_tgt.set thidx tgtAssumeTree).set thidx tgtPutTree)
              (pstore, rs_tgt)
              false (r • rs_tgt) ktr_tgt htgt_put]
          apply wsimg_tau_src
          apply wsimg_tau_tgt
          intro extr_after_put1 EQput1
          subst EQput1
          apply wsimg_tau_src
          apply wsimg_tau_tgt
          intro extr_after_put2 EQput2
          subst EQput2
          have NEXTwf :
              wf_sim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
                (ktr_src PUnit.unit) (false, ktr_tgt PUnit.unit) := by
            cases NEXT with
            | inl h => exact h
            | inr hbot => cases hbot
          have REQ' : r • rs_src ~~>₀ (r • rs_tgt) • rs_proph := by
            have Hraw : r • rs_src ~~>₀ r • (rs_tgt • rs_proph) :=
              Update.op Update.id REQ
            simpa [Discrete.CMRA.assoc] using Hraw
          have INV' : ∀ id, ¬ free_ids id →
              ∃ obs_str,
                extrace_obs_stream_relation mn id (proph_map id).1
                  extr_after_put2 obs_str ∧
                  ∀ i',
                    consistent_sany (proph_map id).1
                      (Prophecy.firstn
                        (fun i => nth
                          (stream_app
                            (List.map SAny.upcast (proph_map id).2.2 |>.reverse)
                            (stream_map SAny.upcast obs_str)) i) i')
                      (proph_map id).2.1 := by
            intro id NOTFREE
            rcases INV id NOTFREE with ⟨obs_str, Hrel, Hcons⟩
            have Hrel1 :
                extrace_obs_stream_relation mn id (proph_map id).1
                  (ExTr.take (EventProp.{g+1} Ptgt)
                    (ExTr.tau (ExTr.tau (ExTr.tau extr_after_put2)))) obs_str :=
              extrace_obs_stream_relation_tau_inv (mn := mn) Hrel
            have Hrel2 :
                extrace_obs_stream_relation mn id (proph_map id).1
                  (ExTr.tau (ExTr.tau (ExTr.tau extr_after_put2))) obs_str :=
              extrace_obs_stream_relation_take_inv (mn := mn) Hrel1
            have Hrel3 :
                extrace_obs_stream_relation mn id (proph_map id).1
                  (ExTr.tau (ExTr.tau extr_after_put2)) obs_str :=
              extrace_obs_stream_relation_tau_inv (mn := mn) Hrel2
            have Hrel4 :
                extrace_obs_stream_relation mn id (proph_map id).1
                  (ExTr.tau extr_after_put2) obs_str :=
              extrace_obs_stream_relation_tau_inv (mn := mn) Hrel3
            have Hrel5 :
                extrace_obs_stream_relation mn id (proph_map id).1
                  extr_after_put2 obs_str :=
              extrace_obs_stream_relation_tau_inv (mn := mn) Hrel4
            exact ⟨obs_str, Hrel5, Hcons⟩
          have hsrc_setset :
              (((thl_src.set thidx srcAssumeTree).set thidx srcPutTree).set
                thidx (ktr_src PUnit.unit)) =
                thl_src.set thidx (ktr_src PUnit.unit) := by
            rw [List.set_set, List.set_set]
          have htgt_setset :
              (((thl_tgt.set thidx tgtAssumeTree).set thidx tgtPutTree).set
                thidx (false, ktr_tgt PUnit.unit)) =
                thl_tgt.set thidx (false, ktr_tgt PUnit.unit) := by
            rw [List.set_set, List.set_set]
          apply wsimg_endsim
          intro HTGT
          apply hco
          exact ⟨rfl, rfl, r • rs_src, r • rs_tgt, rs_proph,
            rs_prog_tgt, rs_prog_src, proph_map, free_ids, thidx,
            thl_src.set thidx (ktr_src PUnit.unit),
            thl_tgt.set thidx (false, ktr_tgt PUnit.unit),
            pstore, by rw [hsrc_setset], by rw [htgt_setset], srcProof.down.down,
            REQ', RS, List_forall₂_set WF NEXTwf, INV', HTGT⟩
  change simg_ex false false extr
    (comp_sched_src
      (LMod.prog
        (Mod.to_lmod
          (md ★
            ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp)
          rs_prog_src))
      thidx thl_src (pstore, rs_src))
    (comp_sched_tgt mn
      (LMod.prog
        (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
          rs_prog_tgt))
      thidx thl_tgt (pstore, rs_tgt))
  apply hmain
  exact ⟨rfl, rfl, rs_src, rs_tgt, rs_proph, rs_prog_tgt, rs_prog_src,
    proph_map, free_ids, thidx, thl_src, thl_tgt, pstore,
    rfl, rfl, VALID, REQ, RS, WF, INV, TBEH⟩

@[rocq_alias ProphIA.adequacy_refines_mod]
theorem adequacy_refines_mod
    (sp : specmap.{g+1} «Σ»)
    (r_src r_tgt r_proph : GRAUR «Σ»)
    (Hreal : real_mod md)
    (WFMODT : Mod.wf
      (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn))
    (WFR : ✓ r_src)
    (REQ : r_src ~~>₀ r_tgt • r_proph)
    (RS : r_proph =
      iRes_singleton (prophGS.proph_name «Σ»)
        (proph_auth_r (fun _ : Prophecy.ID.{g} => True)
          (fun _ : Prophecy.ID.{g} => dummy_prophinst.{g}))) :
    refines_lmod
      (Mod.to_lmod
        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
        r_tgt)
      (Mod.to_lmod
        (md ★
          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
            («Σ» := «Σ») mn sp)
        r_src) := by
  unfold refines_lmod
  intro tr PR
  rcases prophecy_tgt_exbeh_exists (Γ := Γ) (α := α) (β := β) («Σ» := «Σ»)
      (md := md) (mn := mn) Hreal WFMODT
      (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())) r_tgt tr PR with
    ⟨extr, TREL, TBEH⟩
  refine simg_ex_adequacy false false extr tr
    (LMod.compile
      (Mod.to_lmod
        (md ★
          ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
            («Σ» := «Σ») mn sp)
        r_src)
      (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())))
    (proph_compile
      (Mod.to_lmod
        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
        r_tgt)
      mn (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())))
    TREL ?_
  cases hentry_tgt : PartialMap.get?
      (LMod.fnsems
        (Mod.to_lmod
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
          r_tgt))
      fname.entry with
  | none =>
      have hentry_src : PartialMap.get?
          (LMod.fnsems
            (Mod.to_lmod
              (md ★
                ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                  («Σ» := «Σ») mn sp)
              r_src))
          fname.entry = none := by
        rw [prophecyIA_entry_lmod_fnsems_eq (Γ := Γ) (α := α) (β := β)
          (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) sp r_src r_tgt,
          hentry_tgt]
      unfold LMod.compile proph_compile
      rw [hentry_src, hentry_tgt]
      simp [unwrapU, impossibleU_bind]
      unfold impossibleU
      apply paco5_fold
      apply _simg_ex.simg_ex_takeL (ps0 := false)
      intro h
      exact False.elim h.down.down
  | some i =>
      have hentry_src : PartialMap.get?
          (LMod.fnsems
            (Mod.to_lmod
              (md ★
                ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                  («Σ» := «Σ») mn sp)
              r_src))
          fname.entry = some i := by
        rw [prophecyIA_entry_lmod_fnsems_eq (Γ := Γ) (α := α) (β := β)
          (τ := τ) («Σ» := «Σ») (md := md) (mn := mn) sp r_src r_tgt,
          hentry_tgt]
      unfold proph_compile proph_trans proph_interp_callE at TBEH
      unfold LMod.compile proph_compile LModTr.trans LModTr.interp_callE proph_trans
        proph_interp_callE
      rw [hentry_tgt] at TBEH
      rw [hentry_src, hentry_tgt]
      simp [unwrapU, itreeS.bind_ret_l, ITree.map] at TBEH ⊢
      rw [show LMod.initial_st
            (Mod.to_lmod
              (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
              r_tgt) =
            (Mod.initial_st
              (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn),
              r_tgt) by rfl] at TBEH ⊢
      rw [show LMod.initial_st
            (Mod.to_lmod
              (md ★
                ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                  («Σ» := «Σ») mn sp)
              r_src) =
            (Mod.initial_st
              (md ★
                ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                  («Σ» := «Σ») mn sp),
              r_src) by rfl]
      rw [prophecyIA_initial_st_eq (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ») (md := md) (mn := mn) sp] at TBEH ⊢
      exact adequacy_aux (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
        (md := md) (mn := mn) (sp := sp)
        (rs_src := r_src) (rs_tgt := r_tgt) (rs_proph := r_proph)
        (rs_prog_tgt := r_tgt) (rs_prog_src := r_src)
        (proph_map := fun _ : Prophecy.ID.{g} => dummy_prophinst.{g})
        (free_ids := fun _ : Prophecy.ID.{g} => True)
        (extr := extr) (thidx := 0)
        (thl_src := [i (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ()))])
        (thl_tgt := [(false, i (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())))])
        (pstore :=
          Mod.initial_st
            (md ★
              ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                («Σ» := «Σ») mn sp))
        Hreal WFMODT WFR REQ RS
        (by
          constructor
          · exact pmod_fun_wf_sim (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») (md := md) (mn := mn) fname.entry i
              (Any.upcast (T := ULift.{g+1,0} Unit) (ULift.up ())) Hreal
              (prophecyI_entry_lmod_lookup_from_md (Γ := Γ) (α := α) (β := β)
                («Σ» := «Σ») (md := md) (mn := mn) r_tgt hentry_tgt)
          · constructor)
        (by
          intro id NOTFREE
          exact False.elim (NOTFREE trivial))
        TBEH

@[rocq_alias ProphIA.adequacy_refines]
theorem adequacy_refines (sp : specmap.{g+1} «Σ»)
    (Hreal : real_mod md) :
    ProphecyA.initial_cond («Σ» := «Σ») ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β) («Σ» := «Σ») mn)
        (md ★ ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
          («Σ» := «Σ») mn sp) := by
  have PROPH :
      ProphecyA.initial_cond («Σ» := «Σ») ⊢
        Own (iRes_singleton (prophGS.proph_name «Σ»)
          (proph_auth_r (fun _ : Prophecy.ID.{g} => True)
            (fun _ : Prophecy.ID.{g} => dummy_prophinst.{g}))) := by
    unfold ProphecyA.initial_cond proph_auth
    dsimp only
    rw [Own_iRes_singleton_eq_own]
  iintro INIT %WFMODT
  isplit
  · ipure_intro
    exact src_mod_wf (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ»)
      (md := md) (mn := mn) sp WFMODT
  · iintro WINV %t TGT
    irevert TGT INIT WINV
    iintro TGT INIT WINV
    apply entails_pointwise
    intro rs Vrs Hrs
    have Hrs' :
        (Own rs : iProp «Σ») ⊢
          iprop(Beh
              (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
                («Σ» := «Σ») mn) t ∗
            (ProphecyA.initial_cond («Σ» := «Σ») ∗
              winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                ((∅, ∅) : CoPset × CoPset))) := by
      iintro H
      ihave ⟨⟨TGT, INIT⟩, WINV⟩ := Hrs $$ H
      isplitl [TGT]
      · iexact TGT
      · isplitl [INIT]
        · iexact INIT
        · iexact WINV
    rcases Own_split' rs
        (Beh
          (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
            («Σ» := «Σ») mn) t)
        iprop(ProphecyA.initial_cond («Σ» := «Σ») ∗
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            ((∅, ∅) : CoPset × CoPset)) Vrs Hrs' with
      ⟨rt, Vrt, Hrt, Hrs⟩
    apply Own_general_completeness
    rw [Beh_unseal]
    intro rs' Vrs' LE
    have REF :
        refines_lmod
          (Mod.to_lmod
            (md ★ ProphecyI.t (Γ := Γ) (α := α) (β := β)
              («Σ» := «Σ») mn) rt)
          (Mod.to_lmod
            (md ★ ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
              («Σ» := «Σ») mn sp) rs') := by
      apply adequacy_refines_mod (Γ := Γ) (α := α) (β := β) (τ := τ)
        («Σ» := «Σ») (md := md) (mn := mn) sp rs' rt
        (iRes_singleton (prophGS.proph_name «Σ»)
          (proph_auth_r (fun _ : Prophecy.ID.{g} => True)
            (fun _ : Prophecy.ID.{g} => dummy_prophinst.{g})))
        Hreal WFMODT Vrs'
      · apply Own_bupd_update
        iintro S
        ihave S := Own_extends rs rs' LE $$ S
        ihave ⟨T, INIT, _⟩ := Hrs $$ S
        imodintro
        rw [Own_op]
        isplitl [T]
        · iexact T
        · iapply PROPH
          iexact INIT
      · rfl
    have TGT := Own_general_soundness Vrt Hrt
    rw [Beh_unseal] at TGT
    have TGT := TGT rt Vrt (Discrete.CMRA.inc_refl rt)
    exact REF t TGT

end ProphIA

end

end CRIS
