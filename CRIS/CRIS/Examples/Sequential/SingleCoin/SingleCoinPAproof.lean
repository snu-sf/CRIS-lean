/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.SingleCoin.SingleCoinA
public import CRIS.Examples.Sequential.SingleCoin.SingleCoinP
public import CRIS.Library.Prophecy.ProphecyA
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.Tactics
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public import Iris.BI.BigOp.BigSepList
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Single-coin prophecy-to-abstract proof

Lean port of `sequential/single_coin/SingleCoinPAproof.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

@[instance_reducible, rocq_alias coin_proph]
def coin_proph : Prophecy.t.{g} :=
  { Pro := SingleCoinBool.{g}
    Obs := SingleCoinBool.{g}
    consistent := fun l p => l = [] ∨ ∃ tl, l = tl ++ [p]
    obs_default := ULift.up true
    coverage := by
      intro seq
      refine ⟨seq 0, ?_⟩
      have hlast :
          ∀ n : Nat, ∃ tl,
            Prophecy.firstn seq n.succ = tl ++ [seq 0] := by
        intro n
        induction n with
        | zero =>
            exact ⟨[], by rfl⟩
        | succ n ih =>
            rcases ih with ⟨tl, htl⟩
            refine ⟨seq n.succ :: tl, ?_⟩
            calc
              Prophecy.firstn seq n.succ.succ =
                  seq n.succ :: Prophecy.firstn seq n.succ := rfl
              _ = seq n.succ :: (tl ++ [seq 0]) := by rw [htl]
              _ = (seq n.succ :: tl) ++ [seq 0] := rfl
      intro i
      cases i with
      | zero =>
          left
          rfl
      | succ n =>
          right
          exact hlast n }

namespace SingleCoinPA

universe g r s

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»] [coinGS «Σ»]

variable (mn : String) (sp : specmap.{g+1} «Σ»)

local instance (priority := default + 20) cMaskPass_singleCoinP_v_coins_sget :
    CMaskPass (msk_real (msk_scp SingleCoinP.scopes msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SingleCoinP.v_coins)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq,
      SingleCoinP.scopes, SingleCoinP.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 30) cMaskPass_singleCoinP_mask_v_coins_sget :
    CMaskPass (SingleCoinP.mask («Σ» := «Σ»))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (pgE.SGet SingleCoinP.v_coins)) where
  eq := by
    classical
    simp [SingleCoinP.mask, msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq,
      SingleCoinP.scopes, SingleCoinP.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 30) cMaskPass_singleCoinP_mask_v_coins_sput
    (v : Any.t.{g+1}) :
    CMaskPass (SingleCoinP.mask («Σ» := «Σ»))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SingleCoinP.v_coins v)) where
  eq := by
    classical
    simp [SingleCoinP.mask, msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq,
      SingleCoinP.scopes, SingleCoinP.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 30) cMaskPass_singleCoinP_mask_call
    {X : Type (g+2)} (ev : callE.{g+1} X) :
    CMaskPass (SingleCoinP.mask («Σ» := «Σ»))
      (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ») X ev) where
  eq := by
    cases ev <;>
      simp [SingleCoinP.mask, msk_real, msk_scp, msk_true, SB.msk_default,
        subevent_call_cris_eq]

local instance (priority := default + 20) cMaskPass_singleCoinP_v_coins_sput
    (v : Any.t.{g+1}) :
    CMaskPass (msk_real (msk_scp SingleCoinP.scopes msk_true))
      (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
        EventUnit.{g+1} (pgE.SPut SingleCoinP.v_coins v)) where
  eq := by
    classical
    simp [msk_real, msk_scp, SB.msk_default, subevent_pg_cris_eq,
      SingleCoinP.scopes, SingleCoinP.v_coins, sf]
    exact bool_decide_eq_true_2 True True.intro

local instance (priority := default + 10) cProgNormS_bind_msim_sget_src
    {R : Type r} {S : Type s}
    (k : key) (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormS (ITree.bind (msim_sget_src k ktr) h)
      (msim_sget_src k (fun v => ITree.bind (ktr v) h)) where
  eq := by
    unfold msim_sget_src
    rw [itreeS.bind_bind]

local instance (priority := default + 10) cProgNormT_bind_msim_sget_tgt
    {R : Type r} {S : Type s}
    (k : key) (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormT (ITree.bind (msim_sget_tgt k ktr) h)
      (msim_sget_tgt k (fun v => ITree.bind (ktr v) h)) where
  eq := by
    unfold msim_sget_tgt
    rw [itreeS.bind_bind]

local instance (priority := default + 10) cProgNormS_bind_msim_sput_src
    {R : Type r} {S : Type s}
    (k : key) (v : Any.t.{g+1})
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormS (ITree.bind (msim_sput_src k v ktr) h)
      (msim_sput_src k v (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_sput_src
    rw [itreeS.bind_bind]

local instance (priority := default + 10) cProgNormT_bind_msim_sput_tgt
    {R : Type r} {S : Type s}
    (k : key) (v : Any.t.{g+1})
    (ktr : EventUnit.{g+1} → itree (crisE.{g+1} «Σ») R)
    (h : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormT (ITree.bind (msim_sput_tgt k v ktr) h)
      (msim_sput_tgt k v (fun u => ITree.bind (ktr u) h)) where
  eq := by
    unfold msim_sput_tgt
    rw [itreeS.bind_bind]

@[rocq_alias SingleCoinPA.MA]
abbrev MA : Mod.t.{g+1} «Σ» :=
  SingleCoinA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp

@[rocq_alias SingleCoinPA.MI]
abbrev MI : Mod.t.{g+1} «Σ» :=
  SingleCoinP.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ★
    ProphecyA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn ∅

def liftCoin (b : SingleCoinBool.{g+1}) : SingleCoinBool.{g} :=
  ULift.up b.down

private theorem getElem?_insert {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} {m : GMap K A} {k : K} {x : A} :
    (PartialMap.insert m k x)[k]? = some x := by
  simpa [PartialMap.get?] using (Iris.Std.lookup_insert (M := GMap K) (K := K))

private theorem getElem?_insert_ne {K : Type u} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {A : Type v} {m : GMap K A} {i j : K} {x : A} (h : i ≠ j) :
    (PartialMap.insert m i x)[j]? = m[j]? := by
  simpa [PartialMap.get?] using (Iris.Std.lookup_insert_ne (M := GMap K) (K := K)
    (m := m) (i := i) (j := j) (x := x) h)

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

local instance (priority := default + 20) cProgNormT_sandbox_core_take_bind
    (msk : emask.{g+1} «Σ») {R : Type r} (X : Type (g+2))
    (ktr : X → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X))] :
    CProgNormT
      (SB.sandbox msk
        (ITree.bind
          (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X))
          ktr))
      (msim_take_tgt (X := X) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold msim_take_tgt
    rw [SBRed.bind]
    have hpass :
        SB.sandbox msk
            (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X)) =
          trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X) :=
      CProgNormT.eq
    rw [hpass]

local instance (priority := default + 30) cProgNormT_sandbox_takeFSpec_bind
    (msk : emask.{g+1} «Σ») {R : Type r} (fsp : fspec_rel.{g+1} «Σ»)
    (ktr : FSpec.{g+1} «Σ» fsp → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (FSpec.{g+1} «Σ» fsp) (coreE.Take (FSpec.{g+1} «Σ» fsp)))] :
    CProgNormT
      (SB.sandbox msk (ITree.bind (SModTr.takeFSpec («Σ» := «Σ») fsp) ktr))
      (msim_take_tgt (X := FSpec.{g+1} «Σ» fsp)
        (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold SModTr.takeFSpec
    exact CProgNormT.eq

local instance (priority := default + 30) cProgNormT_sandbox_takeAny_bind
    (msk : emask.{g+1} «Σ») {R : Type r}
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (coreE.Take Any.t.{g+1}))] :
    CProgNormT
      (SB.sandbox msk (ITree.bind (SModTr.takeAny («Σ» := «Σ»)) ktr))
      (msim_take_tgt (X := Any.t.{g+1}) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold SModTr.takeAny
    exact CProgNormT.eq

private theorem proph_coins_eq_of_downcast (i : Prophecy.ID.{g}) (n : Nat)
    (hname : i.1 = "SingleCoin")
    (hdown : SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n)) :
    i = SingleCoinP.proph_coins n := by
  rcases i with ⟨name, payload⟩
  simp only at hname
  subst name
  unfold SingleCoinP.proph_coins
  have hpayload :
      payload = (SAny.upcast (T := SingleCoinNat.{g}) (ULift.up n) : SAny.t.{g}) := by
    exact (SAny.downcast_upcast (T := SingleCoinNat.{g}) (ULift.up n) payload hdown).symm
  simp [hpayload]

private theorem free_id_snoc_pred_iff (len : Nat) :
    ∀ i : Prophecy.ID.{g},
      (if i = SingleCoinP.proph_coins len then False
       else i.1 = "SingleCoin" ∧ ∃ n : Nat,
        SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧
          n ≥ len) ↔
      i.1 = "SingleCoin" ∧ ∃ n : Nat,
        SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧
          n ≥ len + 1 := by
  intro i
  constructor
  · intro h
    by_cases hi : i = SingleCoinP.proph_coins len
    · simp [hi] at h
    · simp [hi] at h
      rcases h with ⟨hname, n, hdown, hge⟩
      refine ⟨hname, n, hdown, ?_⟩
      by_cases hn : n = len
      · subst n
        exact False.elim (hi (proph_coins_eq_of_downcast i len hname hdown))
      · omega
  · intro h
    by_cases hi : i = SingleCoinP.proph_coins len
    · exfalso
      rcases h with ⟨_hname, n, hdown, hge⟩
      subst i
      simp [SingleCoinP.proph_coins, SAny.upcast_downcast] at hdown
      omega
    · simp [hi]
      rcases h with ⟨hname, n, hdown, hge⟩
      refine ⟨hname, n, hdown, ?_⟩
      omega

private theorem liftCoin_inj (b₁ b₂ : SingleCoinBool.{g+1}) :
    liftCoin b₁ = liftCoin b₂ → b₁ = b₂ := by
  cases b₁
  cases b₂
  intro h
  simp [liftCoin] at h
  cases h
  rfl

private theorem coin_proph_singleton_consistent_eq {obs p : SingleCoinBool.{g}} :
    coin_proph.consistent [obs] p → obs = p := by
  intro h
  rcases h with hnil | ⟨tl, htl⟩
  · cases hnil
  · cases tl with
    | nil =>
        injection htl
    | cons _ tl =>
        injection htl with _ htail
        have hlen := congrArg List.length htail
        simp at hlen

private theorem list_set_eq_self_of_getElem?_eq_some {A : Type u}
    (l : List A) (i : Nat) (x : A) (h : l[i]? = some x) :
    l.set i x = l := by
  induction l generalizing i with
  | nil =>
      cases i <;> simp at h
  | cons y ys ih =>
      cases i with
      | zero =>
          simp at h
          cases h
          simp [List.set]
      | succ i =>
          simp [List.set]
          exact ih i (by simpa using h)

private theorem list_take_cons_drop_eq_set {A : Type u}
    (l : List A) (i : Nat) (x : A) (h : i < l.length) :
    l.take i ++ x :: l.drop (i + 1) = l.set i x := by
  induction l generalizing i x with
  | nil =>
      simp at h
  | cons y ys ih =>
      cases i with
      | zero =>
          simp [List.set]
      | succ i =>
          simp [List.set, ih i x (by simpa using h)]

@[rocq_alias SingleCoinPA.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ l_s : List SingleCoinBool.{g+1},
    ∃ l_t : List (Option SingleCoinBool.{g+1}),
      (SingleCoinP.v_coins ↦tgt (((l_t)↑) : Any.t.{g+1})) ∗
        ⌜l_s.length = l_t.length⌝ ∗
        free_id («Σ» := «Σ») (fun i : Prophecy.ID.{g} =>
          i.1 = "SingleCoin" ∧ ∃ n : Nat,
            SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧
              n ≥ l_t.length) ∗
        SingleCoinA.coin_auth («Σ» := «Σ») l_s ∗
        [∗list] i ↦ ob ∈ l_t,
          ∃ b : SingleCoinBool.{g+1}, ∃ ol : List SingleCoinBool.{g},
            proph («Σ» := «Σ») (SingleCoinP.proph_coins i)
              (⟨_root_.CRIS.coin_proph.{g}, (liftCoin b, ol)⟩ : ProphInst.{g}) ∗
            ⌜l_s[i]? = some b ∧
              (match ob with
              | some b' => b' = b ∧ ol = [liftCoin b]
              | none => ol = []) ∧
              _root_.CRIS.coin_proph.consistent ol (liftCoin b)⌝)

private theorem smod_sandbox_lookup_of_fnsems
    (sp0 : specmap.{g+1} «Σ») (sm : SMod.t.{g+1} «Σ») {fno : fname}
    {x : fnsem_type.{g+1} «Σ»}
    (h : PartialMap.get? (SMod.fnsems sm) fno = some (some x)) :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp0 sm))) fno =
        some (SB.sandbox_body (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) sp0 x)) := by
  rw [sandbox_fnsemmap_lookup]
  simp only [SMod.to_mod, Mod.fnsems, SMod.fnsems, cStart_lookup_extTreeMap_map]
  unfold SMod.fnsems at h
  rw [h]
  rfl

private abbrev newBodyS : fbody.{g+1} «Σ» :=
  SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp
      (msk_scp SingleCoinA.scopes msk_true,
        (fsp_some (SingleCoinA.new_spec («Σ» := «Σ»)), fbody_trivial)))

private abbrev newBodyT : fbody.{g+1} «Σ» :=
  SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinP.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.«new».{g}) (SingleCoinP.«new» mn))))

private abbrev readBodyS : fbody.{g+1} «Σ» :=
  SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β) sp
      (msk_scp SingleCoinA.scopes msk_true,
        (fsp_some (SingleCoinA.read_spec («Σ» := «Σ»)), fbody_trivial)))

private abbrev readBodyT : fbody.{g+1} «Σ» :=
  SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinP.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.read.{g}) (SingleCoinP.read mn))))

private theorem prophecyA_lookup_new_coin_none :
    PartialMap.get? (SMod.fnsems (ProphecyA.Mod («Σ» := «Σ») mn))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) = none := by
  unfold ProphecyA.Mod ProphecyA.fnsems
  have hn : fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
      fname.funid (fn_name SingleCoinHdr.«new».{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.«new», SingleCoinHdr.«new»,
      String.toList_append] at hchars
  have hr : fname.funid (fn_name (Prophecy.resolve.{g} mn)) ≠
      fname.funid (fn_name SingleCoinHdr.«new».{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.resolve, SingleCoinHdr.«new»,
      String.toList_append] at hchars
  have hc : fname.funid (fn_name (Prophecy.close.{g} mn)) ≠
      fname.funid (fn_name SingleCoinHdr.«new».{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.close, SingleCoinHdr.«new»,
      String.toList_append] at hchars
  rw [Iris.Std.lookup_insert_ne hn, Iris.Std.lookup_insert_ne hr,
    Iris.Std.lookup_singleton_ne hc]

private theorem prophecyA_lookup_read_coin_none :
    PartialMap.get? (SMod.fnsems (ProphecyA.Mod («Σ» := «Σ») mn))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) = none := by
  unfold ProphecyA.Mod ProphecyA.fnsems
  have hn : fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
      fname.funid (fn_name SingleCoinHdr.read.{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.«new», SingleCoinHdr.read,
      String.toList_append] at hchars
  have hr : fname.funid (fn_name (Prophecy.resolve.{g} mn)) ≠
      fname.funid (fn_name SingleCoinHdr.read.{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.resolve, SingleCoinHdr.read,
      String.toList_append] at hchars
  have hc : fname.funid (fn_name (Prophecy.close.{g} mn)) ≠
      fname.funid (fn_name SingleCoinHdr.read.{g}) := by
    intro h
    injection h with hfn
    have hchars := congrArg String.toList hfn
    simp [fn_name, fnsig, Prophecy.close, SingleCoinHdr.read,
      String.toList_append] at hchars
  rw [Iris.Std.lookup_insert_ne hn, Iris.Std.lookup_insert_ne hr,
    Iris.Std.lookup_singleton_ne hc]

private theorem MA_lookup_new :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) =
        some (newBodyS (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) sp) := by
  unfold MA SingleCoinA.t
  apply smod_sandbox_lookup_of_fnsems
  change PartialMap.get? (SingleCoinA.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) = _
  unfold SingleCoinA.fnsems
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

private theorem MA_lookup_read :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) =
        some (readBodyS (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) sp) := by
  unfold MA SingleCoinA.t
  apply smod_sandbox_lookup_of_fnsems
  change PartialMap.get? (SingleCoinA.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) = _
  unfold SingleCoinA.fnsems
  rw [Iris.Std.LawfulPartialMap.ofList_cons]
  have hne : fname.funid (fn_name SingleCoinHdr.«new».{g}) ≠
      fname.funid (fn_name SingleCoinHdr.read.{g}) := by
    intro h
    injection h with hfn
    simp [fn_name, fnsig, SingleCoinHdr.«new», SingleCoinHdr.read] at hfn
  rw [Iris.Std.lookup_insert_ne hne, Iris.Std.LawfulPartialMap.ofList_cons,
    Iris.Std.lookup_insert]

private theorem MI_lookup_new :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) =
        some (newBodyT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn) := by
  unfold MI
  rw [sandbox_fnsemmap_lookup, Mod.fnsems_add, lookup_union_with_uwnd]
  let rawP : mod_fnsem.{g+1} «Σ» :=
    SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinP.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.«new».{g}) (SingleCoinP.«new» mn)))
  have hP : PartialMap.get? (Mod.fnsems
      (SingleCoinP.t (Γ := Γ) (α := α) (β := β) (τ := τ) mn))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) = some (some rawP) := by
    rfl
  have hφ : PartialMap.get? (Mod.fnsems
      (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) mn
        (∅ : specmap.{g+1} «Σ»)))
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) = none := by
    unfold ProphecyA.t SMod.to_mod Mod.fnsems
    rw [cStart_lookup_extTreeMap_map,
      prophecyA_lookup_new_coin_none («Σ» := «Σ») mn]
    rfl
  rw [hP, hφ]
  rfl

private theorem MI_lookup_read :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) =
        some (readBodyT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) mn) := by
  unfold MI
  rw [sandbox_fnsemmap_lookup, Mod.fnsems_add, lookup_union_with_uwnd]
  let rawP : mod_fnsem.{g+1} «Σ» :=
    SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ»)
      (SingleCoinP.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ»)
          (fn_type SingleCoinHdr.read.{g}) (SingleCoinP.read mn)))
  have hP : PartialMap.get? (Mod.fnsems
      (SingleCoinP.t (Γ := Γ) (α := α) (β := β) (τ := τ) mn))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) = some (some rawP) := by
    rfl
  have hφ : PartialMap.get? (Mod.fnsems
      (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) mn
        (∅ : specmap.{g+1} «Σ»)))
      (fname.funid (fn_name SingleCoinHdr.read.{g})) = none := by
    unfold ProphecyA.t SMod.to_mod Mod.fnsems
    rw [cStart_lookup_extTreeMap_map,
      prophecyA_lookup_read_coin_none («Σ» := «Σ») mn]
    rfl
  rw [hP, hφ]
  rfl

set_option maxHeartbeats 1200000 in
@[rocq_alias SingleCoinPA.simF_new]
theorem simF_new [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (Ist («Σ» := «Σ») STATE)
      (fname.funid (fn_name SingleCoinHdr.«new».{g})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_weaken EXTS (MA_lookup_new (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) sp)] at Hfs
  cases Hfs
  iexists (newBodyT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) mn)
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact MI_lookup_new (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn
  · unfold newBodyS newBodyT
    _cStart_fun_body
    rename_i arg
    irename: (Ist («Σ» := «Σ») STATE) => IST
    unfold SingleCoinP.«new»
    cNormS
    iapply wsim_take_src_fspec
    iintro %u
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold SingleCoinA.new_spec, fspec_simple, fspec_mk in ASM
    icases ASM with ⟨Hvarg, Hpre⟩
    ipure Hvarg
    ipure Hpre
    have Harg : arg = (((ULift.up () : SingleCoinUnit.{g+1})↑) : Any.t.{g+1}) := by
      exact Hvarg.symm.trans Hpre
    rw [Harg]
    iunfold Ist in IST
    icases IST as (l_s l_t) HIST
    icases HIST with ⟨COINS, Hrest⟩
    icases Hrest with ⟨Hlen, FREE, AUTH, PL⟩
    ipure Hlen
    cStepsS
    cStepsT
    iexists (((l_t↑) : Any.t.{g+1}))
    iframe
    iintro COINS
    cForceS (((ULift.up l_t.length : SingleCoinNat.{g+1})↑) : Any.t.{g+1})
    cStepsT
    iexists (((l_t↑) : Any.t.{g+1}))
    iframe
    iintro COINS
    cForceS (((ULift.up l_t.length : SingleCoinNat.{g+1})↑) : Any.t.{g+1})
    cStepsT
    have hempty : (∅ : specmap.{g+1} «Σ»).1 = ∅ := rfl
    rw [hempty, Iris.Std.lookup_empty]
    cNormT
    let fno := fname.funid (fn_name (Prophecy.«new».{g} mn))
    let prophNewBody : fbody.{g+1} «Σ» :=
      SB.sandbox_body
        (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g+1} «Σ»)
          (ProphecyA.mask («Σ» := «Σ»),
            (fsp_some (ProphecyA.new_spec («Σ» := «Σ»)), fbody_trivial)))
    have HpropNewRaw :
        PartialMap.get?
          (Mod.fnsems
            (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn
              (∅ : specmap.{g+1} «Σ»))) fno =
          some (some
            (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
              (∅ : specmap.{g+1} «Σ»)
              (ProphecyA.mask («Σ» := «Σ»),
                (fsp_some (ProphecyA.new_spec («Σ» := «Σ»)), fbody_trivial)))) := by
      unfold fno ProphecyA.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyA.Mod
        ProphecyA.fnsems
      simp [PartialMap.get?, getElem?_insert]
    have HpropNew :
        PartialMap.get?
          (sandbox_fnsemmap
            (Mod.fnsems
              (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn
                (∅ : specmap.{g+1} «Σ»)))) fno =
          some prophNewBody := by
      unfold prophNewBody
      rw [sandbox_fnsemmap_lookup, HpropNewRaw]
      rfl
    have HdomNew :
        fno ∈ FinMapDom.dom
          (Mod.fnsems
            (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ) («Σ» := «Σ») mn
              (∅ : specmap.{g+1} «Σ»))) := by
      exact cStart_sandbox_lookup_dom_of_some HpropNew
    have HpropNewLinked :
        PartialMap.get?
          (sandbox_fnsemmap (Mod.fnsems
            (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn))) fno =
          some prophNewBody := by
      unfold MI
      rw [cStart_sandbox_lookup_fnsems_r_2
        (SingleCoinP.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
        (ProphecyA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
          (∅ : specmap.{g+1} «Σ»)) fno WFT HdomNew]
      exact HpropNew
    iapply (wsim_inline_tgt
      (f_t := SB.sandbox_body
        (ProphecyA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
            (∅ : specmap.{g+1} «Σ»)
            (fsp_some (ProphecyA.new_spec («Σ» := «Σ»)), fbody_trivial)))
      (FIND := by simpa [prophNewBody, SMod.fnsem_to_mod] using ISim.fnsem_ext_weaken EXTT HpropNewLinked))
    have hFspNorm : COptionNorm
        (fsp_some (fspec_to_rel (ProphecyA.new_spec («Σ» := «Σ»))))
        (some (fspec_to_rel (ProphecyA.new_spec («Σ» := «Σ»)))) := ⟨rfl⟩
    letI : COptionNorm
        (fsp_some (fspec_to_rel (ProphecyA.new_spec («Σ» := «Σ»))))
        (some (fspec_to_rel (ProphecyA.new_spec («Σ» := «Σ»)))) := hFspNorm
    dsimp [prophNewBody, SMod.fnsem_to_mod, SModTr.trans_fnsem,
      SModTr.HoareFun, SModTr.trans, fbody_trivial, SB.sandbox_body]
    rw [hFspNorm.eq]
    cNormT
    cForceT (SingleCoinP.proph_coins l_t.length, coin_proph.{g})
    cForceT (((SingleCoinP.proph_coins l_t.length)↑) : Any.t.{g+1})
    have HfreeAt :
        (fun i : Prophecy.ID.{g} => i.1 = "SingleCoin" ∧ ∃ n : Nat,
          SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧
            n ≥ l_t.length) (SingleCoinP.proph_coins l_t.length) := by
      constructor
      · rfl
      · refine ⟨l_t.length,
          SAny.upcast_downcast (T := SingleCoinNat.{g}) (ULift.up l_t.length), le_rfl⟩
    ihave Hsplit := free_id_split_singleton
      (P := fun i : Prophecy.ID.{g} => i.1 = "SingleCoin" ∧ ∃ n : Nat,
          SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧
            n ≥ l_t.length)
      (i := SingleCoinP.proph_coins l_t.length) HfreeAt $$ FREE
    icases Hsplit with ⟨F1, F2⟩
    cForcesT
    isplitl [F1]
    · unfold ProphecyA.new_spec fspec_simple fspec_mk
      dsimp
      isplitl []
      · ipure_intro
        rfl
      · isplitl []
        · ipure_intro
          rfl
        · iexact F1
    rw [SRed._vis_coreE]
    simp only [SRed._ret, SBRed.vis, SB.msk_default, subevent_core_cris_eq,
      Bool.or_true, Bool.cond_true, SBRed.ret]
    cStepsT
    iintro %vret
    cStepsT
    iintro %ret
    cStepsT
    iintro Hpost
    iunfold ProphecyA.new_spec, fspec_simple, fspec_mk in Hpost
    icases Hpost with ⟨HretEq, Hpost⟩
    isimpl in Hpost
    icases Hpost as (p) Hpost
    icases Hpost with ⟨Hunit, P⟩
    ipure HretEq
    ipure Hunit
    have HretUnit : ret = (((ULift.up () : ULift.{g+1,0} Unit)↑) : Any.t.{g+1}) := by
      exact HretEq.symm.trans Hunit
    rw [HretUnit]
    cStepsT
    simp only [Any.upcast_downcast, unwrapU, SRed._ret, SBRed.ret,
      itreeS.bind_ret_l]
    let bNew : SingleCoinBool.{g+1} := ULift.up p.down
    have HliftNew : liftCoin bNew = p := by
      cases p
      rfl
    ihave Halloc := SingleCoinA.coin_alloc («Σ» := «Σ») l_s bNew $$ AUTH
    imod Halloc with ⟨AUTH, COIN⟩
    cForcesS
    isplitl [COIN]
    · unfold SingleCoinA.new_spec fspec_simple fspec_mk
      dsimp
      isplitl []
      · ipure_intro
        rfl
      · iexists l_t.length
        iexists bNew
        isplitl []
        · ipure_intro
          rfl
        · rw [← Hlen]
          iexact COIN
    cStepsS
    iapply wsim_ret
    iunfold ist_with_eq
    isplitl []
    · ipure_intro
      rfl
    · iunfold Ist
      iexists (l_s ++ [bNew])
      iexists (l_t ++ [none])
      iframe
      isplitl []
      · ipure_intro
        simp [Hlen]
      · isplitl [F2]
        · have HiffFree : ∀ i : Prophecy.ID.{g},
            (fun i : Prophecy.ID.{g} =>
              if i = SingleCoinP.proph_coins l_t.length then False
              else i.1 = "SingleCoin" ∧ ∃ n : Nat,
                SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧
                  n ≥ l_t.length) i ↔
            (fun i : Prophecy.ID.{g} =>
              i.1 = "SingleCoin" ∧ ∃ n : Nat,
                SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧
                  n ≥ (l_t ++ [none]).length) i := by
            intro i
            simpa using (free_id_snoc_pred_iff l_t.length i)
          iapply (free_id_iff («Σ» := «Σ»)
            (fun i : Prophecy.ID.{g} =>
              if i = SingleCoinP.proph_coins l_t.length then False
              else i.1 = "SingleCoin" ∧ ∃ n : Nat,
                SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧
                  n ≥ l_t.length)
            (fun i : Prophecy.ID.{g} =>
              i.1 = "SingleCoin" ∧ ∃ n : Nat,
                SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧
                  n ≥ (l_t ++ [none]).length)
            HiffFree).1
          iexact F2
        · iapply (Iris.BI.BigSepL.bigSepL_snoc (l := l_t)
              (x := (none : Option SingleCoinBool.{g+1})) (Φ :=
              fun i ob => iprop(∃ b : SingleCoinBool.{g+1},
                ∃ ol : List SingleCoinBool.{g},
                  proph («Σ» := «Σ») (SingleCoinP.proph_coins i)
                    (⟨_root_.CRIS.coin_proph.{g}, (liftCoin b, ol)⟩ : ProphInst.{g}) ∗
                  ⌜(l_s ++ [bNew])[i]? = some b ∧
                    (match ob with
                    | some b' => b' = b ∧ ol = [liftCoin b]
                    | none => ol = []) ∧
                    _root_.CRIS.coin_proph.consistent ol (liftCoin b)⌝))).2
          isplitl [PL]
          · iapply (Iris.BI.BigSepL.bigSepL_mono (l := l_t)
              (Φ := fun i ob => iprop(∃ b : SingleCoinBool.{g+1},
                ∃ ol : List SingleCoinBool.{g},
                  proph («Σ» := «Σ») (SingleCoinP.proph_coins i)
                    (⟨_root_.CRIS.coin_proph.{g}, (liftCoin b, ol)⟩ :
                      ProphInst.{g}) ∗
                  ⌜l_s[i]? = some b ∧
                    (match ob with
                    | some b' => b' = b ∧ ol = [liftCoin b]
                    | none => ol = []) ∧
                    _root_.CRIS.coin_proph.consistent ol (liftCoin b)⌝))
              (Ψ := fun i ob => iprop(∃ b : SingleCoinBool.{g+1},
                ∃ ol : List SingleCoinBool.{g},
                  proph («Σ» := «Σ») (SingleCoinP.proph_coins i)
                    (⟨_root_.CRIS.coin_proph.{g}, (liftCoin b, ol)⟩ :
                      ProphInst.{g}) ∗
                  ⌜(l_s ++ [bNew])[i]? = some b ∧
                    (match ob with
                    | some b' => b' = b ∧ ol = [liftCoin b]
                    | none => ol = []) ∧
                    _root_.CRIS.coin_proph.consistent ol (liftCoin b)⌝))
              (by
                intro k ob Hkob
                iintro Hold
                icases Hold as (b) Hold
                icases Hold as (ol) Hold
                icases Hold with ⟨Hproph, HPure⟩
                ipure HPure
                iexists b
                iexists ol
                isplitl [Hproph]
                · iexact Hproph
                · ipure_intro
                  rcases HPure with ⟨Hlookup, Hob, Hcons⟩
                  exact ⟨Iris.Std.List.lookup_app_l_Some (l2 := [bNew]) Hlookup,
                    Hob, Hcons⟩))
            iexact PL
          · iexists bNew
            iexists ([] : List SingleCoinBool.{g})
            isplitl [P]
            · rw [HliftNew]
              iexact P
            · ipure_intro
              constructor
              · rw [← Hlen]
                simp [List.getElem?_append]
              · constructor
                · rfl
                · left
                  rfl

set_option maxHeartbeats 1200000 in
@[rocq_alias SingleCoinPA.simF_read]
theorem simF_read [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (α := α) (β := β)
      contextuality.open
      (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
      (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)
      (Ist («Σ» := «Σ») STATE)
      (fname.funid (fn_name SingleCoinHdr.read.{g})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  rw [ISim.fnsem_ext_weaken EXTS (MA_lookup_read (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) sp)] at Hfs
  cases Hfs
  iexists (readBodyT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) mn)
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact MI_lookup_read (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) mn
  · unfold readBodyS readBodyT
    _cStart_fun_body
    rename_i arg
    irename: (Ist («Σ» := «Σ») STATE) => IST
    unfold SingleCoinP.read
    cNormS
    iapply wsim_take_src_fspec
    iintro %u
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold SingleCoinA.read_spec, fspec_simple, fspec_mk in ASM
    rcases u with ⟨idx, b⟩
    icases ASM with ⟨Hpre, COIN⟩
    ipure Hpre
    isimpl in COIN
    icases COIN with ⟨Hidx, COIN⟩
    ipure Hidx
    have Harg : arg = (((ULift.up idx : SingleCoinNat.{g+1})↑) : Any.t.{g+1}) := by
      exact Hpre.symm.trans Hidx
    rw [Harg]
    iunfold Ist in IST
    icases IST as (l_s l_t) HIST
    icases HIST with ⟨COINS, Hrest⟩
    icases Hrest with ⟨Hlen, FREE, AUTH, PL⟩
    ipure Hlen
    ihave %Hnth := SingleCoinA.coin_both_valid («Σ» := «Σ») l_s idx b $$ AUTH COIN
    cStepsT
    iexists (((l_t↑) : Any.t.{g+1}))
    iframe
    iintro COINS
    cNormT
    have HidxLt : idx < l_s.length := (List.getElem?_eq_some_iff.mp Hnth).1
    have HidxLtT : idx < l_t.length := by
      rw [← Hlen]
      exact HidxLt
    cases hcoin : l_t[idx]? with
    | none =>
        have Hge : l_t.length ≤ idx := List.getElem?_eq_none_iff.mp hcoin
        omega
    | some ob =>
        cases ob with
        | none =>
            ihave Hacc := (BigSepL.bigSepL_lookup_acc hcoin).1 $$ PL
            icases Hacc with ⟨Pentry, PLback⟩
            icases Pentry as (bn) Pentry
            icases Pentry as (oln) Pentry
            icases Pentry with ⟨Pproph, HPure⟩
            ipure HPure
            rcases HPure with ⟨Hlookup, Holn, Hcons⟩
            rw [Hnth] at Hlookup
            injection Hlookup with Hbn
            subst bn
            simp at Holn
            subst oln
            cStepsT
            iintro %bRaw
            cStepsT
            iexists (((l_t↑) : Any.t.{g+1}))
            iframe
            iintro COINS
            cStepsT
            have hempty : (∅ : specmap.{g+1} «Σ»).1 = ∅ := rfl
            rw [hempty, Iris.Std.lookup_empty]
            cNormT
            let fno := fname.funid (fn_name (Prophecy.resolve.{g} mn))
            let prophResolveBody : fbody.{g+1} «Σ» :=
              SB.sandbox_body
                (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
                  (∅ : specmap.{g+1} «Σ»)
                  (ProphecyA.mask («Σ» := «Σ»),
                    (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)), fbody_trivial)))
            have HpropResolveRaw :
                PartialMap.get?
                  (Mod.fnsems
                    (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn (∅ : specmap.{g+1} «Σ»))) fno =
                  some (some
                    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
                      (∅ : specmap.{g+1} «Σ»)
                      (ProphecyA.mask («Σ» := «Σ»),
                        (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)),
                          fbody_trivial)))) := by
              unfold fno ProphecyA.t SMod.to_mod Mod.fnsems SMod.fnsems ProphecyA.Mod
                ProphecyA.fnsems
              have hneNew :
                  fname.funid (fn_name (Prophecy.«new».{g} mn)) ≠
                    fname.funid (fn_name (Prophecy.resolve.{g} mn)) := by
                intro h
                injection h with hfn
                simp [fn_name, fnsig, Prophecy.«new», Prophecy.resolve] at hfn
              simp [PartialMap.get?, getElem?_insert_ne (h := hneNew), getElem?_insert]
            have HpropResolve :
                PartialMap.get?
                  (sandbox_fnsemmap
                    (Mod.fnsems
                      (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                        («Σ» := «Σ») mn (∅ : specmap.{g+1} «Σ»)))) fno =
                  some prophResolveBody := by
              unfold prophResolveBody
              rw [sandbox_fnsemmap_lookup, HpropResolveRaw]
              rfl
            have HdomResolve :
                fno ∈ FinMapDom.dom
                  (Mod.fnsems
                    (ProphecyA.t (Γ := Γ) (α := α) (β := β) (τ := τ)
                      («Σ» := «Σ») mn (∅ : specmap.{g+1} «Σ»))) := by
              exact cStart_sandbox_lookup_dom_of_some HpropResolve
            have HpropResolveLinked :
                PartialMap.get?
                  (sandbox_fnsemmap (Mod.fnsems
                    (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)))
                    fno =
                  some prophResolveBody := by
              unfold MI
              rw [cStart_sandbox_lookup_fnsems_r_2
                (SingleCoinP.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mn)
                (ProphecyA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) mn (∅ : specmap.{g+1} «Σ»)) fno WFT HdomResolve]
              exact HpropResolve
            iapply (wsim_inline_tgt
              (f_t := SB.sandbox_body
                (ProphecyA.mask («Σ» := «Σ»),
                  SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
                    (∅ : specmap.{g+1} «Σ»)
                    (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)),
                      fbody_trivial)))
              (FIND := by
                simpa [prophResolveBody, SMod.fnsem_to_mod] using ISim.fnsem_ext_weaken EXTT HpropResolveLinked))
            have hFspNorm : COptionNorm
                (fsp_some (fspec_to_rel (ProphecyA.resolve_spec («Σ» := «Σ»))))
                (some (fspec_to_rel (ProphecyA.resolve_spec («Σ» := «Σ»)))) := ⟨rfl⟩
            letI : COptionNorm
                (fsp_some (fspec_to_rel (ProphecyA.resolve_spec («Σ» := «Σ»))))
                (some (fspec_to_rel (ProphecyA.resolve_spec («Σ» := «Σ»)))) := hFspNorm
            dsimp [prophResolveBody, SMod.fnsem_to_mod, SModTr.trans_fnsem,
              SModTr.HoareFun, SModTr.trans, fbody_trivial, SB.sandbox_body]
            rw [hFspNorm.eq]
            cNormT
            let bChosen : SingleCoinBool.{g+1} := ULift.up bRaw.down
            let obs : SingleCoinBool.{g} := liftCoin bChosen
            cForceT (SingleCoinP.proph_coins idx,
              ⟨coin_proph.{g}, (liftCoin b, ([] : List SingleCoinBool.{g}), obs)⟩)
            cForceT ((((SingleCoinP.proph_coins idx, (obs↑↑)) :
              Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1})
            cForcesT
            isplitl [Pproph]
            · unfold ProphecyA.resolve_spec fspec_simple fspec_mk
              dsimp
              isplitl []
              · ipure_intro
                rfl
              · isplitl []
                · ipure_intro
                  rfl
                · iexact Pproph
            rw [SRed._vis_coreE]
            simp only [SRed._ret, SBRed.vis, SB.msk_default, subevent_core_cris_eq,
              Bool.or_true, Bool.cond_true, SBRed.ret]
            cStepsT
            iintro %vret
            cStepsT
            iintro %ret
            cStepsT
            iintro Hpost
            iunfold ProphecyA.resolve_spec, fspec_simple, fspec_mk in Hpost
            icases Hpost with ⟨HretEq, Hpost⟩
            isimpl in Hpost
            icases Hpost with ⟨Hpure, Pproph⟩
            ipure HretEq
            ipure Hpure
            rcases Hpure with ⟨Hret, Hconsistent⟩
            have HretUnit :
                ret = (((ULift.up () : ULift.{g+1,0} Unit)↑) : Any.t.{g+1}) := by
              exact HretEq.symm.trans Hret
            rw [HretUnit]
            cStepsT
            simp only [Any.upcast_downcast, unwrapU, SRed._ret, SBRed.ret,
              itreeS.bind_ret_l]
            have HobsEq : obs = liftCoin b := by
              exact coin_proph_singleton_consistent_eq Hconsistent
            ieval (rewrite [HobsEq]) in Pproph
            have HbRaw : (ULift.up bRaw.down : SingleCoinBool.{g+1}) = b := by
              have HbChosen : bChosen = b := liftCoin_inj bChosen b HobsEq
              simpa [bChosen] using HbChosen
            let lUpd : List (Option SingleCoinBool.{g+1}) := l_t.set idx (some b)
            have HupdEq :
                List.take idx l_t ++ [some b] ++ List.drop (idx + 1) l_t = lUpd := by
              unfold lUpd
              simpa using list_take_cons_drop_eq_set l_t idx (some b) HidxLtT
            rw [HbRaw]
            erw [SRed._core]
            rw [SBRed.bind]
            cForceS ((b↑) : Any.t.{g+1})
            cForceS ((b↑) : Any.t.{g+1})
            cNormS
            iapply wsim_guarantee_src
            isplitl [COIN]
            · iunfold SingleCoinA.read_spec, fspec_simple, fspec_mk
              isimpl
              iframe
              ipure_intro
              constructor <;> rfl
            · cStep
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                rfl
              · ieval (rewrite [HupdEq]) in COINS
                iunfold Ist
                iexists l_s
                iexists lUpd
                iframe
                isplitl []
                · ipure_intro
                  simpa [lUpd, List.length_set] using Hlen
                · isplitl [FREE]
                  · have HiffFree : ∀ i : Prophecy.ID.{g},
                        (i.1 = "SingleCoin" ∧ ∃ n : Nat,
                          SAny.downcast (T := SingleCoinNat.{g}) i.2 =
                              some (ULift.up n) ∧
                            n ≥ l_t.length) ↔
                        (i.1 = "SingleCoin" ∧ ∃ n : Nat,
                          SAny.downcast (T := SingleCoinNat.{g}) i.2 =
                              some (ULift.up n) ∧
                            n ≥ lUpd.length) := by
                      intro i
                      constructor
                      · intro h
                        rcases h with ⟨hname, n, hdown, hge⟩
                        refine ⟨hname, n, hdown, ?_⟩
                        simpa [lUpd, List.length_set] using hge
                      · intro h
                        rcases h with ⟨hname, n, hdown, hge⟩
                        refine ⟨hname, n, hdown, ?_⟩
                        simpa [lUpd, List.length_set] using hge
                    iapply (free_id_iff («Σ» := «Σ») _ _ HiffFree).1
                    iexact FREE
                  · ihave PentryNew : (∃ b' : SingleCoinBool.{g+1},
                        ∃ ol : List SingleCoinBool.{g},
                          proph (SingleCoinP.proph_coins idx)
                            (⟨coin_proph.{g}, (liftCoin b', ol)⟩ : ProphInst.{g}) ∗
                          ⌜l_s[idx]? = some b' ∧
                            (match (some b : Option SingleCoinBool.{g+1}) with
                            | some b'' => b'' = b' ∧ ol = [liftCoin b']
                            | none => ol = []) ∧
                            coin_proph.consistent ol (liftCoin b')⌝) $$ [Pproph]
                    · iexists b
                      iexists [liftCoin b]
                      isplitl [Pproph]
                      · iexact Pproph
                      · ipure_intro
                        exact ⟨Hnth, ⟨rfl, rfl⟩, Or.inr ⟨[], rfl⟩⟩
                    iunfold lUpd
                    iapply PLback
                    iexact PentryNew
        | some bT =>
            ihave Hacc := (BigSepL.bigSepL_lookup_acc hcoin).1 $$ PL
            icases Hacc with ⟨Pentry, PLback⟩
            icases Pentry as (bn) Pentry
            icases Pentry as (oln) Pentry
            icases Pentry with ⟨Pproph, HPure⟩
            ipure HPure
            rcases HPure with ⟨Hlookup, Hmatch, Hcons⟩
            rw [Hnth] at Hlookup
            injection Hlookup with Hbn
            subst bn
            rcases Hmatch with ⟨HbT, Holn⟩
            subst bT
            have HsetSame : l_t.set idx (some b) = l_t := by
              exact list_set_eq_self_of_getElem?_eq_some l_t idx (some b) hcoin
            ihave PentryNew : (∃ b' : SingleCoinBool.{g+1},
                ∃ ol : List SingleCoinBool.{g},
                  proph (SingleCoinP.proph_coins idx)
                    (⟨coin_proph.{g}, (liftCoin b', ol)⟩ : ProphInst.{g}) ∗
                  ⌜l_s[idx]? = some b' ∧
                    (match (some b : Option SingleCoinBool.{g+1}) with
                    | some b'' => b'' = b' ∧ ol = [liftCoin b']
                    | none => ol = []) ∧
                    coin_proph.consistent ol (liftCoin b')⌝) $$ [Pproph]
            · iexists b
              iexists oln
              isplitl [Pproph]
              · iexact Pproph
              · ipure_intro
                exact ⟨Hnth, ⟨rfl, Holn⟩, Hcons⟩
            ihave PLfull : ([∗list] k ↦ z ∈ l_t.set idx (some b),
                iprop(∃ b' : SingleCoinBool.{g+1}, ∃ ol : List SingleCoinBool.{g},
                  proph (SingleCoinP.proph_coins k)
                    (⟨coin_proph.{g}, (liftCoin b', ol)⟩ : ProphInst.{g}) ∗
                  ⌜l_s[k]? = some b' ∧
                    (match z with
                    | some b'' => b'' = b' ∧ ol = [liftCoin b']
                    | none => ol = []) ∧
                    coin_proph.consistent ol (liftCoin b')⌝)) $$ [PLback PentryNew]
            · iapply PLback
              iexact PentryNew
            ieval (rewrite [HsetSame]) in PLfull
            cForceS ((b↑) : Any.t.{g+1})
            cForceS ((b↑) : Any.t.{g+1})
            cNormS
            iapply wsim_guarantee_src
            isplitl [COIN]
            · iunfold SingleCoinA.read_spec, fspec_simple, fspec_mk
              isimpl
              iframe
              ipure_intro
              constructor <;> rfl
            · cStep
              iunfold ist_with_eq
              isplitl []
              · ipure_intro
                rfl
              · iunfold Ist
                iexists l_s
                iexists l_t
                iframe
                ipure_intro
                exact Hlen

@[rocq_alias SingleCoinPA.sim]
theorem sim :
    SingleCoinA.init_cond («Σ» := «Σ») ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (α := α) (β := β) contextuality.open
        (MA (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) sp)
        (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn) := by
  iintro INIT
  iunfold ISim.t
  iintro %STATE
  iexists (Ist («Σ» := «Σ») STATE)
  isplitl [INIT]
  · iunfold ISim.init_ist
    iintro %Hwf
    isplitl []
    · ipure_intro
      simp [MA, MI, SingleCoinA.t, SingleCoinP.t, ProphecyA.t,
        SMod.to_mod, Mod.scopes, SMod.scopes, Mod.add, SingleCoinA.Mod,
        SingleCoinP.Mod, ProphecyA.Mod, SingleCoinA.scopes,
        SingleCoinP.scopes, ProphecyA.scopes]
    · iintro SRC TGT
      ihave ⟨%ov, ⟨%Hcoins, ⟨COINS, _⟩⟩⟩ :=
        state_init_tgt_acc _ _ SingleCoinP.v_coins (by
          simp [MI, SingleCoinP.t, ProphecyA.t, SMod.to_mod, Mod.scopes,
            SMod.scopes, Mod.add, SingleCoinP.Mod, ProphecyA.Mod,
            SingleCoinP.scopes, ProphecyA.scopes, SingleCoinP.v_coins, sf]
          rw [← Iris.Std.LawfulSet.mem_ofList]
          exact (Iris.Std.merge_sort_Permutation Iris.Std.String.le
            ["SingleCoin"]).mem_iff.mpr (by simp)) $$ TGT
      simp [MI, SingleCoinP.t, ProphecyA.t, SMod.to_mod, Mod.initial_st,
        SMod.initial_st, Mod.add, SingleCoinP.Mod, ProphecyA.Mod,
        SingleCoinP.initial_st, SingleCoinP.v_coins,
        Iris.Std.lookup_singleton, Iris.Std.lookup_empty] at Hcoins
      subst ov
      iunfold state_cell_tgt in COINS
      iunfold SingleCoinA.init_cond in INIT
      icases INIT with ⟨AUTH, FREE⟩
      iunfold Ist
      iexists ([] : List SingleCoinBool.{g+1})
      iexists ([] : List (Option SingleCoinBool.{g+1}))
      isplitl [COINS]
      · iexact COINS
      iframe
      isplitl []
      · ipure_intro
        rfl
      · isimpl
        iemp_intro
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · intro k v Hlookup
        simp [MA, SingleCoinA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          SingleCoinA.Mod, SingleCoinA.fnsems,
          cStart_lookup_extTreeMap_map] at Hlookup
        rcases Hlookup with ⟨a, hget, hv⟩
        subst v
        cases a with
        | none =>
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») k =
              some none at hget
            rw [Iris.Std.lookup_empty] at hget
            cases hget
        | some _ =>
            simp
      · intro fn Hfn
        rw [Iris.Std.elem_of_dom] at Hfn ⊢
        simp [MA, SingleCoinA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          SingleCoinA.Mod, SingleCoinA.fnsems,
          cStart_lookup_extTreeMap_map] at Hfn
        by_cases hnew : fname.funid (fn_name SingleCoinHdr.«new».{g}) = fn
        · rw [← hnew]
          change (PartialMap.get? (Mod.fnsems
            (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn))
              (fname.funid (fn_name SingleCoinHdr.«new».{g}))).isSome = true
          exact cStart_sandbox_lookup_dom_of_some
            (MI_lookup_new (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) mn)
        · rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert_ne hnew] at Hfn
          by_cases hread : fname.funid (fn_name SingleCoinHdr.read.{g}) = fn
          · rw [← hread]
            change (PartialMap.get? (Mod.fnsems
              (MI (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn))
                (fname.funid (fn_name SingleCoinHdr.read.{g}))).isSome = true
            exact cStart_sandbox_lookup_dom_of_some
              (MI_lookup_read (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) mn)
          · rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_ne hread] at Hfn
            change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn).isSome =
              true at Hfn
            rw [Iris.Std.lookup_empty] at Hfn
            cases Hfn
    · iintro %fn %Hfn
      rw [Iris.Std.elem_of_dom] at Hfn
      simp [MA, SingleCoinA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
        SingleCoinA.Mod, SingleCoinA.fnsems,
        cStart_lookup_extTreeMap_map] at Hfn
      by_cases hnew : fname.funid (fn_name SingleCoinHdr.«new».{g}) = fn
      · rw [← hnew]
        exact simF_new (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (mn := mn) (sp := sp)
      · rw [Iris.Std.LawfulPartialMap.ofList_cons,
          Iris.Std.lookup_insert_ne hnew] at Hfn
        by_cases hread : fname.funid (fn_name SingleCoinHdr.read.{g}) = fn
        · rw [← hread]
          exact simF_read (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (mn := mn) (sp := sp)
        · rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert_ne hread] at Hfn
          change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fn).isSome =
            true at Hfn
          rw [Iris.Std.lookup_empty] at Hfn
          cases Hfn

end SingleCoinPA

end

end CRIS
