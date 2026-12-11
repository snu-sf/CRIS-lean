/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.SingleCoin.SingleCoinHeader
public import CRIS.Library.Prophecy.ProphecyRA
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public import CRIS.IrisCompat.Algebra.QpFrac
public import CRIS.IrisCompat.Algebra.Lib.GMapView
public import CRIS.IrisCompat.Std.FinMaps
public import CRIS.IrisCompat.Std.ListBasics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract single-coin module and resource algebra

Lean port of `sequential/single_coin/SingleCoinA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac Agree
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

@[rocq_alias CoinRA]
abbrev CoinRA.{g} : Type (g+2) :=
  ULift.{g+2,g+1} (GMapView.GMapViewUR Qp Nat (Agree SingleCoinBool.{g+1}))

@[rocq_alias coinGpreS]
class coinGpreS.{g} («Σ» : GRA.{g+2}) where
  coin_inG : inG CoinRA.{g} «Σ»

attribute [reducible, instance] coinGpreS.coin_inG

@[rocq_alias coinGS]
class coinGS.{g} («Σ» : GRA.{g+2}) extends coinGpreS «Σ» where
  coin_name : GName

@[reducible, rocq_alias coinΓ]
noncomputable def coinΓ.{g} : HRA.{g+2} where
  len := 1
  lookup _ := ⟨CoinRA.{g}, inferInstance⟩

@[reducible]
noncomputable def «coinΣ».{g} : GRA.{g+2} where
  len := 1
  lookup _ := ⟨CoinRA.{g}, inferInstance⟩

@[rocq_alias subG_coinGpreS]
instance subG_coinGpreS.{g} («Σ» : GRA.{g+2}) [subG «coinΣ».{g} «Σ»] :
    coinGpreS «Σ» where
  coin_inG := inG_ofSubGIndex («Σ₁» := «coinΣ».{g}) («Σ₂» := «Σ») 0

@[reducible]
noncomputable def subG_coinGpreSH.{g} (Γ : HRA.{g+2}) («Σ» : GRA.{g+2})
    [subHG Γ «Σ»] [subG (coinΓ.{g}).toGRA Γ.toGRA] : coinGpreS «Σ» where
  coin_inG :=
    let _ : inG CoinRA.{g} Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := (coinΓ.{g}).toGRA) («Σ₂» := Γ.toGRA) 0
    in_subG_general Γ «Σ»

namespace SingleCoinA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [coinGS «Σ»] [prophGS «Σ»]

def coin_auth_map (l : List SingleCoinBool.{g+1}) :
    GMap Nat (Agree SingleCoinBool.{g+1}) :=
  FinMap.list_to_map (Iris.Std.List.imap (fun i b => (i, Agree.toAgree b)) l)

private theorem list_to_map_snoc_fresh_gmap
    {V : Type u} (l : List (Nat × V)) (k : Nat) (v : V)
    (hfresh : ∀ x, (k, x) ∉ l) :
    (FinMap.list_to_map (l ++ [(k, v)]) : GMap Nat V) =
      PartialMap.insert (FinMap.list_to_map l : GMap Nat V) k v := by
  induction l with
  | nil =>
      simp only [List.nil_append]
      rw [Iris.Std.list_to_map_cons]
  | cons h t ih =>
      rcases h with ⟨i, x⟩
      have hne : i ≠ k := by
        intro hEq
        exact hfresh x (by simp [hEq])
      rw [List.cons_append]
      rw [Iris.Std.list_to_map_cons]
      rw [Iris.Std.list_to_map_cons]
      rw [ih (by
        intro y hy
        exact hfresh y (by simp [hy]))]
      apply Std.ExtTreeMap.ext_getElem?_iff.mpr
      exact Iris.Std.insert_commute (M := GMap Nat) (K := Nat) (V := V)
        (m := FinMap.list_to_map t) (i := k) (j := i) (x := v) (y := x)
        (by
          intro h
          exact hne h.symm)

private theorem coin_auth_map_snoc (l : List SingleCoinBool.{g+1})
    (b : SingleCoinBool.{g+1}) :
    coin_auth_map (l ++ [b]) =
      PartialMap.insert (coin_auth_map l) l.length (Agree.toAgree b) := by
  unfold coin_auth_map
  simp [Iris.Std.List.imap]
  apply list_to_map_snoc_fresh_gmap
  intro b' hmem
  simp [List.mem_mapIdx] at hmem

private theorem coin_auth_map_fresh (l : List SingleCoinBool.{g+1}) :
    PartialMap.get? (coin_auth_map l) l.length = none := by
  by_contra hnone
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists.mp hnone
  have hmem :
      (l.length, v) ∈ Iris.Std.List.imap (fun i b => (i, Agree.toAgree b)) l := by
    unfold coin_auth_map at hv
    exact Iris.Std.elem_of_list_to_map_1 (M := GMap Nat) hv.symm
  simp [Iris.Std.List.imap, List.mem_mapIdx] at hmem

@[rocq_alias SingleCoinA.coin_auth_r]
def coin_auth_r (l : List SingleCoinBool.{g+1}) : CoinRA.{g} :=
  ULift.up (GMapView.auth (F := Qp) (DFrac.own (1 : Qp)) (coin_auth_map l))

@[rocq_alias SingleCoinA.coin_auth]
def coin_auth (l : List SingleCoinBool.{g+1}) : iProp «Σ» :=
  let _ : inG CoinRA.{g} «Σ» := coinGS.tocoinGpreS.coin_inG
  own (coinGS.coin_name «Σ») (coin_auth_r l)

@[rocq_alias SingleCoinA.coin_r]
def coin_r (n : Nat) (b : SingleCoinBool.{g+1}) : CoinRA.{g} :=
  ULift.up (GMapView.frag (F := Qp) n (DFrac.own (1 : Qp)) (Agree.toAgree b))

@[rocq_alias SingleCoinA.coin]
def coin (n : Nat) (b : SingleCoinBool.{g+1}) : iProp «Σ» :=
  let _ : inG CoinRA.{g} «Σ» := coinGS.tocoinGpreS.coin_inG
  own (coinGS.coin_name «Σ») (coin_r n b)

@[rocq_alias SingleCoinA.coin_alloc]
theorem coin_alloc (l : List SingleCoinBool.{g+1}) (b : SingleCoinBool.{g+1}) :
    ⊢@{iProp «Σ»} iprop(coin_auth («Σ» := «Σ») l ==∗
      coin_auth («Σ» := «Σ») (l ++ [b]) ∗ coin («Σ» := «Σ») l.length b) := by
  iintro A
  unfold coin_auth coin
  let γ := coinGS.coin_name «Σ»
  have hupd := own_update («Σ» := «Σ») γ
    (ulift_update.{g+1,g+2} (GMapView.alloc
      (m := coin_auth_map l)
      (k := l.length) (dq := DFrac.own (1 : Qp)) (v := Agree.toAgree b)
      (coin_auth_map_fresh l) Discrete.DFrac.valid_own_one Iris.Agree.toAgree_valid))
  rw [← coin_auth_map_snoc l b] at hupd
  change own γ (coin_auth_r l) ⊢
    iprop(|==> own γ (coin_auth_r (l ++ [b]) • coin_r l.length b)) at hupd
  rw [own_op] at hupd
  iapply hupd
  iexact A

@[rocq_alias SingleCoinA.coin_both_valid]
theorem coin_both_valid (l : List SingleCoinBool.{g+1}) (n : Nat)
    (b : SingleCoinBool.{g+1}) :
    ⊢@{iProp «Σ»} iprop(coin_auth («Σ» := «Σ») l -∗ coin («Σ» := «Σ») n b -∗
      ⌜l[n]? = some b⌝) := by
  iintro A C
  iunfold coin_auth in A
  iunfold coin in C
  let γ := coinGS.coin_name «Σ»
  have valid_result :
      iprop(⌜✓ (coin_auth_r l • coin_r n b)⌝ : iProp «Σ») ⊢
        ⌜l[n]? = some b⌝ := by
    apply pure_mono
    intro WF
    unfold coin_auth_r coin_r at WF
    obtain ⟨v', _hdp, _hdq, hlookup, _hv', hincl⟩ :=
      GMapView.both_dfrac_valid_discrete_total
        (DFrac.own (1 : Qp)) (coin_auth_map l) n (DFrac.own (1 : Qp))
        (Agree.toAgree b) WF
    have hmem :
        (n, v') ∈ Iris.Std.List.imap (fun i b => (i, Agree.toAgree b)) l := by
      exact Iris.Std.elem_of_list_to_map_1 (M := GMap Nat) hlookup
    simp [Iris.Std.List.imap, List.mem_mapIdx] at hmem
    rcases hmem with ⟨hlt, hv'⟩
    have hb : b = l[n] := Agree.toAgree_included_L (by simpa [← hv'] using hincl)
    simpa [hb] using (List.getElem?_eq_getElem hlt)
  iapply (BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») γ (coin_auth_r l) (coin_r n b)) valid_result)
  isplitl [A]
  · iexact A
  · iexact C

@[rocq_alias SingleCoinA.new_spec]
def new_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := SingleCoinUnit.{g+1}) (fun _ =>
    ((fun varg => iprop(⌜varg = (((ULift.up () : SingleCoinUnit.{g+1})↑) :
        Any.t.{g+1})⌝)),
     (fun vret => iprop(∃ n : Nat, ∃ b : SingleCoinBool.{g+1},
        ⌜vret = (((ULift.up n : SingleCoinNat.{g+1})↑) : Any.t.{g+1})⌝ ∗
        coin («Σ» := «Σ») n b))))

@[rocq_alias SingleCoinA.read_spec]
def read_spec : fspec.{g+1} «Σ» :=
  fspec_simple (X := Nat × SingleCoinBool.{g+1}) (fun x =>
    let n := x.1
    let b := x.2
    ((fun varg => iprop(⌜varg = (((ULift.up n : SingleCoinNat.{g+1})↑) :
        Any.t.{g+1})⌝ ∗ coin («Σ» := «Σ») n b)),
     (fun vret => iprop(⌜vret = ((b↑) : Any.t.{g+1})⌝ ∗
        coin («Σ» := «Σ») n b))))

@[rocq_alias SingleCoinA.scopes]
def scopes : List String := []

@[rocq_alias SingleCoinA.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name SingleCoinHdr.«new».{g}),
        some (msk_scp scopes msk_true,
          (fsp_some (new_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid (fn_name SingleCoinHdr.read.{g}),
        some (msk_scp scopes msk_true,
          (fsp_some (read_spec («Σ» := «Σ»)), fbody_trivial)))]

private theorem fnsems_lookup_mask {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems («Σ» := «Σ»)) fno = some (some x) →
      x.1 = msk_scp scopes msk_true := by
  intro hx
  unfold fnsems at hx
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

@[rocq_alias SingleCoinA.Mod]
def Mod : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ»)
    initial_st := ∅
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems («Σ» := «Σ»)) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (fno := fno) (x := y) hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                exfalso
                have hfalse : bool_decide False = true := by
                  simpa [scopes, msk_scp, subevent_pg_cris_eq] using hmaskEvent
                exact of_decide_eq_true hfalse
              · intro k hmaskEvent
                exfalso
                have hfalse : bool_decide False = true := by
                  simpa [scopes, msk_scp, subevent_pg_cris_eq] using hmaskEvent
                exact of_decide_eq_true hfalse
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias SingleCoinA.init_cond]
def init_cond : iProp «Σ» :=
  iprop(coin_auth («Σ» := «Σ») [] ∗
    free_id («Σ» := «Σ») (fun i : Prophecy.ID.{g} =>
      i.1 = "SingleCoin" ∧ ∃ n : Nat,
        SAny.downcast (T := SingleCoinNat.{g}) i.2 = some (ULift.up n) ∧ n ≥ 0))

@[rocq_alias SingleCoinA.t]
def t (sp : specmap.{g+1} «Σ») : _root_.CRIS.Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (Mod («Σ» := «Σ»))

end SingleCoinA

end

end CRIS
