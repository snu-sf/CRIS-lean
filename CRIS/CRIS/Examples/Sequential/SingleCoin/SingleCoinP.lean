/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.SingleCoin.SingleCoinHeader
public import CRIS.Library.Prophecy.ProphecyHeader
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Prophecy-instrumented single-coin module

Lean port of `sequential/single_coin/SingleCoinP.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace SingleCoinP

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

variable (mn : String)

@[rocq_alias SingleCoinP.scopes]
def scopes : List String := ["SingleCoin"]

@[rocq_alias SingleCoinP.v_coins]
def v_coins : key := "SingleCoin" ↯ "coins"

@[rocq_alias SingleCoinP.proph_coins]
def proph_coins (n : Nat) : Prophecy.ID.{g} :=
  ("SingleCoin",
    (SAny.upcast (T := SingleCoinNat.{g}) (ULift.up n) : SAny.t.{g}))

@[rocq_alias SingleCoinP.new]
def «new» (_ : SingleCoinUnit.{g+1}) :
    itree (crisE.{g+1} «Σ») SingleCoinNat.{g+1} := do
  let cs ← cgetU (E := crisE.{g+1} «Σ»)
    (T := List (Option SingleCoinBool.{g+1})) v_coins
  cput (E := crisE.{g+1} «Σ») (T := List (Option SingleCoinBool.{g+1}))
    v_coins (cs ++ [none]) ;;;
  ccallU (E := crisE.{g+1} «Σ») (Prophecy.«new».{g} mn)
    (proph_coins cs.length) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := SingleCoinNat.{g+1}) (ULift.up cs.length)

@[rocq_alias SingleCoinP.read]
def read (idx : SingleCoinNat.{g+1}) :
    itree (crisE.{g+1} «Σ») SingleCoinBool.{g+1} := do
  let cs ← cgetU (E := crisE.{g+1} «Σ»)
    (T := List (Option SingleCoinBool.{g+1})) v_coins
  match cs[idx.down]? with
  | some (some b) =>
      Ret (E := crisE.{g+1} «Σ») (R := SingleCoinBool.{g+1}) b
  | some none =>
      bRaw <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
      let b : SingleCoinBool.{g+1} := ULift.up bRaw.down
      cput (E := crisE.{g+1} «Σ») (T := List (Option SingleCoinBool.{g+1}))
        v_coins (cs.take idx.down ++ [some b] ++ cs.drop (idx.down + 1)) ;;;
      ccallU (E := crisE.{g+1} «Σ») (Prophecy.resolve.{g} mn)
        (proph_coins idx.down,
          (SAny.upcast (T := SingleCoinBool.{g}) (ULift.up b.down) : SAny.t.{g})) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := SingleCoinBool.{g+1}) b
  | none =>
      triggerUB (E := crisE.{g+1} «Σ») (A := SingleCoinBool.{g+1})

@[rocq_alias SingleCoinP.mask]
def mask : emask.{g+1} «Σ» :=
  msk_real (msk_scp scopes msk_true)

@[rocq_alias SingleCoinP.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name SingleCoinHdr.«new».{g}),
        some (mask («Σ» := «Σ»),
          (none,
            cfunU (E := crisE.{g+1} «Σ») (fn_type SingleCoinHdr.«new».{g})
              («new» mn)))),
     (fname.funid (fn_name SingleCoinHdr.read.{g}),
        some (mask («Σ» := «Σ»),
          (none,
            cfunU (E := crisE.{g+1} «Σ») (fn_type SingleCoinHdr.read.{g})
              (read mn))))]

private theorem fnsems_lookup_mask {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems («Σ» := «Σ») mn) fno =
      some (some x) →
      x.1 = mask («Σ» := «Σ») := by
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

@[rocq_alias SingleCoinP.initial_st]
def initial_st : initMap.{g+1} :=
  PartialMap.singleton v_coins
    (some ((([] : List (Option SingleCoinBool.{g+1}))↑) : Any.t.{g+1}))

@[rocq_alias SingleCoinP.Mod]
def Mod : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ») mn
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          (fnsems («Σ» := «Σ») mn) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask («Σ» := «Σ») mn
                (fno := fno) (x := y) hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [mask, scopes, msk_real, msk_scp, subevent_pg_cris_eq] at hmaskEvent
                simp [scopes, of_decide_eq_true hmaskEvent]
              · intro k hmaskEvent
                simp [mask, scopes, msk_real, msk_scp, subevent_pg_cris_eq] at hmaskEvent
                simp [scopes, of_decide_eq_true hmaskEvent]
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? initial_st k).isSome = true at hk
      unfold initial_st at hk
      cases hlookup : PartialMap.get?
          (PartialMap.singleton v_coins
            (some ((([] : List (Option SingleCoinBool.{g+1}))↑) : Any.t.{g+1})) :
            initMap.{g+1}) k with
      | none => simp [hlookup] at hk
      | some v =>
          rw [Iris.Std.lookup_singleton_Some] at hlookup
          rcases hlookup with ⟨hkEq, _⟩
          subst k
          simp [v_coins, scopes, sf]
    nodup_init := by
      intro _ k v hv
      unfold initial_st at hv
      rw [Iris.Std.lookup_singleton_Some] at hv
      rcases hv with ⟨_, hv⟩
      subst v
      rfl }

@[rocq_alias SingleCoinP.t]
def t : _root_.CRIS.Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅
    (Mod («Σ» := «Σ») mn)

end SingleCoinP

end

end CRIS
