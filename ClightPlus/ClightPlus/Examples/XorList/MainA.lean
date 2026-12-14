/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.ClightPlusMemRA
public import ClightPlus.Mem.ClightPlusMemA
public import ClightPlus.ProofMode.CProofMode
public import ClightPlus.Examples.XorList.XorHeader
public import ClightPlus.Examples.XorList.MainHeader
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract xor-list main module

Lean port of `examples/xorlist/MainA.v`.
-/

namespace ClightPlus.XorList.MainA

open CRIS itreeS
open Iris BI Iris.Std
open Ctypes
open scoped itreeS.ITreeNotations

set_option linter.style.nameCheck false

noncomputable section

section SMOD

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]
variable [_crisG : crisG Γ «Σ» α β τ]
variable [_clightmemG : clightmemGS «Σ»]

@[rocq_alias MainA.scopes]
def scopes : List String := []

@[rocq_alias MainA.main_body]
def main_body : List val → itree (crisE.{0} «Σ») val :=
  fun _ => Ret (E := crisE.{0} «Σ») (Vint (Int.repr 21))

@[rocq_alias MainA.main_spec]
def main_spec : fspec.{0} «Σ» :=
  fspec_simple (X := Unit) (fun () =>
    (fun varg : Any.t.{0} =>
      iprop(⌜varg = ((([] : List val)↑) : Any.t.{0})⌝ ∗
        (Vnullptr ≃[m_null] Vnullptr)),
     fun vret : Any.t.{0} =>
      iprop(⌜∃ i : int, vret = (((Vint i : val)↑) : Any.t.{0})⌝)))

@[rocq_alias MainA.fnsems]
def fnsems : fnsemmap.{0} «Σ» :=
  PartialMap.singleton (fname.funid MainName.main.1)
    (some (msk_scp scopes msk_true,
      (fsp_some (main_spec («Σ» := «Σ»)),
        cfunU (E := crisE.{0} «Σ») MainName.main
          (main_body («Σ» := «Σ»)))))

@[rocq_alias MainA.Mod]
def Mod : SMod.t.{0} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ»)
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems («Σ» := «Σ»)) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some kb =>
              simp [hlookup] at hx
              subst x
              unfold fnsems at hlookup
              rw [Iris.Std.lookup_singleton_Some] at hlookup
              rcases hlookup with ⟨_, hkb⟩
              injection hkb with hkb'
              subst kb
              constructor
              · intro k v hmask
                simp [msk_scp] at hmask
                exact of_decide_eq_true hmask
              · intro k hmask
                simp [msk_scp] at hmask
                exact of_decide_eq_true hmask
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{0}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias MainA.t]
def t (sp : specmap.{0} «Σ») : CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (Mod («Σ» := «Σ»))

end SMOD

end

end ClightPlus.XorList.MainA
