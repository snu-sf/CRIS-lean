/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Cannon.CannonA
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete cannon main module

Lean port of `sequential/cannon/CannonMainI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace MainI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [cannonGS «Σ»]

@[rocq_alias MainI.scopes]
def scopes : List String := ["Main"]

@[rocq_alias MainI.main_repeat]
def main_repeat : Nat → itree (crisE.{g+1} «Σ») ImpUnit.{g+1}
  | 0 =>
      Ret (E := crisE.{g+1} «Σ») (R := ImpUnit.{g+1}) (ULift.up ())
  | n + 1 =>
      r <- ccallU (E := crisE.{g+1} «Σ») CannonHdr.fire.{g}
        ([] : List val.{g+1}) ;;
      trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        ImpUnit.{g+2}
        (coreE.IO (O := List Z.{g+2}) (I := ImpUnit.{g+2}) "print"
          [ULift.up r.down]) ;;;
      main_repeat n

@[rocq_alias MainI.main]
def main (num_fire : Nat) : Any.t.{g+1} → itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  fun _ =>
    main_repeat num_fire ;;;
    Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
      (((ULift.up () : ImpUnit.{g+1}) : ImpUnit.{g+1})↑)

@[rocq_alias MainI.fnsems]
def fnsems (num_fire : Nat) : fnsemmap.{g+1} «Σ» :=
  PartialMap.singleton fname.entry
    (some (msk_scp scopes msk_true, (none, main num_fire)))

@[rocq_alias MainI.smod]
def smod (num_fire : Nat) : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ») num_fire
    initial_st := ∅
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      unfold fnsems at hx
      cases hlookup : PartialMap.get?
          (PartialMap.singleton fname.entry
            (some (msk_scp scopes msk_true, (none, main num_fire))) :
              fnsemmap.{g+1} «Σ») fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some kb =>
              simp [hlookup] at hx
              subst x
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
      change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias MainI.t]
def t (num_fire : Nat) : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅ (smod («Σ» := «Σ») num_fire)

end MainI

end

end CRIS
