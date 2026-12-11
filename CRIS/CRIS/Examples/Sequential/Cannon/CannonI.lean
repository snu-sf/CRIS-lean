/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Cannon.CannonHeader
public import CRIS.Modules.SMod
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete cannon module

Lean port of `sequential/cannon/CannonI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace CannonI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias CannonI.scopes]
def scopes : List String := ["Cannon"]

@[rocq_alias CannonI.v_lv]
def v_lv : key := "Cannon" ↯ "lv"

@[rocq_alias CannonI.div]
def div (n m : Z.{g+1}) : Option Z.{g+1} :=
  if m.down = 0 then none else some (zOfInt (n.down / m.down))

@[rocq_alias CannonI.fire]
def fire (_ : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») Z.{g+1} :=
  powder <- cgetU (E := crisE.{g+1} «Σ») (T := Z.{g+1}) v_lv ;;
  r <- ((div (zOfInt 1) powder)?) ;;
  trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    ImpUnit.{g+2}
    (coreE.IO (O := List Z.{g+2}) (I := ImpUnit.{g+2}) "print" [ULift.up r.down]) ;;;
  cput (E := crisE.{g+1} «Σ») (T := Z.{g+1}) v_lv (zOfInt (powder.down - 1)) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := Z.{g+1}) r

@[rocq_alias CannonI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.singleton (fname.funid (fn_name CannonHdr.fire.{g}))
    (some (msk_scp scopes msk_true,
      (none, cfunU (E := crisE.{g+1} «Σ») CannonHdr.fire.{g} fire)))

@[rocq_alias CannonI.initial_st]
def initial_st : initMap.{g+1} :=
  PartialMap.singleton v_lv (some ((zOfInt 1 : Z.{g+1})↑))

@[rocq_alias CannonI.smod]
def smod : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ»)
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      unfold fnsems at hx
      cases hlookup : PartialMap.get?
          (PartialMap.singleton (fname.funid (fn_name CannonHdr.fire.{g}))
            (some (msk_scp scopes msk_true,
              (none, cfunU (E := crisE.{g+1} «Σ») CannonHdr.fire.{g} fire))) :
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
      change (PartialMap.get? initial_st k).isSome = true at hk
      unfold initial_st at hk
      cases hlookup : PartialMap.get?
          (PartialMap.singleton v_lv (some ((zOfInt 1 : Z.{g+1})↑)) :
            initMap.{g+1}) k with
      | none => simp [hlookup] at hk
      | some v =>
          rw [Iris.Std.lookup_singleton_Some] at hlookup
          rcases hlookup with ⟨hkEq, _⟩
          subst k
          simp [v_lv, scopes, sf]
    nodup_init := by
      intro _ k v hv
      unfold initial_st at hv
      rw [Iris.Std.lookup_singleton_Some] at hv
      rcases hv with ⟨_, hv⟩
      subst v
      rfl }

@[rocq_alias CannonI.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅ (smod («Σ» := «Σ»))

end CannonI

end

end CRIS
