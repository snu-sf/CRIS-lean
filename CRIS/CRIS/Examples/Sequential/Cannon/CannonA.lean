/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.Cannon.CannonHeader
public import CRIS.Common.ConcRA
public import CRIS.Modules.SMod
public import CRIS.IrisCompat.Algebra.Lib.ExclAuth
public import CRIS.IrisSystem.Own
public import CRIS.Simulations.MSim.Tactics
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract cannon module and resource algebra

Lean port of `sequential/cannon/CannonA.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Discrete.ExclAuth Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace CannonA

abbrev RA.{g} := ULift.{g,0} (ExclAuthR Unit)

end CannonA

/- `RA` is file-local in Rocq.  This descriptive Lean-only alias lets the
exported declarations refer to the same camera without leaking the mangled
private name into their source-level presentation. -/
abbrev CannonRA.{g} := CannonA.RA.{g}

noncomputable instance instUCMRACannonRA : UCMRA (CannonRA.{g}) := inferInstance

@[rocq_alias cannonGpreS]
class cannonGpreS.{g} («Σ» : GRA.{g}) where
  cannon_inG : inG CannonRA.{g} «Σ»

attribute [reducible, instance] cannonGpreS.cannon_inG

@[rocq_alias cannonGS]
class cannonGS.{g} («Σ» : GRA.{g}) extends cannonGpreS «Σ» where
  cannon_name : GName

@[reducible, rocq_alias cannonΓ]
noncomputable def cannonΓ.{g} : HRA.{g} where
  len := 1
  lookup _ := ⟨CannonRA.{g}, inferInstance⟩

@[reducible]
noncomputable def «cannonΣ».{g} : GRA.{g} where
  len := 1
  lookup _ := ⟨CannonRA.{g}, inferInstance⟩

@[rocq_alias subG_cannonGpreS]
instance subG_cannonGpreS.{g} («Σ» : GRA.{g}) [subG «cannonΣ».{g} «Σ»] :
    cannonGpreS «Σ» where
  cannon_inG := inG_ofSubGIndex («Σ₁» := «cannonΣ».{g}) («Σ₂» := «Σ») 0

@[reducible]
noncomputable def subG_cannonGpreSH (Γ : HRA.{g}) («Σ» : GRA.{g}) [subHG Γ «Σ»]
    [subG (cannonΓ.{g}).toGRA Γ.toGRA] : cannonGpreS «Σ» where
  cannon_inG :=
    let _ : inG CannonRA.{g} Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := (cannonΓ.{g}).toGRA) («Σ₂» := Γ.toGRA) 0
    in_subG_general Γ «Σ»

namespace CannonA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [cannonGS «Σ»]

@[rocq_alias CannonA.Ready]
def Ready : iProp «Σ» :=
  let _ : inG CannonRA.{g+2} «Σ» := cannonGS.tocannonGpreS.cannon_inG
  own (cannonGS.cannon_name «Σ») (⟨●E ()⟩ : CannonRA.{g+2})

@[rocq_alias CannonA.Ball]
def Ball : iProp «Σ» :=
  let _ : inG CannonRA.{g+2} «Σ» := cannonGS.tocannonGpreS.cannon_inG
  own (cannonGS.cannon_name «Σ») (⟨◯E ()⟩ : CannonRA.{g+2})

@[rocq_alias CannonA.Fired]
def Fired : iProp «Σ» :=
  let _ : inG CannonRA.{g+2} «Σ» := cannonGS.tocannonGpreS.cannon_inG
  own (cannonGS.cannon_name «Σ») (⟨(●E ()) • (◯E ())⟩ : CannonRA.{g+2})

@[rocq_alias CannonA.ReadyBall]
theorem ReadyBall :
    iprop(Ready («Σ» := «Σ») ∗ Ball («Σ» := «Σ») : iProp «Σ») ⊣⊢
      Fired («Σ» := «Σ») := by
  unfold Ready Ball Fired
  rw [← own_op]
  exact .rfl

@[rocq_alias CannonA.FiredReady]
theorem FiredReady :
    iprop(Ready («Σ» := «Σ») ∗ Fired («Σ» := «Σ») : iProp «Σ») ⊢ False := by
  let _ : inG CannonRA.{g+2} «Σ» := cannonGS.tocannonGpreS.cannon_inG
  unfold Ready Fired
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») (cannonGS.cannon_name «Σ»)
      (⟨●E ()⟩ : CannonRA.{g+2}) (⟨(●E ()) • (◯E ())⟩ : CannonRA.{g+2})) ?_
  apply pure_mono
  intro hvalid
  have hvalid_base : ✓ ((●E () : ExclAuthR Unit) • ((●E ()) • (◯E ()))) := hvalid
  rw [Discrete.CMRA.assoc] at hvalid_base
  have hAuthAuth : ✓ ((●E () : ExclAuthR Unit) • (●E ())) :=
    Discrete.CMRA.valid_op_left hvalid_base
  exact (Iris.Discrete.ExclAuth.auth_op_valid () ()).mp hAuthAuth

@[rocq_alias CannonA.FiredBall]
theorem FiredBall :
    iprop(Ball («Σ» := «Σ») ∗ Fired («Σ» := «Σ») : iProp «Σ») ⊢ False := by
  let _ : inG CannonRA.{g+2} «Σ» := cannonGS.tocannonGpreS.cannon_inG
  unfold Ball Fired
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») (cannonGS.cannon_name «Σ»)
      (⟨◯E ()⟩ : CannonRA.{g+2}) (⟨(●E ()) • (◯E ())⟩ : CannonRA.{g+2})) ?_
  apply pure_mono
  intro hvalid
  have hvalid_base : ✓ ((◯E () : ExclAuthR Unit) • ((●E ()) • (◯E ()))) := hvalid
  have hreassoc :
      (◯E () : ExclAuthR Unit) • ((●E ()) • (◯E ())) =
        ((◯E () : ExclAuthR Unit) • (◯E ())) • (●E ()) := by
    calc
      (◯E () : ExclAuthR Unit) • ((●E ()) • (◯E ())) =
          ((◯E () : ExclAuthR Unit) • (●E ())) • (◯E ()) := Discrete.CMRA.assoc
      _ = ((●E () : ExclAuthR Unit) • (◯E ())) • (◯E ()) := by
          rw [Discrete.CMRA.comm (x := (◯E () : ExclAuthR Unit)) (y := (●E ()))]
      _ = (●E () : ExclAuthR Unit) • ((◯E ()) • (◯E ())) := Discrete.CMRA.assoc.symm
      _ = ((◯E () : ExclAuthR Unit) • (◯E ())) • (●E ()) := by
          rw [Discrete.CMRA.comm (x := (●E () : ExclAuthR Unit))
            (y := ((◯E ()) • (◯E ())))]
  rw [hreassoc] at hvalid_base
  have hFragFrag : ✓ ((◯E () : ExclAuthR Unit) • (◯E ())) :=
    Discrete.CMRA.valid_op_left hvalid_base
  exact (Iris.Discrete.ExclAuth.frag_op_valid () ()).mp hFragFrag

@[rocq_alias CannonA.fire_spec]
def fire_spec : fspec.{g+1} «Σ» :=
  fspec_simple_typ CannonHdr.fire.{g}
    (fun _ : ImpUnit.{g+1} =>
      (fun arg : List val.{g+1} => iprop(⌜arg = []⌝ ∗ Ball),
        fun ret : Z.{g+1} => iprop(⌜ret = zOfInt 1⌝)))

@[rocq_alias CannonA.sp]
def sp : specmap.{g+1} «Σ» :=
  (PartialMap.singleton (fname.funid (fn_name CannonHdr.fire.{g}))
      (fire_spec («Σ» := «Σ») : fspec_rel.{g+1} «Σ»),
    false)

@[rocq_alias CannonA.scopes]
def scopes : List String := ["Cannon"]

@[rocq_alias CannonA.v_lv]
def v_lv : key := "Cannon" ↯ "lv"

@[rocq_alias CannonA.fire]
def fire (_ : List val.{g+1}) :
    itree (crisE.{g+1} «Σ») Z.{g+1} :=
  let r : Z.{g+1} := zOfInt 1
  trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    ImpUnit.{g+2}
    (coreE.IO (O := List Z.{g+2}) (I := ImpUnit.{g+2}) "print" [ULift.up r.down]) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := Z.{g+1}) r

@[rocq_alias CannonA.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.singleton (fname.funid (fn_name CannonHdr.fire.{g}))
    (some (msk_scp scopes msk_true,
      (fsp_some (fire_spec («Σ» := «Σ»)),
        cfunU (E := crisE.{g+1} «Σ») CannonHdr.fire.{g} fire)))

@[rocq_alias CannonA.smod]
def smod : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ»)
    initial_st := ∅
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
              (fsp_some (fire_spec («Σ» := «Σ»)),
                cfunU (E := crisE.{g+1} «Σ») CannonHdr.fire.{g} fire))) :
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

@[rocq_alias CannonA.t]
def t (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (smod («Σ» := «Σ»))

end CannonA

@[rocq_alias cannon_alloc]
theorem cannon_alloc {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
    [hpre : cannonGpreS «Σ»] :
    ⊢@{iProp «Σ»} o=> ∃ (_ : cannonGS «Σ»), CannonA.Ready ∗ CannonA.Ball := by
  let instCannon : inG CannonRA.{g+2} «Σ» := hpre.cannon_inG
  imod (own_alloc («Σ» := «Σ»)
    (A := CannonRA.{g+2})
    (iA := instCannon)
    (a := ((⟨●E ()⟩ : CannonRA.{g+2}) • (⟨◯E ()⟩ : CannonRA.{g+2})))
    (by
      show ✓ ((●E () : ExclAuthR Unit) • (◯E () : ExclAuthR Unit))
      exact Iris.Discrete.ExclAuth.valid ())) as (γ) H
  let hCannon : cannonGS «Σ» := { tocannonGpreS := hpre, cannon_name := γ }
  iapply own_bupd_intro
  iexists hCannon
  ieval (rewrite [own_op]) in H
  icases H with ⟨HR, HB⟩
  isplitl [HR]
  · unfold CannonA.Ready
    iexact HR
  · unfold CannonA.Ball
    iexact HB

end

end CRIS
