/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.APC.APCHeader
public import CRIS.Modules.Mod
public import CRIS.Simulations.MSim.ISim
public import CRIS.Modules.SModTr
public import CRIS.IrisCompat.Std.Option
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # APC library

Lean port of `library/apc/APC.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std

open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

abbrev apcOrdAny.{g} (o : Ord.t) : Any.t.{g+1} :=
  Any.upcast (T := APCOrd.{g}) (ULift.up o)

/-! ## Function specification helpers -/

section FSPEC

variable {«Σ» : GRA.{g+2}}

@[rocq_alias fspec_apc]
def fspec_apc {X : Type (g+1)}
    (o : X → Ord.t)
    (DPQ : X → (Any.t.{g+1} → iProp «Σ») × (Any.t.{g+1} → iProp «Σ»)) :
  fspec.{g+1} «Σ» :=
  fspec_mk («meta» := X)
    (fun x y a =>
      iprop((DPQ x).1 a ∗ ⌜∃ vo : Ord.t, y = apcOrdAny.{g} vo ∧ o x ≤ vo⌝))
    (fun x _ a => (DPQ x).2 a)

@[rocq_alias pure_body]
def pure_body : fbody.{g+1} «Σ» :=
  cfunN (E := crisE.{g+1} «Σ») (fntyp APCOrd.{g} APCUnit.{g})
    (fun dep_ord =>
      trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1}
        (callE.Call (fn_name APC.apc.{g}) (apcOrdAny.{g} dep_ord.down)) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := APCUnit.{g}) (ULift.up ()))

end FSPEC

/-! ## APC tree -/

section apc

variable {«Σ» : GRA.{g+2}}

def _APC_body (dep_ord : Ord.t) (SpPure : specmap.{g+1} «Σ») (wid_ord : Ord.t)
    (rec : (wid_next : Ord.t) → Ord.lt wid_next wid_ord →
      itree (crisE.{g+1} «Σ») Unit) :
    itree (crisE.{g+1} «Σ») Unit :=
  brk <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
  if brk.down then
    Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
  else
    wid_next <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
      (ULift.{g+2,1} Ord.t) (coreE.Choose (ULift.{g+2,1} Ord.t)) ;;
    wid_lt <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
      (ULift.{g+2,0} (PLift (Ord.lt wid_next.down wid_ord)))
      (coreE.Choose (ULift.{g+2,0} (PLift (Ord.lt wid_next.down wid_ord)))) ;;
    fn <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
      (ULift.{g+2,0} String) (coreE.Choose (ULift.{g+2,0} String)) ;;
    o <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
      (ULift.{g+2,1} Ord.t) (coreE.Choose (ULift.{g+2,1} Ord.t)) ;;
    guarantee (E := crisE.{g+1} «Σ»)
      (Iris.Std.is_Some (PartialMap.get? SpPure.1 (fname.funid fn.down)) ∧
        Ord.lt o.down dep_ord) ;;;
    trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
      Any.t.{g+1} (callE.Call fn.down (apcOrdAny.{g} o.down)) ;;;
    rec wid_next.down wid_lt.down.down

@[rocq_alias _APC]
def _APC (dep_ord : Ord.t) (SpPure : specmap.{g+1} «Σ») (wid_ord : Ord.t) :
    itree (crisE.{g+1} «Σ») Unit :=
  Ord.lt_well_founded.fix
    (fun wid_ord rec => _APC_body («Σ» := «Σ») dep_ord SpPure wid_ord rec) wid_ord

@[rocq_alias APC]
def APC (dep_ord : Ord.t) (SpPure : specmap.{g+1} «Σ») :
    itree (crisE.{g+1} «Σ») Unit :=
  wid_ord <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,1} Ord.t) (coreE.Choose (ULift.{g+2,1} Ord.t)) ;;
  _APC («Σ» := «Σ») dep_ord SpPure wid_ord.down

@[rocq_alias unfold_APC]
theorem unfold_APC (dep_ord : Ord.t) (SpPure : specmap.{g+1} «Σ») (wid_ord : Ord.t) :
    _APC («Σ» := «Σ») dep_ord SpPure wid_ord =
      (brk <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
          (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
        if brk.down then
          Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
        else
          wid_next <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
            (ULift.{g+2,1} Ord.t) (coreE.Choose (ULift.{g+2,1} Ord.t)) ;;
          _wid_lt <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
            (ULift.{g+2,0} (PLift (Ord.lt wid_next.down wid_ord)))
            (coreE.Choose (ULift.{g+2,0} (PLift (Ord.lt wid_next.down wid_ord)))) ;;
          fn <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
            (ULift.{g+2,0} String) (coreE.Choose (ULift.{g+2,0} String)) ;;
          o <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
            (ULift.{g+2,1} Ord.t) (coreE.Choose (ULift.{g+2,1} Ord.t)) ;;
          guarantee (E := crisE.{g+1} «Σ»)
            (Iris.Std.is_Some (PartialMap.get? SpPure.1 (fname.funid fn.down)) ∧
              Ord.lt o.down dep_ord) ;;;
          trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
            Any.t.{g+1} (callE.Call fn.down (apcOrdAny.{g} o.down)) ;;;
          _APC («Σ» := «Σ») dep_ord SpPure wid_next.down) := by
  unfold _APC
  rw [_root_.WellFounded.fix_eq]
  rfl

attribute [irreducible] _APC

end apc

/-! ## Auxiliary definitions -/

section aux

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]

@[rocq_alias map_fst_map_map_snd_refl]
theorem map_fst_map_map_snd_refl {A B C : Type u} (f : B → C) (l : List (A × B)) :
    l.map (fun p => (map_snd f p).1) = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases a
      simp [map_snd]

@[rocq_alias find_body]
noncomputable def find_body (md : Mod.t.{g+1} «Σ») (fn : String) :
    Option (fbody.{g+1} «Σ») :=
  PartialMap.get? (sandbox_fnsemmap (Mod.fnsems md)) (fname.funid fn)

@[rocq_alias pure_specbody]
def pure_specbody (sp : specmap.{g+1} «Σ») (msk : emask.{g+1} «Σ»)
    (fspo : Option (fspec_rel.{g+1} «Σ»)) : fbody.{g+1} «Σ» :=
  fun arg =>
    SB.sandbox_body
      (msk,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fspo, pure_body («Σ» := «Σ»)))
      arg

@[rocq_alias pure]
def pure : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
  o <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,1} Ord.t) (coreE.Choose (ULift.{g+2,1} Ord.t)) ;;
  trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
    Any.t.{g+1} (callE.Call (fn_name APC.apc.{g}) (apcOrdAny.{g} o.down))

end aux

end
end CRIS
