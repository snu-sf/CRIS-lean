/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.GSim.GSimMod
public import CRIS.Simulations.GSim.GSimAux
public import CRIS.Simulations.MSim.ISimRefl
public import CRIS.Simulations.CtxRefine.CtxRefine
public import CRIS.Simulations.CtxRefine.CtxRefineFacts
public import CRIS.Simulations.CtxRefine.ClosedAdequacy
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Cancellation.MInline
public import CRIS.Cancellation.MInlineIntro
public import CRIS.Cancellation.MInlineElim
public import CRIS.Cancellation.CancelPrepare
public import CRIS.Cancellation.CancelMain
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # High-level cancellation facade

Lean port of `theories/cancellation/Cancel.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped Iris.Algebra
open scoped PartialMap

set_option linter.unusedVariables false

namespace Cancel

noncomputable section

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]

@[rocq_alias Cancel.prepare]
theorem prepare (spt sps : specmap.{g} «Σ») (md : SMod.t.{g} «Σ»)
    (SP1 :
      ∀ fn arg (msk : emask.{g} «Σ»)
          (p : Option (fspec_rel.{g} «Σ») × fbody.{g} «Σ»),
        PartialMap.get? (SMod.fnsems md) fn = some (some (msk, p)) →
        ∀ fc : String,
          PartialMap.get? spt.1 (fname.funid fc) ≠
            PartialMap.get? sps.1 (fname.funid fc) →
          msk Any.t.{g}
              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                Any.t.{g} (callE.Call fc arg)) = false ∧
            msk EventNat.{g}
              (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
                EventNat.{g} (callE.Spawn fc arg)) = false)
    (SPS : sps.2 = true)
    (SP2 :
      spt.2 = false →
        ∀ fn (msk : emask.{g} «Σ»)
            (p : Option (fspec_rel.{g} «Σ») × fbody.{g} «Σ»),
          PartialMap.get? (SMod.fnsems md) fn = some (some (msk, p)) →
          ∀ T (e : callE.{g} T),
            msk_sys T
                (subevent (E := callE.{g}) (F := crisE.{g} «Σ») T e) = true →
            msk T
                (subevent (E := callE.{g}) (F := crisE.{g} «Σ») T e) = false) :
    ⊢@{iProp «Σ»} ctx_refines (Γ := Γ) (α := α) (β := β)
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) spt md)
      (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) sps md) := by
  iapply (main_adequacy (τ := τ))
  iapply (prepare_sim (τ := τ) spt sps md SP1 SPS SP2)

@[rocq_alias Cancel.init_res]
def init_res : iProp «Σ» :=
  iprop((TID 0) ∗ (YIELD 0) ∗
    (winv (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset))) ∗
    (TIDAUTH 0) ∗ (YIELDAUTH 1))

@[rocq_alias Cancel.cancel]
theorem cancel (M : SMod.t.{g} «Σ»)
    (P Q : Any.t.{g} → Any.t.{g} → iProp «Σ»)
    (CANCELLABLE : SMod.cancellable M)
    (ENTRY : fspec_flat
      (PartialMap.get? (SMod.sp_from M).1 fname.entry) P Q)
    (POST : ∀ varg arg, Q varg arg ⊢ iprop(⌜varg = arg⌝)) :
    iprop(P
        (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))
        (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())) ∗
      (TIDAUTH 0) ∗ (YIELDAUTH 1)) ⊢
      refines (Γ := Γ) (α := α) (β := β)
        (SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β)
          (SMod.sp_from M) M)
        (SMod.to_mod (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{g} «Σ») (SMod.cancel M)) := by
  let mt : Mod.t.{g} «Σ» :=
    SMod.to_mod_cancel (Γ := Γ) (α := α) (β := β) (SMod.sp_from M) M
  let ms : Mod.t.{g} «Σ» :=
    SMod.to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g} «Σ») (SMod.cancel M)
  let INIT : iProp «Σ» :=
    iprop(P
        (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ()))
        (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())) ∗
      (TIDAUTH 0) ∗ (YIELDAUTH 1))
  have Hgsim :
      INIT ⊢ gsim_mod (Γ := Γ) (α := α) (β := β)
        (MInline.inline ms) (MInline.inline mt) := by
    apply gsim_mod_intro
    intro Hwfm
    have Hwfc : Mod.wf ms := by
      constructor
      · intro i x hx
        dsimp [ms, mt] at hx Hwfm
        simp [SMod.to_mod, SMod.cancel, Mod.fnsems, SMod.fnsems,
          PartialMap.get?] at hx
        cases hfn : (SMod.fnsems M)[i]? with
        | none =>
            simp [hfn] at hx
        | some opt =>
            cases opt with
            | none =>
                simp [hfn] at hx
                subst x
                have hbad :
                    (none : Option (mod_fnsem.{g} «Σ»)).isSome = true :=
                  Hwfm.wf_fns i none (by
                    simp [PartialMap.get?, MInline.inline, Mod.fnsems,
                      SMod.to_mod_cancel, SMod.fnsems, hfn])
                simp at hbad
            | some sm =>
                simp [hfn, SMod.cancel_fnsem, SMod.fnsem_to_mod] at hx
                subst x
                rfl
      · dsimp [ms, mt] at Hwfm ⊢
        simpa [MInline.inline, SMod.to_mod, SMod.cancel, SMod.to_mod_cancel,
          Mod.scopes, SMod.scopes] using Hwfm.wf_scopes
    have Hwfinline : Mod.wf (MInline.inline ms) := by
      constructor
      · intro i x hx
        change
          (Std.ExtTreeMap.map (fun _ => Option.map (inline_fsem ms))
            (Mod.fnsems ms))[i]? = some x at hx
        rw [Std.ExtTreeMap.getElem?_map] at hx
        cases hfn : (Mod.fnsems ms)[i]? with
        | none => simp [hfn] at hx
        | some opt =>
            have Hsome := Hwfc.wf_fns i opt hfn
            cases opt with
            | none =>
                simp at Hsome
            | some sem =>
                simp [hfn] at hx
                subst x
                rfl
      · exact Hwfc.wf_scopes
    refine ⟨Hwfinline, ?_⟩
    intro rt rs Vrs Hrs
    apply cancel_main (Γ := Γ) (α := α) (β := β) M rs rt
      CANCELLABLE Hwfc Vrs
    refine ⟨P, Q, ENTRY, ?_, POST⟩
    iintro HrsOwn
    ihave ⟨HrtOwn, Hinit, _Hwinv⟩ := Hrs $$ HrsOwn
    ihave ⟨HP, Htid, Hyield⟩ := Hinit
    imodintro
    isplitl [HP HrtOwn]
    · isplitl [HP]
      · iexact HP
      · iexact HrtOwn
    · isplitl [Htid]
      · iexact Htid
      · iexact Hyield
  iintro Hinit
  iapply refines_trans
  isplitr [Hinit]
  · iapply (ISim_closed_adequacy (τ := τ))
    iapply inline_intro
  · iapply refines_trans
    isplitl [Hinit]
    · ihave HGsim := Hgsim $$ Hinit
      iapply gsim_closed_adequacy
      iexact HGsim
    · iapply (ISim_closed_adequacy (τ := τ))
      iapply inline_elim

end

end Cancel

end CRIS
