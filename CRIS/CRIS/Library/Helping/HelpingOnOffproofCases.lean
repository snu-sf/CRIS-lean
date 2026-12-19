/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofContinue
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Helping on/off coinduction cases

Part of the simulation in `library/helping/HelpingOnOffOrdinary.v`.
-/

namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped CRIS
open scoped PartialMap

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace HelpingOnOff

universe g
universe r

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ] [hsch : schGS Γ «Σ» α]
variable [hhelp : helpingGS.{g} «Σ»]

variable (mn : String) (msk : GSet String)
variable (jobs : SAny.t.{g} → itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))

/-- Handle a returning ordinary thread. Only thread zero may return successfully. -/
theorem helping_onoff_case_ret
    (rr : GSimRel.{g+1,g+2,g+2})
    (ctx : Mod.t.{g+1} «Σ») (rs_t rs_s : GRAUR «Σ»)
    (ps pt : smj) (res_t res_s : GRAUR «Σ») (stid mtid : Nat)
    (tl : List (HelpThreadPair.{g} («Σ» := «Σ»))) (ths : thpool.{g})
    (st_ctx : GMap key (Option Any.t.{g+1}))
    (reqmap : GMap Nat help_state.{g}) (ret : Any.t.{g+1})
    (Htid_src :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.1 : lmodThread.{g+1} «Σ»)))[stid]? =
          some (Ret (E := (lmodE.{g+1} (GRAUR «Σ»))) ret))
    (Htid_tgt :
      (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
        (x.1.2 : lmodThread.{g+1} «Σ»)))[stid]? =
          some (Ret (E := (lmodE.{g+1} (GRAUR «Σ»))) ret)) :
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) Bot7 rr
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ»)
      (fun ret_src ret_tgt : threadRet.{g+1} «Σ» =>
        ret_src.2 = ret_tgt.2) ps pt
      (interpThread
        (prog_s (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_s)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (yieldSrcState ths mtid st_ctx, res_s))
      (interpThread
        (prog_t (Γ := Γ) (α := α) (β := β) (τ := τ) mn msk jobs ctx rs_t)
        stid
        (tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))
        (yieldTgtState ths mtid st_ctx, res_t)) := by
  cases stid with
  | zero =>
      rw [helping_interpThread_ret_zero
        (prog := prog_s (Γ := Γ) (α := α) (β := β)
          (τ := τ) mn msk jobs ctx rs_s)
        (tp := tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (st := (yieldSrcState ths mtid st_ctx, res_s)) ret Htid_src]
      rw [helping_interpThread_ret_zero
        (prog := prog_t (Γ := Γ) (α := α) (β := β)
          (τ := τ) mn msk jobs ctx rs_t)
        (tp := tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.2 : lmodThread.{g+1} «Σ»)))
        (st := (yieldTgtState ths mtid st_ctx, res_t)) ret Htid_tgt]
      apply Paco.gpaco7_step (gf_mon := gsim_mon)
      apply _gsim.gsim_tauL (ps0 := ps)
      apply _gsim.gsim_tauR (pt0 := pt)
      apply _gsim.gsim_ret
      rfl
  | succ stid' =>
      rw [helping_interpThread_ret_succ
        (prog := prog_s (Γ := Γ) (α := α) (β := β)
          (τ := τ) mn msk jobs ctx rs_s)
        (tid := stid')
        (tp := tl.map (fun x : (HelpThreadPair.{g} («Σ» := «Σ»)) =>
          (x.1.1 : lmodThread.{g+1} «Σ»)))
        (st := (yieldSrcState ths mtid st_ctx, res_s)) ret Htid_src]
      apply Paco.gpaco7_step (gf_mon := gsim_mon)
      apply _gsim.gsim_tauL (ps0 := ps)
      unfold triggerUB unwrapU impossibleU
      apply _gsim.gsim_takeL (ps0 := smj_top)
      intro x
      cases x.down.down

end HelpingOnOff

end
end CRIS
