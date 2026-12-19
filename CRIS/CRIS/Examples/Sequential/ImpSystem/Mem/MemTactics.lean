/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.LookupTactics
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Memory weak-simulation helper lemmas

Lean port of `sequential/imp_system/mem/MemTactics.v`.

`mLoad H` preserves the selected points-to hypothesis, and `mCas H` handles
the integer/full-fraction/empty-resource CAS pattern. Both tactics recover the
current simulation arguments and discharge the target function lookup through
the linked-module search used by `cStartFunSim`, including under extensions.

Coq-to-Lean tactic mapping:

* `tac_wsim_mem_load` / `mLoad` → `wsim_mem_load_memA` / `mLoad H`.
* `tac_wsim_mem_cas` / `mCas` → `wsim_mem_cas_int_emp_memA` / `mCas H`
  for the integer, full-fraction, `E = emp` case used by Incr.
* `eapply` → specialize the rule from the current `wsim` goal, then `iapply`.
* `simpl_map` → rewrite with `sandbox_fnsemmap_lookup` at each leaf of
  `solveSandboxFnsemLookup`, in the same left-to-right order as `cStartFunSim`.
* `prove_inline_cond` → `Lookup.transport?` for the `fnsem_ext` and `⊆` hints,
  with linked-module search to infer the memory specmap from a concrete leaf.
  Other targets use `Lookup.proveInlineCond`.
* `ss` on `img_msk` → the public theorem `MemA.mask_img`.
* `iAssumptionCore` → an explicit points-to hypothesis argument, which resolves
  contexts containing multiple matching resources deterministically.
* `pm_reduce` → introduce the returned points-to resource into the proof-mode
  context; `as H` selects its new name. The trailing Coq `cStepsT` remains at
  the caller while Lean requires an explicit downcast-normalization instance.
* Lean normalization-gap extension → when the target is still an administrative
  translated call, normalize it to the first visible call before applying the
  Rocq rule. Already exposed calls stay on the direct path.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace MemTactics

universe g rs rt

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [memGS «Σ»] [stateGS «Σ»]

variable (fl_s fl_t : GMap fname (fbody.{g+1} «Σ»))
variable (Ist : iProp «Σ»)
variable {R_s : Type rs} {R_t : Type rt}
variable (RR : retr_type.{g+1,rs,rt} «Σ» R_s R_t)
variable (ps pt : Bool)
variable (sp : specmap.{g+1} «Σ»)

@[rocq_alias MemTactics.mem_call, reducible]
def mem_call (sig : fnsig_t (List val.{g+1}) val.{g+1})
    (args : List val.{g+1}) : itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
    Any.t.{g+1} (callE.Call (fn_name sig) (args↑))

@[rocq_alias wsim_mem_alloc]
theorem wsim_mem_alloc (sz : Int) (msk : emask.{g+1} «Σ»)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name MemHdr.alloc.{g+1})) =
      some (SB.sandbox_body
        (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (MemA.alloc («Σ» := «Σ»)), fbody_trivial))) →
    img_msk msk →
    (0 ≤ 8 * sz ∧ 8 * sz < modulus_64) →
    iprop(∀ blk,
      mem_points_to («Σ» := «Σ») (blk, 0) (DFrac.own (1 : Qp))
          (List.replicate (Int.toNat sz) Vundef) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
          grel R_s R_t RR ps true
          k_s
          (k_t (((Vptr (blk, 0) : val.{g+1})↑) : Any.t.{g+1}))) ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps pt
        k_s
        (
          x <- mem_call («Σ» := «Σ») MemHdr.alloc.{g+1} [Vint sz] ;;
          k_t x) := by
  intro Hin Hmsk Hsz
  iintro K
  have HszNonneg : 0 ≤ sz := by omega
  have Hnat : Int.ofNat (Int.toNat sz) = sz := by
    exact Int.toNat_of_nonneg HszNonneg
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass msk
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        rcases Hmsk with ⟨Htake, _⟩
        simp [Htake X] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass msk
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        rcases Hmsk with ⟨_, _, Hassume, _⟩
        simp [Hassume P] }
  have hFspNorm : COptionNorm
      (fsp_some (fspec_to_rel (MemA.alloc («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.alloc («Σ» := «Σ»)))) := ⟨rfl⟩
  letI : COptionNorm
      (fsp_some (fspec_to_rel (MemA.alloc («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.alloc («Σ» := «Σ»)))) := hFspNorm
  iapply wsim_inline_tgt
  · exact Hin
  unfold SB.sandbox_body SModTr.trans_fnsem SModTr.HoareFun fsp_some
  dsimp only [Prod.fst, Prod.snd]
  unfold SModTr.takeFSpec SModTr.takeAny SModTr.chooseAny
  unfold SModTr.triggerAssume SModTr.triggerGuarantee
  cNormT
  cForceT ((ULift.up (Int.toNat sz) : ULift.{g+1,0} Nat))
  cForceT ((([Vint sz] : List val.{g+1})↑) : Any.t.{g+1})
  cForcesT
  isplitl []
  · unfold MemA.alloc fspec_simple fspec_mk
    dsimp
    isplitl []
    · ipure_intro
      rfl
    · isplitl []
      · ipure_intro
        exact (congrArg
          (fun i : Int => ((([Vint i] : List val.{g+1})↑) : Any.t.{g+1}))
          Hnat).symm
      · ipure_intro
        have Hmax : max sz 0 = sz := max_eq_left HszNonneg
        simpa [Hmax] using Hsz.2
  cStepsT
  iintro %vret
  cStepsT
  iintro %ret
  cStepsT
  iintro Hpost
  iunfold MemA.alloc, fspec_simple, fspec_mk in Hpost
  icases Hpost with ⟨Hvret, Hpost⟩
  icases Hpost as (blk) Hpost
  icases Hpost with ⟨Hret, Hpts⟩
  ipure Hvret
  ipure Hret
  have HretPtr :
      ret = (((Vptr (blk, 0) : val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvret.symm.trans Hret
  rw [HretPtr]
  cStepsT
  iapply K
  iexact Hpts

@[rocq_alias wsim_mem_free]
theorem wsim_mem_free (b : mblock) (ofs : ptrofs) (v' : val.{g+1})
    (msk : emask.{g+1} «Σ»)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name MemHdr.free.{g+1})) =
      some (SB.sandbox_body
        (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (MemA.free («Σ» := «Σ»)), fbody_trivial))) →
    img_msk msk →
    ⊢@{iProp «Σ»} iprop(
    mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp)) v' -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps true
        k_s
        (k_t (((Vint 0 : val.{g+1})↑) : Any.t.{g+1})) -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      grel R_s R_t RR ps pt
      k_s
      (
        x <- mem_call («Σ» := «Σ») MemHdr.free.{g+1} [Vptr (b, ofs)] ;;
        k_t x)) := by
  intro Hin Hmsk
  iintro Hpt K
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass msk
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        rcases Hmsk with ⟨Htake, _⟩
        simp [Htake X] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass msk
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        rcases Hmsk with ⟨_, _, Hassume, _⟩
        simp [Hassume P] }
  have hFspNorm : COptionNorm
      (fsp_some (fspec_to_rel (MemA.free («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.free («Σ» := «Σ»)))) := ⟨rfl⟩
  letI : COptionNorm
      (fsp_some (fspec_to_rel (MemA.free («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.free («Σ» := «Σ»)))) := hFspNorm
  iapply wsim_inline_tgt
  · exact Hin
  unfold SB.sandbox_body SModTr.trans_fnsem SModTr.HoareFun fsp_some
  dsimp only [Prod.fst, Prod.snd]
  unfold SModTr.takeFSpec SModTr.takeAny SModTr.chooseAny
  unfold SModTr.triggerAssume SModTr.triggerGuarantee
  cNormT
  cForceT ((b, ofs, v') : mblock × ptrofs × val.{g+1})
  cForceT ((([Vptr (b, ofs)] : List val.{g+1})↑) : Any.t.{g+1})
  cForcesT
  isplitl [Hpt]
  · unfold MemA.free fspec_simple fspec_mk
    dsimp
    isplitl []
    · ipure_intro
      rfl
    · isplitl []
      · ipure_intro
        rfl
      · iexact Hpt
  cStepsT
  iintro %vret
  cStepsT
  iintro %ret
  cStepsT
  iintro Hpost
  iunfold MemA.free, fspec_simple, fspec_mk in Hpost
  icases Hpost with ⟨Hvret, Hret⟩
  ipure Hvret
  ipure Hret
  have Hret0 :
      ret = (((Vint 0 : val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvret.symm.trans Hret
  rw [Hret0]
  cStepsT
  iapply K

@[rocq_alias wsim_mem_store]
theorem wsim_mem_store (b : mblock) (ofs : ptrofs) (v v' : val.{g+1})
    (msk : emask.{g+1} «Σ»)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name MemHdr.store.{g+1})) =
      some (SB.sandbox_body
        (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (MemA.store («Σ» := «Σ»)), fbody_trivial))) →
    img_msk msk →
    ⊢@{iProp «Σ»} iprop(
    mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp)) v' -∗
    (mem_points_to_singleton («Σ» := «Σ») (b, ofs)
          (DFrac.own (1 : Qp)) v -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps true
        k_s
        (k_t (((Vint 0 : val.{g+1})↑) : Any.t.{g+1}))) -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      grel R_s R_t RR ps pt
      k_s
      (
        x <- mem_call («Σ» := «Σ») MemHdr.store.{g+1} [Vptr (b, ofs), v] ;;
        k_t x)) := by
  intro Hin Hmsk
  iintro Hpt K
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass msk
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        rcases Hmsk with ⟨Htake, _⟩
        simp [Htake X] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass msk
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        rcases Hmsk with ⟨_, _, Hassume, _⟩
        simp [Hassume P] }
  have hFspNorm : COptionNorm
      (fsp_some (fspec_to_rel (MemA.store («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.store («Σ» := «Σ»)))) := ⟨rfl⟩
  letI : COptionNorm
      (fsp_some (fspec_to_rel (MemA.store («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.store («Σ» := «Σ»)))) := hFspNorm
  iapply wsim_inline_tgt
  · exact Hin
  unfold SB.sandbox_body SModTr.trans_fnsem SModTr.HoareFun fsp_some
  dsimp only [Prod.fst, Prod.snd]
  unfold SModTr.takeFSpec SModTr.takeAny SModTr.chooseAny
  unfold SModTr.triggerAssume SModTr.triggerGuarantee
  cNormT
  cForceT ((b, ofs, v', v) :
    mblock × ptrofs × val.{g+1} × val.{g+1})
  cForceT ((([Vptr (b, ofs), v] : List val.{g+1})↑) : Any.t.{g+1})
  cForcesT
  isplitl [Hpt]
  · unfold MemA.store fspec_simple fspec_mk
    dsimp
    isplitl []
    · ipure_intro
      rfl
    · isplitl []
      · ipure_intro
        rfl
      · iexact Hpt
  cStepsT
  iintro %vret
  cStepsT
  iintro %ret
  cStepsT
  iintro Hpost
  iunfold MemA.store, fspec_simple, fspec_mk in Hpost
  icases Hpost with ⟨Hvret, Hpost⟩
  icases Hpost with ⟨HptNew, Hret⟩
  ipure Hvret
  ipure Hret
  have Hret0 :
      ret = (((Vint 0 : val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvret.symm.trans Hret
  rw [Hret0]
  cStepsT
  iapply K
  iexact HptNew

@[rocq_alias wsim_mem_load]
theorem wsim_mem_load (b : mblock) (ofs : ptrofs) (q : Qp) (v : val.{g+1})
    (msk : emask.{g+1} «Σ»)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (SB.sandbox_body
        (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (MemA.load («Σ» := «Σ»)), fbody_trivial))) →
    img_msk msk →
    ⊢@{iProp «Σ»} iprop(
    mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v -∗
    (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps true
        k_s
        (k_t ((v↑) : Any.t.{g+1}))) -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      grel R_s R_t RR ps pt
      k_s
      (
        x <- mem_call («Σ» := «Σ») MemHdr.load.{g+1} [Vptr (b, ofs)] ;;
        k_t x)) := by
  intro Hin Hmsk
  iintro Hpt K
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass msk
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        rcases Hmsk with ⟨Htake, _⟩
        simp [Htake X] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass msk
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        rcases Hmsk with ⟨_, _, Hassume, _⟩
        simp [Hassume P] }
  have hFspNorm : COptionNorm
      (fsp_some (fspec_to_rel (MemA.load («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.load («Σ» := «Σ»)))) := ⟨rfl⟩
  letI : COptionNorm
      (fsp_some (fspec_to_rel (MemA.load («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.load («Σ» := «Σ»)))) := hFspNorm
  iapply wsim_inline_tgt
  · exact Hin
  unfold SB.sandbox_body SModTr.trans_fnsem SModTr.HoareFun fsp_some
  dsimp only [Prod.fst, Prod.snd]
  unfold SModTr.takeFSpec SModTr.takeAny SModTr.chooseAny
  unfold SModTr.triggerAssume SModTr.triggerGuarantee
  cNormT
  cForceT ((b, ofs, q, v) : mblock × ptrofs × Qp × val.{g+1})
  cForceT ((([Vptr (b, ofs)] : List val.{g+1})↑) : Any.t.{g+1})
  cForcesT
  isplitl [Hpt]
  · unfold MemA.load fspec_simple fspec_mk
    dsimp
    isplitl []
    · ipure_intro
      rfl
    · isplitl []
      · ipure_intro
        rfl
      · iexact Hpt
  cStepsT
  iintro %vret
  cStepsT
  iintro %ret
  cStepsT
  iintro Hpost
  iunfold MemA.load, fspec_simple, fspec_mk in Hpost
  icases Hpost with ⟨Hvret, Hpost⟩
  icases Hpost with ⟨HptRet, Hret⟩
  ipure Hvret
  ipure Hret
  have HretV : ret = ((v↑) : Any.t.{g+1}) := by
    exact Hvret.symm.trans Hret
  rw [HretV]
  cStepsT
  iapply K
  iexact HptRet

theorem wsim_mem_load_memA (b : mblock) (ofs : ptrofs) (q : Qp)
    (v : val.{g+1})
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    ⊢@{iProp «Σ»} iprop(
    ⌜PartialMap.get? fl_t (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (SB.sandbox_body
        (MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (MemA.load («Σ» := «Σ»)), fbody_trivial)))⌝ -∗
    mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v -∗
    (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps true
        k_s
        (k_t ((v↑) : Any.t.{g+1}))) -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      grel R_s R_t RR ps pt
      k_s
      (
        x <- mem_call («Σ» := «Σ») MemHdr.load.{g+1} [Vptr (b, ofs)] ;;
        k_t x)) := by
  iintro %Hin
  iapply (wsim_mem_load (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (RR := RR)
    (ps := ps) (pt := pt) (sp := sp)
    (b := b) (ofs := ofs) (q := q) (v := v)
    (msk := MemA.mask («Σ» := «Σ»)) (k_s := k_s) (k_t := k_t)
    (E1 := E1) (E2 := E2) (grel := grel) Hin (MemA.mask_img («Σ» := «Σ»)))

@[rocq_alias wsim_mem_cas]
theorem wsim_mem_cas (b : mblock) (ofs : ptrofs)
    (v v_old v_new : val.{g+1}) (succ : Int) (E : iProp «Σ»)
    (msk : emask.{g+1} «Σ»)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (SB.sandbox_body
        (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (MemA.cas («Σ» := «Σ»)), fbody_trivial))) →
    img_msk msk →
    MemA.compare_val v v_old = Vint succ →
    ⊢@{iProp «Σ»} iprop(
    mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp)) v -∗
    E -∗
    (E ==∗ ∃ q0 : Qp, ∃ q1 : Qp,
        ∃ v0 : val.{g+1}, ∃ v1 : val.{g+1},
          MemA.val_r («Σ» := «Σ») v q0 v0 ∗
          MemA.val_r («Σ» := «Σ») v_old q1 v1 ∗
          (MemA.val_r («Σ» := «Σ») v q0 v0 ∗
           MemA.val_r («Σ» := «Σ») v_old q1 v1 ==∗ E)) -∗
    (mem_points_to_singleton («Σ» := «Σ») (b, ofs)
          (DFrac.own (1 : Qp)) (if decide (succ = 1) then v_new else v) -∗
       E -∗
       wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps true
        k_s
        (k_t ((v↑) : Any.t.{g+1}))) -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      grel R_s R_t RR ps pt
      k_s
      (
        x <- mem_call («Σ» := «Σ») MemHdr.cas.{g+1}
          [Vptr (b, ofs), v_old, v_new] ;;
        k_t x)) := by
  intro Hin Hmsk Hcmp
  iintro Hpt HE Hopen K
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass msk
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        rcases Hmsk with ⟨Htake, _⟩
        simp [Htake X] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass msk
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        rcases Hmsk with ⟨_, _, Hassume, _⟩
        simp [Hassume P] }
  have hFspNorm : COptionNorm
      (fsp_some (fspec_to_rel (MemA.cas («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.cas («Σ» := «Σ»)))) := ⟨rfl⟩
  letI : COptionNorm
      (fsp_some (fspec_to_rel (MemA.cas («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.cas («Σ» := «Σ»)))) := hFspNorm
  iapply wsim_inline_tgt
  · exact Hin
  unfold SB.sandbox_body SModTr.trans_fnsem SModTr.HoareFun fsp_some
  dsimp only [Prod.fst, Prod.snd]
  unfold SModTr.takeFSpec SModTr.takeAny SModTr.chooseAny
  unfold SModTr.triggerAssume SModTr.triggerGuarantee
  cNormT
  cForceT ((b, ofs, v, v_old, v_new, succ, E) :
    mblock × ptrofs × val.{g+1} × val.{g+1} × val.{g+1} × Int × iProp «Σ»)
  cForceT ((([Vptr (b, ofs), v_old, v_new] : List val.{g+1})↑) :
    Any.t.{g+1})
  cForcesT
  isplitl [Hpt HE Hopen]
  · unfold MemA.cas fspec_simple fspec_mk
    dsimp
    isplitl []
    · ipure_intro
      rfl
    · isplitl []
      · ipure_intro
        exact ⟨rfl, Hcmp⟩
      · isplitl [Hpt]
        · iexact Hpt
        · isplitl [HE]
          · iexact HE
          · iexact Hopen
  cStepsT
  iintro %vret
  cStepsT
  iintro %ret
  cStepsT
  iintro Hpost
  iunfold MemA.cas, fspec_simple, fspec_mk in Hpost
  icases Hpost with ⟨Hvret, Hpost⟩
  icases Hpost with ⟨Hret, Hpost⟩
  icases Hpost with ⟨HptNew, HEret⟩
  ipure Hvret
  ipure Hret
  have HretV : ret = ((v↑) : Any.t.{g+1}) := by
    exact Hvret.symm.trans Hret
  rw [HretV]
  cStepsT
  have Hif :
      (if decide (succ = 1) then v_new else v) =
        (if succ = 1 then v_new else v) := by
    by_cases h : succ = 1 <;> simp [h]
  ieval (rewrite [Hif]) in K
  ispecialize K $$ [$HptNew]
  iapply K $$ [$HEret]

theorem wsim_mem_cas_int_emp (b : mblock) (ofs : ptrofs)
    (cur old new : Int) (msk : emask.{g+1} «Σ»)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (SB.sandbox_body
        (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (MemA.cas («Σ» := «Σ»)), fbody_trivial))) →
    img_msk msk →
    ⊢@{iProp «Σ»} iprop(
    mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
        (Vint cur) -∗
    (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
          (if cur = old then (Vint new : val.{g+1}) else Vint cur) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps true
        k_s
        (k_t (((Vint cur : val.{g+1})↑) : Any.t.{g+1}))) -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      grel R_s R_t RR ps pt
      k_s
      (
        x <- mem_call («Σ» := «Σ») MemHdr.cas.{g+1}
          [Vptr (b, ofs), Vint old, Vint new] ;;
        k_t x)) := by
  intro Hfind Hmask
  have Hcmp :
      MemA.compare_val (Vint cur : val.{g+1}) (Vint old : val.{g+1}) =
        Vint (if decide (cur = old) then 1 else 0) := by
    unfold MemA.compare_val
    by_cases h : cur = old <;> simp [h]
  iintro Hpt K
  iapply (wsim_mem_cas (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (RR := RR)
    (ps := ps) (pt := pt) (sp := sp)
    (b := b) (ofs := ofs) (v := (Vint cur : val.{g+1}))
    (v_old := (Vint old : val.{g+1})) (v_new := (Vint new : val.{g+1}))
    (succ := if decide (cur = old) then 1 else 0)
    (E := (emp : iProp «Σ»)) (msk := msk) (k_s := k_s) (k_t := k_t)
    (E1 := E1) (E2 := E2) (grel := grel) Hfind Hmask Hcmp) $$ Hpt
  · iemp_intro
  · iintro _
    iintro !>
    iexists (1 : Qp)
    iexists (1 : Qp)
    iexists (Vundef : val.{g+1})
    iexists (Vundef : val.{g+1})
    unfold MemA.val_r
    dsimp
    isplit
    · ipure_intro
      trivial
    · isplit
      · ipure_intro
        trivial
      · iintro _
        iintro !>
        iemp_intro
  · iintro HptNew
    iintro _
    ieval (simp) in HptNew
    iapply K
    iexact HptNew

theorem wsim_mem_cas_int_emp_memA (b : mblock) (ofs : ptrofs)
    (cur old new : Int)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    ⊢@{iProp «Σ»} iprop(
    ⌜PartialMap.get? fl_t (fname.funid (fn_name MemHdr.cas.{g+1})) =
      some (SB.sandbox_body
        (MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (MemA.cas («Σ» := «Σ»)), fbody_trivial)))⌝ -∗
    mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
        (Vint cur) -∗
    (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
          (if cur = old then (Vint new : val.{g+1}) else Vint cur) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps true
        k_s
        (k_t (((Vint cur : val.{g+1})↑) : Any.t.{g+1}))) -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      grel R_s R_t RR ps pt
      k_s
      (
        x <- mem_call («Σ» := «Σ») MemHdr.cas.{g+1}
          [Vptr (b, ofs), Vint old, Vint new] ;;
        k_t x)) := by
  iintro %Hfind
  iapply (wsim_mem_cas_int_emp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (τ := τ) (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (RR := RR)
    (ps := ps) (pt := pt) (sp := sp)
    (b := b) (ofs := ofs) (cur := cur) (old := old) (new := new)
    (msk := MemA.mask («Σ» := «Σ»)) (k_s := k_s) (k_t := k_t)
    (E1 := E1) (E2 := E2) (grel := grel)
    Hfind (MemA.mask_img («Σ» := «Σ»)))

@[rocq_alias wsim_mem_cmp]
theorem wsim_mem_cmp (v1 v2 : val.{g+1}) (succ : Int) (E : iProp «Σ»)
    (msk : emask.{g+1} «Σ»)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name MemHdr.cmp.{g+1})) =
      some (SB.sandbox_body
        (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (MemA.cmp («Σ» := «Σ»)), fbody_trivial))) →
    img_msk msk →
    MemA.compare_val v1 v2 = Vint succ →
    ⊢@{iProp «Σ»} iprop(
    E -∗
    (E ==∗ ∃ q0 : Qp, ∃ q1 : Qp,
        ∃ v1' : val.{g+1}, ∃ v2' : val.{g+1},
          MemA.val_r («Σ» := «Σ») v1 q0 v1' ∗
          MemA.val_r («Σ» := «Σ») v2 q1 v2' ∗
          (MemA.val_r («Σ» := «Σ») v1 q0 v1' ∗
           MemA.val_r («Σ» := «Σ») v2 q1 v2' ==∗ E)) -∗
    (E -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps true
        k_s
        (k_t (((Vint succ : val.{g+1})↑) : Any.t.{g+1}))) -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      grel R_s R_t RR ps pt
      k_s
      (
        x <- mem_call («Σ» := «Σ») MemHdr.cmp.{g+1} [v1, v2] ;;
        k_t x)) := by
  intro Hin Hmsk Hcmp
  iintro HE Hopen K
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass msk
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        rcases Hmsk with ⟨Htake, _⟩
        simp [Htake X] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass msk
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        rcases Hmsk with ⟨_, _, Hassume, _⟩
        simp [Hassume P] }
  have hFspNorm : COptionNorm
      (fsp_some (fspec_to_rel (MemA.cmp («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.cmp («Σ» := «Σ»)))) := ⟨rfl⟩
  letI : COptionNorm
      (fsp_some (fspec_to_rel (MemA.cmp («Σ» := «Σ»))))
      (some (fspec_to_rel (MemA.cmp («Σ» := «Σ»)))) := hFspNorm
  iapply wsim_inline_tgt
  · exact Hin
  unfold SB.sandbox_body SModTr.trans_fnsem SModTr.HoareFun fsp_some
  dsimp only [Prod.fst, Prod.snd]
  unfold SModTr.takeFSpec SModTr.takeAny SModTr.chooseAny
  unfold SModTr.triggerAssume SModTr.triggerGuarantee
  cNormT
  cForceT ((v1, v2, succ, E) :
    val.{g+1} × val.{g+1} × Int × iProp «Σ»)
  cForceT ((([v1, v2] : List val.{g+1})↑) : Any.t.{g+1})
  cForcesT
  isplitl [HE Hopen]
  · unfold MemA.cmp fspec_simple fspec_mk
    dsimp
    isplitl []
    · ipure_intro
      rfl
    · isplitl []
      · ipure_intro
        exact ⟨rfl, Hcmp⟩
      · isplitl [HE]
        · iexact HE
        · iexact Hopen
  cStepsT
  iintro %vret
  cStepsT
  iintro %ret
  cStepsT
  iintro Hpost
  iunfold MemA.cmp, fspec_simple, fspec_mk in Hpost
  icases Hpost with ⟨Hvret, Hpost⟩
  icases Hpost with ⟨Hret, HEret⟩
  ipure Hvret
  ipure Hret
  have HretSucc :
      ret = (((Vint succ : val.{g+1})↑) : Any.t.{g+1}) := by
    exact Hvret.symm.trans Hret
  rw [HretSucc]
  cStepsT
  iapply K
  iexact HEret

@[rocq_alias wsim_mem_cmp_int]
theorem wsim_mem_cmp_int (n1 n2 : Int) (msk : emask.{g+1} «Σ»)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name MemHdr.cmp.{g+1})) =
      some (SB.sandbox_body
        (msk, SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
          (fsp_some (MemA.cmp («Σ» := «Σ»)), fbody_trivial))) →
    img_msk msk →
    ⊢@{iProp «Σ»} iprop(
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
        grel R_s R_t RR ps true
        k_s
        (
          k_t (((Vint (if decide (n1 = n2) then 1 else 0) : val.{g+1})↑) :
            Any.t.{g+1})) -∗
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      grel R_s R_t RR ps pt
      k_s
      (
        x <- mem_call («Σ» := «Σ») MemHdr.cmp.{g+1} [Vint n1, Vint n2] ;;
        k_t x)) := by
  intro Hin Hmsk
  have Hcmp :
      MemA.compare_val (Vint n1 : val.{g+1}) (Vint n2 : val.{g+1}) =
        Vint (if decide (n1 = n2) then 1 else 0) := by
    unfold MemA.compare_val
    by_cases h : n1 = n2 <;> simp [h]
  iintro K
  iapply (wsim_mem_cmp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (RR := RR) (ps := ps) (pt := pt)
    (sp := sp) (v1 := (Vint n1 : val.{g+1}))
    (v2 := (Vint n2 : val.{g+1}))
    (succ := if decide (n1 = n2) then 1 else 0)
    (E := (emp : iProp «Σ»)) (msk := msk) (k_s := k_s) (k_t := k_t)
    (E1 := E1) (E2 := E2) (grel := grel))
  · exact Hin
  · exact Hmsk
  · exact Hcmp
  · iemp_intro
  · iintro _
    iintro !>
    iexists (1 : Qp)
    iexists (1 : Qp)
    iexists (Vundef : val.{g+1})
    iexists (Vundef : val.{g+1})
    unfold MemA.val_r
    dsimp
    isplit
    · ipure_intro
      trivial
    · isplit
      · ipure_intro
        trivial
      · iintro _
        iintro !>
        iemp_intro
  · iintro _
    iexact K

public meta section

open Lean Elab Tactic Meta

def memoryLookupMap? (target : Expr) : TacticM (Option Expr) := do
  let target ← instantiateMVars target
  let target := target.consumeMData
  unless target.getAppFn.constName? == some ``Eq do
    return none
  let eqArgs := target.getAppArgs
  unless 2 ≤ eqArgs.size do
    return none
  let lhs := eqArgs[eqArgs.size - 2]!.consumeMData
  unless lhs.getAppFn.constName? == some ``PartialMap.get? do
    return none
  let lookupArgs := lhs.getAppArgs
  unless 2 ≤ lookupArgs.size do
    return none
  return some lookupArgs[lookupArgs.size - 2]!

partial def memoryModuleFromFl? (fl : Expr) (fuel : Nat := 12) :
    TacticM (Option Expr) := do
  let fl ← instantiateMVars fl
  let fl := fl.consumeMData
  let head := fl.getAppFn.constName?
  let args := fl.getAppArgs
  if head == some ``sandbox_fnsemmap then
    if h : args.isEmpty then
      return none
    let fnsems ← exposeReducibleHeadUntil [``Mod.fnsems] args[args.size - 1]!
    let fnsems := fnsems.consumeMData
    unless fnsems.getAppFn.constName? == some ``Mod.fnsems do
      return none
    let fnsemArgs := fnsems.getAppArgs
    if h : fnsemArgs.isEmpty then
      return none
    else
      return some fnsemArgs[fnsemArgs.size - 1]!
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      match (← withTransparency .reducible <| unfoldDefinition? fl) with
      | some fl' => memoryModuleFromFl? fl' fuel
      | none => return none

def memoryFindWfProof (m : Expr) : TacticM Expr := do
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let ty ← instantiateMVars decl.type
      let ty ← exposeReducibleHeadUntil [``Mod.wf] ty
      let ty := ty.consumeMData
      if ty.getAppFn.constName? == some ``Mod.wf then
        let args := ty.getAppArgs
        if h : 0 < args.size then
          let saved ← saveState
          if ← isDefEq args[args.size - 1]! m then
            return decl.toExpr
          saved.restore
  throwError "memory tactic: no `Mod.wf` proof for the target module"

def memoryTrySolveLookupLeaf (goal : MVarId) : TacticM Bool := do
  let originalGoals ← getGoals
  let saved ← saveState
  try
    setGoals [goal]
    evalTactic (← `(tactic|
      (first
       | rfl
       | (rw [sandbox_fnsemmap_lookup]; _cStart_simpl_map; try rfl))))
    let remaining ← getUnsolvedGoals
    if remaining.isEmpty then
      setGoals originalGoals
      return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- The memory rules leave the specmap as a metavariable. Linked-module
search instantiates it from the concrete leaf under an extension. -/
def memorySolveLookupGoal (goal : MVarId) : TacticM Unit :=
  goal.withContext do
    let some fl ← memoryLookupMap? (← goal.getType) |
      throwError "memory tactic: expected a function lookup goal"
    -- Coq: first [eassumption | ...]
    if ← tryTactic goal.assumption then return
    -- Concrete targets use the existing linked-module search.
    if let some m ← memoryModuleFromFl? fl then
      let hwf ← memoryFindWfProof m
      return ← solveSandboxFnsemLookup goal m hwf memoryTrySolveLookupLeaf 32
    -- Coq: solve [eauto with inline_cond] before SUB : ?fl0 ⊆ ?fl.
    -- Both hints can backtrack if the smaller map lacks the memory call.
    for isExt in [true, false] do
      for id in (← getLCtx).getFVarIds.reverse do
        if (← id.getDecl).isImplementationDetail then continue
        let ty ← instantiateMVars (← id.getType)
        let some (sm, lg, sub) ← Lookup.transport? ty (mkFVar id) isExt | continue
        -- Coq: first [constr_eq fl0 fl; fail 1 | idtac]
        unless lg == fl && sm != fl do continue
        let some m ← memoryModuleFromFl? sm | continue
        if ← tryTactic (do
          let hwf ← memoryFindWfProof m
          let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).eq? | failure
          let lookup ← mkAppM ``PartialMap.get? #[sm, lhs.appArg!]
          let child ← mkFreshExprSyntheticOpaqueMVar (← mkEq lookup rhs)
          solveSandboxFnsemLookup child.mvarId! m hwf memoryTrySolveLookupLeaf 32
          -- Coq: eapply (lookup_weaken fl0 fl fn); [prove_inline_cond | exact SUB]
          let proof ← mkAppM ``Iris.Std.lookup_weaken #[child, sub]
          unless ← goal.checkedAssign proof do failure) then return
    -- Coq: prove_inline_cond on symbolic maps without a concrete memory leaf.
    Lookup.proveInlineCond goal

structure MemoryWsimArgs where
  Γ : Expr
  «Σ» : Expr
  α : Expr
  β : Expr
  fl_s : Expr
  fl_t : Expr
  Ist : Expr
  E1 : Expr
  E2 : Expr
  grel : Expr
  R_s : Expr
  R_t : Expr
  RR : Expr
  ps : Expr
  pt : Expr
  k_s : Expr
  k_t : Expr
  callFn : Expr
  boxedCallArgs : Expr

structure MemoryPointstoArgs where
  b : Expr
  ofs : Expr
  q : Expr
  v : Expr

def memoryPair? (e : Expr) : TacticM (Option (Expr × Expr)) := do
  let e ← exposeReducibleHeadUntil [``Prod.mk] e
  let e := e.consumeMData
  unless e.getAppFn.constName? == some ``Prod.mk do
    return none
  let args := e.getAppArgs
  unless 2 ≤ args.size do
    return none
  return some (args[args.size - 2]!, args[args.size - 1]!)

partial def memoryCallEvent? (e : Expr) (fuel : Nat := 8) :
    TacticM (Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  let args := e.getAppArgs
  if e.getAppFn.constName? == some ``callE.Call then
    if h : args.size < 2 then
      return none
    else
      return some (args[args.size - 2]!, args[args.size - 1]!)
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      if h : args.isEmpty then
        return none
      else
        memoryCallEvent? args[args.size - 1]! fuel

def memoryHeadCall? (callTree : Expr) : TacticM (Option (Expr × Expr)) := do
  let callTree ← exposeReducibleHeadUntil [``itreeS.trigger, ``ITree.trigger] callTree
  let callTree := callTree.consumeMData
  let head := callTree.getAppFn.constName?
  unless head == some ``itreeS.trigger || head == some ``ITree.trigger do
    return none
  let args := callTree.getAppArgs
  if h : args.isEmpty then
    return none
  else
    memoryCallEvent? args[args.size - 1]!

def memoryTargetCall? (program : Expr) :
    TacticM (Option (Expr × Expr × Expr)) := do
  let program ← exposeReducibleHeadUntil [``msim_call_tgt, ``ITree.bind] program
  let program := program.consumeMData
  let args := program.getAppArgs
  if program.getAppFn.constName? == some ``msim_call_tgt then
    if h : args.size < 3 then
      return none
    else
      return some
        (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)
  unless program.getAppFn.constName? == some ``ITree.bind do
    return none
  if h : args.size < 2 then
    return none
  let callTree := args[args.size - 2]!
  let k := args[args.size - 1]!
  let some (callFn, boxedCallArgs) ← memoryHeadCall? callTree | return none
  return some (callFn, boxedCallArgs, k)

partial def memoryParseList? (e : Expr) (fuel : Nat := 16) :
    TacticM (Option (Array Expr)) := do
  let e ← exposeReducibleHeadUntil [``List.nil, ``List.cons] e fuel
  let e := e.consumeMData
  let args := e.getAppArgs
  if e.getAppFn.constName? == some ``List.nil then
    return some #[]
  unless e.getAppFn.constName? == some ``List.cons do
    return none
  unless 2 ≤ args.size do
    return none
  let some tail ← memoryParseList? args[args.size - 1]! fuel |
    return none
  return some (#[args[args.size - 2]!] ++ tail)

def memoryCallArgs? (boxedCallArgs : Expr) : TacticM (Option (Array Expr)) := do
  let boxed ← exposeReducibleHeadUntil [``Any.upcast] boxedCallArgs
  let boxed := boxed.consumeMData
  unless boxed.getAppFn.constName? == some ``Any.upcast do
    return none
  let boxedArgs := boxed.getAppArgs
  if h : boxedArgs.isEmpty then
    return none
  memoryParseList? boxedArgs[boxedArgs.size - 1]!

def memoryParseWsim? (goal : Expr) : TacticM (Option MemoryWsimArgs) := do
  let goal ← instantiateMVars goal
  let goal := goal.consumeMData
  let head := goal.getAppFn.constName?
  unless head == some cNormWsimName || head == some cNormWsimDefName do
    return none
  let args := goal.getAppArgs
  unless 12 ≤ args.size do
    return none
  let explicit := args.size - 12
  unless 4 ≤ explicit do
    return none
  let some (E1, E2) ← memoryPair? args[explicit + 3]! | return none
  let k_s := args[explicit + 10]!
  let program_tgt := args[explicit + 11]!
  let some (callFn, boxedCallArgs, k_t) ← memoryTargetCall? program_tgt |
    return none
  return some {
    Γ := args[0]!
    «Σ» := args[1]!
    α := args[2]!
    β := args[3]!
    fl_s := args[explicit]!
    fl_t := args[explicit + 1]!
    Ist := args[explicit + 2]!
    E1
    E2
    grel := args[explicit + 4]!
    R_s := args[explicit + 5]!
    R_t := args[explicit + 6]!
    RR := args[explicit + 7]!
    ps := args[explicit + 8]!
    pt := args[explicit + 9]!
    k_s
    k_t
    callFn
    boxedCallArgs
  }

def memoryParsePointsto? (ty : Expr) : TacticM (Option MemoryPointstoArgs) := do
  let ty ← exposeReducibleHeadUntil [``mem_points_to_singleton] ty
  let ty := ty.consumeMData
  unless ty.getAppFn.constName? == some ``mem_points_to_singleton do
    return none
  let args := ty.getAppArgs
  unless 3 ≤ args.size do
    return none
  let loc := args[args.size - 3]!
  let frac ← exposeReducibleHeadUntil [``Iris.Discrete.DFrac.own] args[args.size - 2]!
  let frac := frac.consumeMData
  unless frac.getAppFn.constName? == some ``Iris.Discrete.DFrac.own do
    return none
  let fracArgs := frac.getAppArgs
  unless 1 ≤ fracArgs.size do
    return none
  /- Points-to locations are commonly concrete pairs.  Preserve their two
  components directly when possible: specializing a rule with the fvars is
  both more robust and closer to the call arguments than retaining projections
  such as `Prod.fst (b, ofs)`. -/
  let (b, ofs) ←
    match ← memoryPair? loc with
    | some pair => pure pair
    | none => do
        let b ← mkAppM ``Prod.fst #[loc]
        let ofs ← mkAppM ``Prod.snd #[loc]
        pure (b, ofs)
  return some {
    b
    ofs
    q := fracArgs[fracArgs.size - 1]!
    v := args[args.size - 1]!
  }

def memoryIntValue? (v : Expr) : TacticM (Option Expr) := do
  let v ← exposeReducibleHeadUntil [``Vint] v
  let v := v.consumeMData
  unless v.getAppFn.constName? == some ``Vint do
    return none
  let args := v.getAppArgs
  if h : args.isEmpty then
    return none
  else
    return some args[args.size - 1]!

def memoryAssignNamed (params : Array Expr) (values : List (Name × Expr)) :
    TacticM Unit := do
  for (name, value) in values do
    let mut found := false
    for param in params do
      let mvar := param.mvarId!
      let decl ← mvar.getDecl
      if decl.userName == name then
        found := true
        mvar.assign value
    unless found do
      throwError "memory tactic: rule parameter `{name}` was not found"

def memoryAssertSpecializedRule (rule : Name) (h : Ident)
    (cas : Bool) : TacticM Ident := do
  let main ← getMainGoal
  let (proofModeGoal, irisGoal) ← Iris.ProofMode.startProofMode main
  let some wsimArgs ← memoryParseWsim? irisGoal.goal |
    throwError "memory tactic: expected a `wsim` goal"
  let some (_, hTy) := irisGoal.hyps.find? h.getId |
    throwError "memory tactic: unknown Iris hypothesis `{h.getId}`"
  let some ptArgs ← memoryParsePointsto? hTy |
    throwError "memory tactic: `{h.getId}` is not a points-to hypothesis"
  let sig ← mkConstWithFreshMVarLevels (if cas then ``MemHdr.cas else ``MemHdr.load)
  let expectedFn ← mkAppM ``fn_name #[sig]
  let saved ← saveState
  let fnMatches ← isDefEq wsimArgs.callFn expectedFn
  saved.restore
  unless fnMatches do
    throwError "memory tactic: the target program does not start with the expected memory call"
  let mut values : List (Name × Expr) := [
    (Name.mkSimple "Γ", wsimArgs.Γ), (Name.mkSimple "Σ", wsimArgs.«Σ»),
    (Name.mkSimple "α", wsimArgs.α), (Name.mkSimple "β", wsimArgs.β),
    (Name.mkSimple "fl_s", wsimArgs.fl_s), (Name.mkSimple "fl_t", wsimArgs.fl_t),
    (Name.mkSimple "Ist", wsimArgs.Ist), (Name.mkSimple "R_s", wsimArgs.R_s),
    (Name.mkSimple "R_t", wsimArgs.R_t), (Name.mkSimple "RR", wsimArgs.RR),
    (Name.mkSimple "ps", wsimArgs.ps), (Name.mkSimple "pt", wsimArgs.pt),
    (Name.mkSimple "k_s", wsimArgs.k_s), (Name.mkSimple "k_t", wsimArgs.k_t),
    (Name.mkSimple "E1", wsimArgs.E1),
    (Name.mkSimple "E2", wsimArgs.E2), (Name.mkSimple "grel", wsimArgs.grel),
    (Name.mkSimple "b", ptArgs.b), (Name.mkSimple "ofs", ptArgs.ofs)]
  if cas then
    let some cur ← memoryIntValue? ptArgs.v |
      throwError "mCas: the selected points-to value is not an integer"
    let some callArgs ← memoryCallArgs? wsimArgs.boxedCallArgs |
      throwError "mCas: could not recover the call arguments"
    unless callArgs.size = 3 do
      throwError "mCas: expected three call arguments"
    let some old ← memoryIntValue? callArgs[1]! |
      throwError "mCas: the expected value is not an integer"
    let some new ← memoryIntValue? callArgs[2]! |
      throwError "mCas: the new value is not an integer"
    values := (Name.mkSimple "cur", cur) :: (Name.mkSimple "old", old) ::
      (Name.mkSimple "new", new) :: values
  else
    values := (Name.mkSimple "q", ptArgs.q) ::
      (Name.mkSimple "v", ptArgs.v) :: values
  let ruleConst ← mkConstWithFreshMVarLevels rule
  let ⟨params, _, ruleType⟩ ← forallMetaTelescope (← inferType ruleConst)
  memoryAssignNamed params values
  let proof := mkAppN ruleConst params
  let ruleType ← instantiateMVars ruleType
  let ruleName ← mkFreshUserName `_memoryRule
  let asserted ← proofModeGoal.assert ruleName ruleType proof
  let (_, newGoal) ← asserted.intro1P
  replaceMainGoal [newGoal]
  return mkIdent ruleName

def memoryGoalHasExposedCall : TacticM Bool := do
  let saved ← saveState
  try
    let main ← getMainGoal
    let (_, irisGoal) ← Iris.ProofMode.startProofMode main
    let exposed := (← memoryParseWsim? irisGoal.goal).isSome
    saved.restore
    return exposed
  catch _ =>
    saved.restore
    return false

def memoryExposeTargetCall : TacticM Unit := do
  -- Direct arm: canonical calls avoid all program normalization.
  if ← memoryGoalHasExposedCall then
    return
  -- Administrative arm: `cStepsT` stops at the first registered target event.
  evalTactic (← `(tactic| cStepsT))
  unless ← memoryGoalHasExposedCall do
    throwError "memory tactic: target normalization did not expose a head call"

syntax (name := mLoad) "mLoad " ident : tactic
syntax (name := mLoadAs) "mLoad " ident " as " ident : tactic
syntax (name := mCas) "mCas " ident : tactic
syntax (name := mCasAs) "mCas " ident " as " ident : tactic

def evalMemoryRule (rule : Name) (h hNew : Ident) (cas : Bool) :
    TacticM Unit := do
  let saved ← saveState
  try
    let main :: rest ← getUnsolvedGoals |
      throwError "memory tactic: no goals"
    setGoals [main]
    memoryExposeTargetCall
    let ruleId ← memoryAssertSpecializedRule rule h cas
    evalTactic (← `(tactic| iapply $ruleId:ident $$ %?_ $h:ident))
    let produced ← getUnsolvedGoals
    let mut lookupGoal? : Option MVarId := none
    for goal in produced do
      if (← memoryLookupMap? (← goal.getType)).isSome then
        lookupGoal? := some goal
    let some lookupGoal := lookupGoal? |
      throwError "memory tactic: application did not produce a lookup goal"
    memorySolveLookupGoal lookupGoal
    let mut candidates := #[]
    for goal in produced do
      unless ← goal.isAssignedOrDelayedAssigned do
        candidates := candidates.push goal
    let #[continuationGoal] := candidates |
      throwError "memory tactic: expected one continuation goal, found {candidates.size}"
    setGoals [continuationGoal]
    evalTactic (← `(tactic| iintro $hNew:ident))
    let continuationGoals ← getUnsolvedGoals
    setGoals (continuationGoals ++ rest)
  catch ex =>
    saved.restore
    throw ex

elab_rules : tactic
  -- Coq: `mLoad`; Lean keeps the selected resource under the same name.
  | `(tactic| mLoad $h:ident) =>
      evalMemoryRule ``MemTactics.wsim_mem_load_memA h h false
  -- Lean naming extension of Coq `mLoad`.
  | `(tactic| mLoad $h:ident as $hNew:ident) =>
      evalMemoryRule ``MemTactics.wsim_mem_load_memA h hNew false
  -- Coq: `mCas`; this first port covers its integer/full-fraction/emp branch.
  | `(tactic| mCas $h:ident) =>
      evalMemoryRule ``MemTactics.wsim_mem_cas_int_emp_memA h h true
  -- Lean naming extension of the covered Coq `mCas` branch.
  | `(tactic| mCas $h:ident as $hNew:ident) =>
      evalMemoryRule ``MemTactics.wsim_mem_cas_int_emp_memA h hNew true

end

end MemTactics

end

end CRIS
