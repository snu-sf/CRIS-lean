/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Mem.MemTactics

@[expose] public section

/-! # Focused regression tests for memory simulation tactics -/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedTactic false

noncomputable section

namespace MemTacticsTest

universe g rs rt

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [memGS «Σ»] [stateGS «Σ»]

variable (sp : specmap.{g+1} «Σ»)

noncomputable abbrev nestedMemA : Mod.t.{g+1} «Σ» :=
  Mod.empty.{g+1} «Σ» ★
    (Mod.empty.{g+1} «Σ» ★
      MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp)

variable (fl_s : GMap fname (fbody.{g+1} «Σ»))
variable (Ist : iProp «Σ»)
variable {R_s : Type rs} {R_t : Type rt}
variable (RR : retr_type.{g+1,rs,rt} «Σ» R_s R_t)
variable (ps pt : Bool)
variable (k_s : itree (crisE.{g+1} «Σ») R_s)
variable (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
variable (E1 E2 : CoPset)
variable (grel : isim_rel.{g+1,rs,rt} «Σ»)

example (fn : String) (arg : Any.t.{g+1}) :
    CProgNormT
      (SModTr.HoareCall («Σ» := «Σ»)
        (PartialMap.get?
          (M := fun V => Std.ExtTreeMap fname V compare)
          (K := fname)
          (Std.ExtTreeMap.empty :
            Std.ExtTreeMap fname (fspec_rel.{g+1} «Σ») compare)
          (fname.funid fn))
        none fn arg)
      (trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (callE.Call fn arg)) := by
  infer_instance

-- Pins administrative call exposure, wrong-head rollback, and lookup through
-- two right links.
example (Hwf : Mod.wf (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp))
    (b : mblock) (ofs : ptrofs) (q : Qp) (v : val.{g+1}) :
    iprop(
      mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v ∗
      (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s
          (sandbox_fnsemmap (Mod.fnsems
            (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
          Ist (E1, E2) grel R_s R_t RR ps true
          k_s
          (k_t ((v↑) : Any.t.{g+1})))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s
      (sandbox_fnsemmap (Mod.fnsems
        (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      Ist (E1, E2) grel R_s R_t RR ps pt
      k_s
      (x <- MemTactics.mem_call («Σ» := «Σ») MemHdr.load.{g+1}
        [Vptr (b, ofs)] ;;
      k_t x) := by
  iintro ⟨Hpt, K⟩
  fail_if_success mCas Hpt
  mLoad Hpt
  cStepsT
  iapply K
  iexact Hpt

-- A lookup on an abstract target fails until the extension is exposed.
-- Failure must also restore the original points-to hypothesis.
example (Hwf : Mod.wf (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp))
    (ctx : contextuality) (fl_t : GMap fname (fbody.{g+1} «Σ»))
    (EXTT : ISim.fnsem_ext ctx
      (sandbox_fnsemmap (Mod.fnsems
        (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp))) fl_t)
    (b : mblock) (ofs : ptrofs) (q : Qp) (v : val.{g+1}) :
    iprop(
      mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v ∗
      (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
          Ist (E1, E2) grel R_s R_t RR ps true
          k_s
          (k_t ((v↑) : Any.t.{g+1})))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
      Ist (E1, E2) grel R_s R_t RR ps pt
      k_s
      (x <- MemTactics.mem_call («Σ» := «Σ») MemHdr.load.{g+1}
        [Vptr (b, ofs)] ;;
      k_t x) := by
  iintro ⟨Hpt, K⟩
  fail_if_success (clear EXTT; mLoad Hpt)
  mLoad Hpt
  cStepsT
  iapply K
  iexact Hpt

-- A direct lookup assumption suffices without a module or wf proof.
-- Also pins the requested resource renaming in `mLoad H as Hnew`.
example (fl_t : GMap fname (fbody.{g+1} «Σ»))
    (Hlookup : PartialMap.get? fl_t (fname.funid (fn_name MemHdr.load.{g+1})) =
      some (SB.sandbox_body
        (MemA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (MemA.load («Σ» := «Σ»)), fbody_trivial))))
    (b : mblock) (ofs : ptrofs) (q : Qp) (v : val.{g+1}) :
    iprop(
      mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v ∗
      (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
          Ist (E1, E2) grel R_s R_t RR ps true
          k_s
          (k_t ((v↑) : Any.t.{g+1})))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
      Ist (E1, E2) grel R_s R_t RR ps pt
      k_s
      (x <- MemTactics.mem_call («Σ» := «Σ») MemHdr.load.{g+1}
        [Vptr (b, ofs)] ;;
      k_t x) := by
  iintro ⟨Hpt, K⟩
  unfold MemTactics.mem_call
  mLoad Hpt as Hloaded
  iapply K
  iexact Hloaded

-- Pins the `mCas H` arm and checks that the same name denotes the updated cell.
example (Hwf : Mod.wf (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp))
    (b : mblock) (ofs : ptrofs) (cur old new : Int) :
    iprop(
      mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
        (Vint cur) ∗
      (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
          (if cur = old then (Vint new : val.{g+1}) else Vint cur) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s
          (sandbox_fnsemmap (Mod.fnsems
            (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
          Ist (E1, E2) grel R_s R_t RR ps true
          k_s
          (k_t (((Vint cur : val.{g+1})↑) : Any.t.{g+1})))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s
      (sandbox_fnsemmap (Mod.fnsems
        (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp)))
      Ist (E1, E2) grel R_s R_t RR ps pt
      k_s
      (x <- MemTactics.mem_call («Σ» := «Σ») MemHdr.cas.{g+1}
        [Vptr (b, ofs), Vint old, Vint new] ;;
      k_t x) := by
  iintro ⟨Hpt, K⟩
  unfold MemTactics.mem_call
  mCas Hpt
  iapply K
  iexact Hpt

-- Pins the `mCas H as Hnew` arm under an ordinary submap (no fnsem_ext)
-- and exposes the updated cell under a fresh name.
example (Hwf : Mod.wf (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp))
    (fl_t : GMap fname (fbody.{g+1} «Σ»))
    (SUB : sandbox_fnsemmap (Mod.fnsems
      (nestedMemA (Γ := Γ) (α := α) (β := β) (τ := τ) sp)) ⊆ fl_t)
    (b : mblock) (ofs : ptrofs) (cur old new : Int) :
    iprop(
      mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
        (Vint cur) ∗
      (mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own (1 : Qp))
          (if cur = old then (Vint new : val.{g+1}) else Vint cur) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
          Ist (E1, E2) grel R_s R_t RR ps true
          k_s
          (k_t (((Vint cur : val.{g+1})↑) : Any.t.{g+1})))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t
      Ist (E1, E2) grel R_s R_t RR ps pt
      k_s
      (x <- MemTactics.mem_call («Σ» := «Σ») MemHdr.cas.{g+1}
        [Vptr (b, ofs), Vint old, Vint new] ;;
      k_t x) := by
  iintro ⟨Hpt, K⟩
  unfold MemTactics.mem_call
  mCas Hpt as Hupdated
  iapply K
  iexact Hupdated

end MemTacticsTest

end
end CRIS
