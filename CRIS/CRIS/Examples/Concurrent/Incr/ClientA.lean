/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Incr.IncrHeader
public import CRIS.Examples.Concurrent.ZR
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Library.Scheduler.SchA
public import CRIS.IrisCompat.Algebra.Lib.FracAuth
public import CRIS.IrisCompat.Algebra.Numbers
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract increment client module

Lean port of `concurrent/incr/ClientA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode Iris.Discrete.FracAuth
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

noncomputable section

/-! ## Increment-client resource algebra -/

abbrev IncrInnerRA.{g} : Type g :=
  Iris.Discrete.FracAuth.FracAuth (F := Qp) (A := ZR.{g})

abbrev IncrRA.{g} : Type (g+1) := ULift.{g+1,g} IncrInnerRA.{g}

noncomputable instance instUCMRAIncrRA : UCMRA IncrRA.{g} :=
  inferInstance

@[rocq_alias incrG]
class incrG.{g} («Σ» : GRA.{g+1}) where
  incr_inG : inG IncrRA.{g} «Σ»

attribute [reducible, instance] incrG.incr_inG

@[reducible, rocq_alias incrΓ]
noncomputable def incrΓ.{g} : HRA.{g+1} where
  len := 1
  lookup _ := ⟨IncrRA.{g}, inferInstance⟩

@[reducible]
noncomputable def «incrΣ».{g} : GRA.{g+1} where
  len := 1
  lookup _ := ⟨IncrRA.{g}, inferInstance⟩

@[rocq_alias subG_incrG]
instance subG_incrG.{g} («Σ» : GRA.{g+1}) [subG «incrΣ».{g} «Σ»] :
    incrG «Σ» where
  incr_inG := inG_ofSubGIndex («Σ₁» := «incrΣ».{g}) («Σ₂» := «Σ») 0

noncomputable instance inGΓ_incr {Γ : HRA.{g+1}} [IG : incrG Γ.toGRA] :
    inG IncrRA.{g} Γ.toGRA :=
  IG.incr_inG

@[reducible]
noncomputable def subHG_incrG {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    (IG : incrG Γ.toGRA) : incrG «Σ» where
  incr_inG := by
    let _ : inG IncrRA.{g} Γ.toGRA := IG.incr_inG
    exact in_subG_general Γ «Σ» (M := IncrRA.{g})

namespace ClientA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [schGS Γ «Σ» α]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [incrG Γ.toGRA]

@[rocq_alias ClientA.counter]
def counter (γ : GName) (q : Qp) (v : ZR.{g+1}) : iProp «Σ» := by
  letI : incrG «Σ» :=
    subHG_incrG (Γ := Γ) («Σ» := «Σ») (inferInstance : incrG Γ.toGRA)
  exact own (A := IncrRA.{g+1}) γ
    (ULift.up (◯F{q} v : IncrInnerRA.{g+1}))

@[rocq_alias ClientA.syn_incr_own]
def syn_incr_own {n : level} (γ : GName) (r : IncrRA.{g+1}) : GTerm.t α n :=
  let _ : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := IncrRA.{g+1}) (INM := inGΓ_incr (Γ := Γ)) γ r

instance incr_own_red {n : level} (γ : GName) (r : IncrRA.{g+1}) :
    SLRed n (syn_incr_own (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) (n := n) γ r)
      (let _ : incrG «Σ» :=
        subHG_incrG (Γ := Γ) («Σ» := «Σ»)
          (inferInstance : incrG Γ.toGRA)
       (own γ r : iProp «Σ»)) where
  sl_red := by
    letI : SPropiProp.synG Γ α :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
    letI : SPropiProp.semG Γ α «Σ» β :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := IncrRA.{g+1}) (INM := inGΓ_incr (Γ := Γ)) n γ r).sl_red
    unfold syn_incr_own subHG_incrG
    exact h

@[rocq_alias ClientA.counter_syn]
def counter_syn {n : level} (γ : GName) (q : Qp) (v : ZR.{g+1}) : GTerm.t α n :=
  syn_incr_own (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (n := n) γ (ULift.up (◯F{q} v : IncrInnerRA.{g+1}))

@[rocq_alias ClientA.counter_auth]
def counter_auth (γ : GName) (v : ZR.{g+1}) : iProp «Σ» := by
  letI : incrG «Σ» :=
    subHG_incrG (Γ := Γ) («Σ» := «Σ») (inferInstance : incrG Γ.toGRA)
  exact own (A := IncrRA.{g+1}) γ
    (ULift.up (●F v : IncrInnerRA.{g+1}))

@[rocq_alias ClientA.syn_ccounter]
def syn_ccounter {n : level} (γ : GName) (bofs : mblock × ptrofs) : GTerm.t α n :=
  let _ : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT Z.{g+1})
    (fun v =>
      SPropBi.syn_sep (τ := τ)
        (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
          bofs (DFrac.own (1 : Qp)) (Vint v.down.down))
        (syn_incr_own (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) (n := n) γ
          (ULift.up
            (●F (zOfInt v.down.down : ZR.{g+1}) : IncrInnerRA.{g+1}))))

@[rocq_alias ClientA.ccounter]
def ccounter (γ : GName) (bofs : mblock × ptrofs) : iProp «Σ» := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  letI : incrG «Σ» :=
    subHG_incrG (Γ := Γ) («Σ» := «Σ») (inferInstance : incrG Γ.toGRA)
  exact iprop(∃ v : ZR.{g+1},
    mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp)) (Vint v.down) ∗
    own (A := IncrRA.{g+1}) γ
      (ULift.up (●F v : IncrInnerRA.{g+1})))

@[rocq_alias ClientA.slred_ccounter]
instance slred_ccounter (n : level) (γ : GName) (bofs : mblock × ptrofs) :
    SLRed n
      (syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (n := n) γ bofs)
      (ccounter (Γ := Γ) («Σ» := «Σ») γ bofs) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  letI : incrG «Σ» :=
    subHG_incrG (Γ := Γ) («Σ» := «Σ») (inferInstance : incrG Γ.toGRA)
  letI : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  letI : SPropiProp.semG Γ α «Σ» β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
  letI : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  letI : SPropBi.semG τ α (iProp «Σ») β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
  unfold syn_ccounter ccounter
  haveI hf : ∀ v : ULift.{g+2,g+1} Z.{g+1},
      SLRed n
        (SPropBi.syn_sep (τ := τ)
          (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
            bofs (DFrac.own (1 : Qp)) (Vint v.down.down))
          (syn_incr_own (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (n := n) γ
            (ULift.up
              (●F (zOfInt v.down.down : ZR.{g+1}) : IncrInnerRA.{g+1}))))
        (iprop(mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
            (Vint v.down.down) ∗
          own (A := IncrRA.{g+1}) γ
            (ULift.up
              (●F (zOfInt v.down.down : ZR.{g+1}) : IncrInnerRA.{g+1}))) :
            iProp «Σ») := by
    intro v
    infer_instance
  have Hred :
      SLRed n
        (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
          (ST.type.baseT Z.{g+1})
          (fun v =>
            SPropBi.syn_sep (τ := τ)
              (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                bofs (DFrac.own (1 : Qp)) (Vint v.down.down))
              (syn_incr_own (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (n := n) γ
                (ULift.up
                  (●F (zOfInt v.down.down : ZR.{g+1}) : IncrInnerRA.{g+1})))))
        (BIBase.exists (fun v : ULift.{g+2,g+1} Z.{g+1} =>
          (iprop(mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
              (Vint v.down.down) ∗
            own (A := IncrRA.{g+1}) γ
              (ULift.up
                (●F (zOfInt v.down.down : ZR.{g+1}) : IncrInnerRA.{g+1}))) :
              iProp «Σ»))) := by
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α) (PROP' := iProp «Σ») (β' := β)
      n (A := ST.type.baseT Z.{g+1})
      (fun v =>
        SPropBi.syn_sep (τ := τ)
          (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
            bofs (DFrac.own (1 : Qp)) (Vint v.down.down))
          (syn_incr_own (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (n := n) γ
            (ULift.up
              (●F (zOfInt v.down.down : ZR.{g+1}) : IncrInnerRA.{g+1}))))
      (fun v =>
        (iprop(mem_points_to_singleton («Σ» := «Σ») bofs (DFrac.own (1 : Qp))
            (Vint v.down.down) ∗
          own (A := IncrRA.{g+1}) γ
            (ULift.up
              (●F (zOfInt v.down.down : ZR.{g+1}) : IncrInnerRA.{g+1}))) :
            iProp «Σ»))
  refine ⟨?_⟩
  exact Hred.sl_red.trans (by
    isplit
    · iintro H
      icases H as (v) Hv
      iexists (zOfInt v.down.down : ZR.{g+1})
      simp only [zOfInt]
      iexact Hv
    · iintro H
      icases H as (v) Hv
      iexists (ULift.up (zOfInt v.down : Z.{g+1}))
      cases v
      simp only [zOfInt]
      isimpl
      iexact Hv)

@[rocq_alias ClientA.incr_inv]
def incr_inv (n : level) (N : Namespace) (γ : GName) (bofs : mblock × ptrofs) :
    iProp «Σ» :=
  inv «Σ» α (Γ := Γ) (n := n) (N .@ "client")
    (syn_ccounter (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) (n := n) γ bofs)

/-! ## Rules -/

@[rocq_alias ClientA.counter_op]
theorem counter_op (γ : GName) (v1 : ZR.{g+1}) (q1 : Qp)
    (v2 : ZR.{g+1}) (q2 : Qp) :
    (iprop(counter (Γ := Γ) («Σ» := «Σ») γ q1 v1 ∗
      counter (Γ := Γ) («Σ» := «Σ») γ q2 v2 : iProp «Σ»)) ⊣⊢
      counter (Γ := Γ) («Σ» := «Σ») γ (q1 + q2) (v1 • v2) := by
  letI : incrG «Σ» :=
    subHG_incrG (Γ := Γ) («Σ» := «Σ») (inferInstance : incrG Γ.toGRA)
  unfold counter
  rw [show iprop(
      own γ (ULift.up (◯F{q1} v1 : IncrInnerRA.{g+1}) : IncrRA.{g+1}) ∗
      own γ (ULift.up (◯F{q2} v2 : IncrInnerRA.{g+1}) : IncrRA.{g+1}) :
        iProp «Σ») =
      own γ ((ULift.up (◯F{q1} v1 : IncrInnerRA.{g+1}) : IncrRA.{g+1}) •
        ULift.up (◯F{q2} v2 : IncrInnerRA.{g+1})) from
    (own_op γ
      (ULift.up (◯F{q1} v1 : IncrInnerRA.{g+1}) : IncrRA.{g+1})
      (ULift.up (◯F{q2} v2 : IncrInnerRA.{g+1}))).symm]
  change own γ (ULift.up
      ((◯F{q1} v1 : IncrInnerRA.{g+1}) • ◯F{q2} v2) : IncrRA.{g+1}) ⊣⊢
    own γ (ULift.up (◯F{q1 + q2} (v1 • v2) : IncrInnerRA.{g+1}) :
      IncrRA.{g+1})
  rw [← Iris.Discrete.FracAuth.frag_op]
  exact BIBase.BiEntails.rfl

@[rocq_alias ClientA.counter_incr]
theorem counter_incr (v' : ZR.{g+1}) (γ : GName) (v1 : ZR.{g+1})
    (q1 : Qp) (v2 : ZR.{g+1}) :
    ⊢@{iProp «Σ»} iprop(counter (Γ := Γ) («Σ» := «Σ») γ q1 v1 ∗
      counter_auth (Γ := Γ) («Σ» := «Σ») γ v2 ==∗
      counter (Γ := Γ) («Σ» := «Σ») γ q1 (v1 • v') ∗
      counter_auth (Γ := Γ) («Σ» := «Σ») γ (v2 • v')) := by
  letI : incrG «Σ» :=
    subHG_incrG (Γ := Γ) («Σ» := «Σ») (inferInstance : incrG Γ.toGRA)
  have UPDInner :
      ((◯F{q1} v1 : IncrInnerRA.{g+1}) •
          (●F v2 : IncrInnerRA.{g+1})) ~~>₀
        ((◯F{q1} (v1 • v') : IncrInnerRA.{g+1}) •
          (●F (v2 • v') : IncrInnerRA.{g+1})) := by
    rw [show ((◯F{q1} v1 : IncrInnerRA.{g+1}) •
        (●F v2 : IncrInnerRA.{g+1})) =
        ((●F v2 : IncrInnerRA.{g+1}) •
          (◯F{q1} v1 : IncrInnerRA.{g+1})) from Discrete.CMRA.comm]
    rw [show ((◯F{q1} (v1 • v') : IncrInnerRA.{g+1}) •
        (●F (v2 • v') : IncrInnerRA.{g+1})) =
        ((●F (v2 • v') : IncrInnerRA.{g+1}) •
          (◯F{q1} (v1 • v') : IncrInnerRA.{g+1})) from Discrete.CMRA.comm]
    apply Iris.Discrete.FracAuth.update (F := Qp) (A := ZR.{g+1}) q1
    apply ZR.local_update
    change v2.down + (v1.down + v'.down) = (v2.down + v'.down) + v1.down
    omega
  have UPD :
      ((ULift.up (◯F{q1} v1 : IncrInnerRA.{g+1}) : IncrRA.{g+1}) •
          ULift.up (●F v2 : IncrInnerRA.{g+1})) ~~>₀
        ((ULift.up (◯F{q1} (v1 • v') : IncrInnerRA.{g+1}) :
            IncrRA.{g+1}) •
          ULift.up (●F (v2 • v') : IncrInnerRA.{g+1})) := by
    change
      (ULift.up ((◯F{q1} v1 : IncrInnerRA.{g+1}) •
        (●F v2 : IncrInnerRA.{g+1})) : IncrRA.{g+1}) ~~>₀
      ULift.up ((◯F{q1} (v1 • v') : IncrInnerRA.{g+1}) •
        (●F (v2 • v') : IncrInnerRA.{g+1}))
    exact ulift_update UPDInner
  unfold counter counter_auth
  rw [show iprop(
      own γ (ULift.up (◯F{q1} (v1 • v') : IncrInnerRA.{g+1})) ∗
      own γ (ULift.up (●F (v2 • v') : IncrInnerRA.{g+1})) : iProp «Σ») =
      own γ ((ULift.up (◯F{q1} (v1 • v') : IncrInnerRA.{g+1}) :
          IncrRA.{g+1}) •
        ULift.up (●F (v2 • v') : IncrInnerRA.{g+1})) from
    (own_op γ
      (ULift.up (◯F{q1} (v1 • v') : IncrInnerRA.{g+1}) : IncrRA.{g+1})
      (ULift.up (●F (v2 • v') : IncrInnerRA.{g+1}))).symm]
  iintro C
  iapply (own_update_2 (A := IncrRA.{g+1}) γ UPD)
  iexact C

abbrev IncrMeta := (mblock × ptrofs) × ZR.{g+1} × GName

@[rocq_alias ClientA.incr_spec]
def incr_spec (N : Namespace) : fspec.{g+1} «Σ» := by
  letI : incrG «Σ» :=
    subHG_incrG (Γ := Γ) («Σ» := «Σ») (inferInstance : incrG Γ.toGRA)
  exact SchA.fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (↑N : CoPset)
    (fspec_mk («meta» := IncrMeta)
      (fun x varg arg =>
        let bofs := x.1
        let v := x.2.1
        let γ := x.2.2
        iprop(⌜varg = (((ClientHdr.ptr_arg_sany bofs)↑) : Any.t.{g+1}) ∧
            arg = varg⌝ ∗
          counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2) v ∗
          incr_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            0 N γ bofs))
      (fun x vret ret =>
        let v := x.2.1
        let γ := x.2.2
        iprop(⌜vret = (((ClientHdr.ret_sany Vundef)↑) : Any.t.{g+1}) ∧
            ret = vret⌝ ∗
          counter (Γ := Γ) («Σ» := «Σ») γ ((1 : Qp) / 2)
            (zOfInt (v.down + 2) : ZR.{g+1}))))

@[rocq_alias ClientA.sp]
def sp (N : Namespace) : specmap.{g+1} «Σ» :=
  (PartialMap.ofList
    [(fname.funid (fn_name ClientHdr.thread.{g+1}),
        fspec_to_rel (incr_spec (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) N))],
   false)

/-! ## Module definition -/

@[rocq_alias ClientA.scopes]
def scopes : List String := []

@[rocq_alias ClientA.incr]
def incr (_ : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias ClientA.main]
def main (_ : Any.t.{g+1}) : itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  ptrRaw <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,g+1} val.{g+1})
    (coreE.Choose (ULift.{g+2,g+1} val.{g+1})) ;;
  let ptr := ptrRaw.down
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  tid1 <- Sch.spawn (E := crisE.{g+1} «Σ»)
    (fn_name ClientHdr.thread.{g+1}, ClientHdr.arg_sany ptr) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  tid2 <- Sch.spawn (E := crisE.{g+1} «Σ»)
    (fn_name ClientHdr.thread.{g+1}, ClientHdr.arg_sany ptr) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Sch.join (E := crisE.{g+1} «Σ») tid1 ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Sch.join (E := crisE.{g+1} «Σ») tid2 ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,g+1} val.{g+1})
    (coreE.IO (O := Z.{g+2}) (I := ULift.{g+2,g+1} val.{g+1})
      "OUT" (zOfInt 4 : Z.{g+2})) ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
    (Any.upcast (T := ImpUnit.{g+1}) (ULift.up ()))

def incr_sfun (arg : SAny.t.{g}) : itree (crisE.{g+1} «Σ») SAny.t.{g} :=
  xs <- unwrapN (E := crisE.{g+1} «Σ») (X := List val.{g})
    (SAny.downcast (T := List val.{g}) arg) ;;
  r <- incr («Σ» := «Σ») (xs.map ClientHdr.val_lift) ;;
  Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g})
    (ClientHdr.ret_sany (ClientHdr.val_shrink r))

@[rocq_alias ClientA.fnsems]
def fnsems (N : Namespace) : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name ClientHdr.thread.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (fspec_to_rel (incr_spec (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) N)),
            cfunN (E := crisE.{g+1} «Σ»)
              (fntyp SAny.t.{g} SAny.t.{g}) incr_sfun))),
     (fname.entry,
        some (msk_scp scopes msk_true,
          (fsp_some (fspec_to_rel (SchA.fspec_sch (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) (↑N : CoPset) fspec_trivial)),
            main)))]

private theorem fnsems_lookup_mask {N : Namespace} {fno : fname}
    {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) N) fno = some (some x) →
      x.1 = msk_scp scopes msk_true := by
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

@[rocq_alias ClientA.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias ClientA.smod]
def smod (N : Namespace) : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) N
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) N) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (N := N) (fno := fno) (x := y) hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [msk_scp, subevent_pg_cris_eq] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_scp, subevent_pg_cris_eq] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? initial_st k).isSome = true at hk
      unfold initial_st at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _ k v hv
      unfold initial_st at hv
      rw [Iris.Std.lookup_empty] at hv
      cases hv }

@[rocq_alias ClientA.t]
def t (N : Namespace) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
    (smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) N)

end ClientA

end

end CRIS
