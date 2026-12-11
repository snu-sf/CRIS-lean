/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Spinlock.LockA
public import CRIS.Examples.Concurrent.ZR
public import CRIS.IrisCompat.Algebra.Lib.FracAuth
public import CRIS.IrisCompat.Algebra.Numbers
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract spinlock client module

Lean port of `concurrent/spinlock/MainA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode Iris.Discrete.FracAuth
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

noncomputable section

/-! ## Spinlock-client resource algebra -/

@[rocq_alias SpinLockMainRA]
abbrev SpinLockMainInnerRA.{g} : Type g :=
  Iris.Discrete.FracAuth.FracAuth (F := Qp) (A := ZR.{g})

abbrev SpinLockMainRA.{g} : Type (g+1) :=
  ULift.{g+1,g} SpinLockMainInnerRA.{g}

noncomputable instance instUCMRASpinLockMainRA : UCMRA SpinLockMainRA.{g} :=
  inferInstance

@[rocq_alias spinlockmainG]
class spinlockmainG.{g} («Σ» : GRA.{g+1}) where
  spinlockmain_inG : inG SpinLockMainRA.{g} «Σ»

attribute [reducible, instance] spinlockmainG.spinlockmain_inG

@[reducible, rocq_alias spinlockmainΓ]
noncomputable def spinlockmainΓ.{g} : HRA.{g+1} where
  len := 1
  lookup _ := ⟨SpinLockMainRA.{g}, inferInstance⟩

@[reducible]
noncomputable def «spinlockmainΣ».{g} : GRA.{g+1} where
  len := 1
  lookup _ := ⟨SpinLockMainRA.{g}, inferInstance⟩

@[rocq_alias subG_spinlockmainG]
instance subG_spinlockmainG.{g} («Σ» : GRA.{g+1})
    [subG «spinlockmainΣ».{g} «Σ»] : spinlockmainG «Σ» where
  spinlockmain_inG :=
    inG_ofSubGIndex («Σ₁» := «spinlockmainΣ».{g}) («Σ₂» := «Σ») 0

noncomputable instance inGΓ_spinlockmain {Γ : HRA.{g+1}}
    [SG : spinlockmainG Γ.toGRA] :
    inG SpinLockMainRA.{g} Γ.toGRA :=
  SG.spinlockmain_inG

@[reducible]
noncomputable def subHG_spinlockmainG {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}}
    [subHG Γ «Σ»] (SG : spinlockmainG Γ.toGRA) : spinlockmainG «Σ» where
  spinlockmain_inG := by
    let _ : inG SpinLockMainRA.{g} Γ.toGRA := SG.spinlockmain_inG
    exact in_subG_general Γ «Σ» (M := SpinLockMainRA.{g})

namespace SpinLockMainA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [schGS Γ «Σ» α]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [spinlockG Γ.toGRA] [spinlockmainG Γ.toGRA]

@[rocq_alias SpinLockMainA.syn_spinlockmain_own]
def syn_spinlockmain_own {n : level} (γ : GName) (r : SpinLockMainRA.{g+1}) :
    GTerm.t α n :=
  let _ : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := SpinLockMainRA.{g+1}) (INM := inGΓ_spinlockmain (Γ := Γ)) γ r

instance spinlockmain_own_red {n : level} (γ : GName) (r : SpinLockMainRA.{g+1}) :
    SLRed n (syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) (n := n) γ r)
      (let _ : spinlockmainG «Σ» :=
        subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
          (inferInstance : spinlockmainG Γ.toGRA)
       (own γ r : iProp «Σ»)) where
  sl_red := by
    letI : SPropiProp.synG Γ α :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
    letI : SPropiProp.semG Γ α «Σ» β :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := SpinLockMainRA.{g+1}) (INM := inGΓ_spinlockmain (Γ := Γ)) n γ r).sl_red
    unfold syn_spinlockmain_own subHG_spinlockmainG
    exact h

@[rocq_alias SpinLockMainA.lock_P]
def lock_P (loc : mblock × ptrofs) (γ : GName) : GTerm.t α 0 :=
  let _ : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT Z.{g+1})
    (fun v =>
      SPropBi.syn_sep (τ := τ)
        (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := 0)
          loc (DFrac.own (1 : Qp)) (Vint v.down.down))
        (syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) (n := 0) γ
          (ULift.up
            (●F (zOfInt v.down.down : ZR.{g+1}) : SpinLockMainInnerRA.{g+1}))))

abbrev IncrMeta.{u} : Type (u+2) := ULift.{u+2,0}
  ((mblock × ptrofs) × (mblock × ptrofs) × GName)

@[rocq_alias SpinLockMainA.incr_spec]
def incr_spec (E : CoPset) : fspec.{g+1} «Σ» := by
  letI : spinlockmainG «Σ» :=
    subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : spinlockmainG Γ.toGRA)
  exact SchA.fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E
    (fspec_simple (X := IncrMeta.{g}) (fun xu =>
      let x := xu.down
      let bofs_l := x.1
      let bofs_v := x.2.1
      let γ_v := x.2.2
      let sarg : SAny.t.{g} := SpinLockMainHdr.ptr_arg_sany bofs_l bofs_v
      let sret : SAny.t.{g} := SpinLockMainHdr.ret_sany Vundef
      ((fun arg => iprop(⌜arg = (sarg↑)⌝ ∗
          (∃ γ_l : GName,
            LockA.is_lock (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              γ_l (Vptr bofs_l)
              (lock_P (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) bofs_v γ_v) ∗
            own γ_v
              (ULift.up
                (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) :
                  SpinLockMainInnerRA.{g+1}))))),
       (fun ret => iprop(⌜ret = (sret↑)⌝ ∗
          own γ_v
            (ULift.up
              (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) :
                SpinLockMainInnerRA.{g+1})))))))

@[rocq_alias SpinLockMainA.incr_pre]
def incr_pre (bofs_l bofs_v : mblock × ptrofs) (γ_v : GName) :
    SAny.t.{g} → SAny.t.{g} → iProp «Σ» :=
  let _ : spinlockmainG «Σ» :=
    subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : spinlockmainG Γ.toGRA)
  fun varg arg =>
    let sarg : SAny.t.{g} := SpinLockMainHdr.ptr_arg_sany bofs_l bofs_v
    iprop(⌜varg = arg⌝ ∗ ⌜varg = sarg⌝ ∗
      ∃ γ_l : GName,
        LockA.is_lock (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          γ_l (Vptr bofs_l)
          (lock_P (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) bofs_v γ_v) ∗
        own γ_v
          (ULift.up
            (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) :
              SpinLockMainInnerRA.{g+1})))

@[rocq_alias SpinLockMainA.incr_post]
def incr_post (γ_v : GName) : SchPost.{g} α :=
  fun _ _ =>
    Sigma.mk 0
      (syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) (n := 0) γ_v
        (ULift.up
          (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) :
            SpinLockMainInnerRA.{g+1})))

omit [SPropiProp.synG Γ α] [SPropBi.synG τ α] in
@[rocq_alias SpinLockMainA.incr_spawnable]
theorem incr_spawnable (E : CoPset) (bofs_l bofs_v : mblock × ptrofs)
    (γ_v : GName) :
    ⊢@{iProp «Σ»} SchA.fspec_spawnable (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ)
      (fspec_to_rel (incr_spec (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) E))
      (incr_pre (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        bofs_l bofs_v γ_v)
      (incr_post (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) γ_v) := by
  letI : spinlockmainG «Σ» :=
    subHG_spinlockmainG (Γ := Γ) («Σ» := «Σ»)
      (inferInstance : spinlockmainG Γ.toGRA)
  unfold SchA.fspec_spawnable incr_spec
  iapply SchA.fspec_sch_spawnable
  · intro _ _
    exact CoPset.mem_full
  unfold fspec_imply
  iintro %P1
  iintro %Q1
  iintro %hPQ1
  rcases hPQ1 with ⟨x, rfl, rfl⟩
  iintro %varg
  iintro %arg
  iintro Hpre
  icases Hpre with ⟨%svarg, %sarg, Harg, Hpre⟩
  icases Harg with %Harg
  rcases Harg with ⟨Hvarg, Harg⟩
  iunfold incr_pre in Hpre
  icases Hpre with ⟨%Hsame, Hpre⟩
  icases Hpre with ⟨%HargSpec, Hres⟩
  iapply own_bupd_intro
  iexists (fun varg arg => iprop(⌜varg = arg⌝ ∗
    (⌜varg = ((SpinLockMainHdr.ptr_arg_sany bofs_l bofs_v)↑)⌝ ∗
      ∃ γ_l : GName,
        LockA.is_lock (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          γ_l (Vptr bofs_l)
          (lock_P (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            (τ := τ) bofs_v γ_v) ∗
        own (A := SpinLockMainRA.{g+1}) γ_v
          (ULift.up
            (◯F{(1 : Qp) / 2} (zOfInt 0 : ZR.{g+1}) :
              SpinLockMainInnerRA.{g+1})))))
  iexists (fun vret ret => iprop(⌜vret = ret⌝ ∗
    (⌜vret = ((SpinLockMainHdr.ret_sany Vundef)↑)⌝ ∗
      own (A := SpinLockMainRA.{g+1}) γ_v
        (ULift.up
          (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) :
            SpinLockMainInnerRA.{g+1})))))
  isplitl []
  · ipure_intro
    exact ⟨ULift.up (bofs_l, bofs_v, γ_v), rfl, rfl⟩
  · isplitl [Hres]
    · isplitl []
      · ipure_intro
        rw [Hvarg, Harg, ← Hsame]
      · isplitl []
        · ipure_intro
          rw [Hvarg, HargSpec]
        · iexact Hres
    · iintro %vret
      iintro %ret
      iintro Hpost
      icases Hpost with ⟨%Hsvret, Hpost⟩
      icases Hpost with ⟨%HretSpec, Hown⟩
      iapply own_bupd_intro
      iexists (SpinLockMainHdr.ret_sany Vundef)
      iexists (SpinLockMainHdr.ret_sany Vundef)
      isplitl []
      · ipure_intro
        constructor
        · exact HretSpec
        · rw [← Hsvret, HretSpec]
      · iunfold incr_post, interp_cond
        iapply (sl_red
          (syn_spinlockmain_own (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) (n := 0) γ_v
            (ULift.up
              (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) :
                SpinLockMainInnerRA.{g+1})))
          (own (A := SpinLockMainRA.{g+1}) γ_v
            (ULift.up
              (◯F{(1 : Qp) / 2} (zOfInt 1 : ZR.{g+1}) :
                SpinLockMainInnerRA.{g+1})) : iProp «Σ»)).mpr
        iexact Hown

@[rocq_alias SpinLockMainA.main_spec]
def main_spec (N : Namespace) : fspec.{g+1} «Σ» :=
  SchA.fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    (↑N : CoPset) fspec_trivial

@[rocq_alias SpinLockMainA.sp]
def sp (E : CoPset) : specmap.{g+1} «Σ» :=
  (PartialMap.ofList
    [(fname.funid (fn_name SpinLockMainHdr.incr.{g+1}),
        fspec_to_rel (incr_spec (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) E))],
   false)

@[rocq_alias SpinLockMainA.scopes]
def scopes : List String := []

@[rocq_alias SpinLockMainA.main]
def main (_ : Any.t.{g+1}) : itree (crisE.{g+1} «Σ») Any.t.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  lv <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,g+1} (val.{g+1} × val.{g+1}))
    (coreE.Choose (ULift.{g+2,g+1} (val.{g+1} × val.{g+1}))) ;;
  let l := lv.down.1
  let v := lv.down.2
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  t1 <- Sch.spawn (E := crisE.{g+1} «Σ»)
    ("incr", SpinLockMainHdr.arg_sany l v) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  t2 <- Sch.spawn (E := crisE.{g+1} «Σ»)
    ("incr", SpinLockMainHdr.arg_sany l v) ;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Sch.join (E := crisE.{g+1} «Σ») t1 ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Sch.join (E := crisE.{g+1} «Σ») t2 ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    ImpUnit.{g+2}
    (coreE.IO (O := Z.{g+2}) (I := ImpUnit.{g+2}) "printf"
      (zOfInt 2 : Z.{g+2})) ;;;
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
    (Any.upcast (T := ImpUnit.{g+1}) (ULift.up ()))

@[rocq_alias SpinLockMainA.incr]
def incr (_ : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

def incr_sfun (arg : SAny.t.{g}) : itree (crisE.{g+1} «Σ») SAny.t.{g} :=
  xs <- unwrapN (E := crisE.{g+1} «Σ») (X := List val.{g})
    (SAny.downcast (T := List val.{g}) arg) ;;
  r <- incr («Σ» := «Σ») (xs.map SpinLockMainHdr.val_lift) ;;
  Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g})
    (SpinLockMainHdr.ret_sany (SpinLockMainHdr.val_shrink r))

@[rocq_alias SpinLockMainA.fnsems]
def fnsems (N : Namespace) : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.entry,
        some (msk_scp scopes msk_true,
          (fsp_some (fspec_to_rel (main_spec (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) N)),
            main («Σ» := «Σ»)))),
     (fname.funid (fn_name SpinLockMainHdr.incr.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (fspec_to_rel (incr_spec (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) (↑N : CoPset))),
            cfunN (E := crisE.{g+1} «Σ»)
              (fntyp SAny.t.{g} SAny.t.{g}) (incr_sfun («Σ» := «Σ»)))))]

omit [SPropiProp.synG Γ α] [SPropBi.synG τ α] in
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

@[rocq_alias SpinLockMainA.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias SpinLockMainA.smod]
def smod (N : Namespace) : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) N
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) N) fno with
      | none =>
          rw [hlookup] at hx
          cases hx
      | some opt =>
          cases opt with
          | none =>
              rw [hlookup] at hx
              cases hx
          | some y =>
              rw [hlookup] at hx
              simp at hx
              subst x
              have hmask := fnsems_lookup_mask (N := N) (fno := fno) (x := y) hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_scp] at hmaskEvent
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

@[rocq_alias SpinLockMainA.t]
def t (N : Namespace) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
    (smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) N)

end SpinLockMainA

end

end CRIS
