/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.Spinlock.LockHeader
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Library.Scheduler.SchA
public import CRIS.IrisCompat.Algebra.Excl
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract spinlock module

Lean port of `concurrent/spinlock/LockA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

/-! ## Spinlock resource algebra -/

@[rocq_alias SpinLockRA]
abbrev SpinLockRA.{g} : Type (g+1) := ULift.{g+1,0} (Option (Excl Unit))

noncomputable instance instUCMRASpinLockRA : UCMRA SpinLockRA.{g} :=
  inferInstance

@[rocq_alias spinlockG]
class spinlockG.{g} («Σ» : GRA.{g+1}) where
  spinlock_inG : inG SpinLockRA.{g} «Σ»

attribute [reducible, instance] spinlockG.spinlock_inG

@[reducible, rocq_alias spinlockΓ]
noncomputable def spinlockΓ.{g} : HRA.{g+1} where
  len := 1
  lookup _ := ⟨SpinLockRA.{g}, inferInstance⟩

@[reducible]
noncomputable def «spinlockΣ».{g} : GRA.{g+1} where
  len := 1
  lookup _ := ⟨SpinLockRA.{g}, inferInstance⟩

@[rocq_alias subG_spinlockG]
instance subG_spinlockG.{g} («Σ» : GRA.{g+1}) [subG «spinlockΣ».{g} «Σ»] :
    spinlockG «Σ» where
  spinlock_inG := inG_ofSubGIndex («Σ₁» := «spinlockΣ».{g}) («Σ₂» := «Σ») 0

noncomputable instance inGΓ_spinlock {Γ : HRA.{g+1}} [SG : spinlockG Γ.toGRA] :
    inG SpinLockRA.{g} Γ.toGRA :=
  SG.spinlock_inG

@[reducible]
noncomputable def subHG_spinlockG {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    (SG : spinlockG Γ.toGRA) : spinlockG «Σ» where
  spinlock_inG := by
    let _ : inG SpinLockRA.{g} Γ.toGRA := SG.spinlock_inG
    exact in_subG_general Γ «Σ» (M := SpinLockRA.{g})

namespace LockA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [schGS Γ «Σ» α]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α]
variable [memGS Γ.toGRA] [spinlockG Γ.toGRA]

@[rocq_alias LockA.N_SpinLockA]
def N_SpinLockA : Namespace :=
  nroot .@ "spin_lock"

@[rocq_alias LockA.token]
def token {n : level} (γ : GName) : GTerm.t α n :=
  let _ : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := SpinLockRA.{g+1}) (INM := inGΓ_spinlock (Γ := Γ))
    γ (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})

instance token_red (n : level) (γ : GName) :
    SLRed n (token (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (n := n) γ)
      (let _ : spinlockG «Σ» :=
        subHG_spinlockG (Γ := Γ) («Σ» := «Σ»)
          (inferInstance : spinlockG Γ.toGRA)
       (own γ (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1}) : iProp «Σ»)) where
  sl_red := by
    letI : SPropiProp.synG Γ α :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
    letI : SPropiProp.semG Γ α «Σ» β :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := SpinLockRA.{g+1}) (INM := inGΓ_spinlock (Γ := Γ)) n γ
      (⟨some (Excl.excl ())⟩ : SpinLockRA.{g+1})).sl_red
    unfold token subHG_spinlockG
    exact h

@[rocq_alias LockA.lock_inv]
def lock_inv {n : level} (bofs : mblock × ptrofs) (P : GTerm.t α n)
    (γ : GName) : GTerm.t α n :=
  let _ : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  SPropBi.syn_or (τ := τ)
    (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
      bofs (DFrac.own (1 : Qp)) (Vint 1))
    (SPropBi.syn_sep (τ := τ)
      (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
        bofs (DFrac.own (1 : Qp)) (Vint 0))
      (SPropBi.syn_sep (τ := τ) P
        (token (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (n := n) γ)))

@[rocq_alias LockA.is_lock]
def is_lock {n : level} (γ : GName) (vl : val.{g+1}) (P : GTerm.t α n) :
    iProp «Σ» :=
  iprop(∃ bofs : mblock × ptrofs,
    ⌜vl = Vptr bofs⌝ ∗
      inv «Σ» α N_SpinLockA
        (lock_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) bofs P γ))

instance is_lock_persistent {n : level} (γ : GName) (vl : val.{g+1})
    (P : GTerm.t α n) :
    Iris.BI.Persistent (is_lock (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) γ vl P) := by
  unfold is_lock
  infer_instance

@[rocq_alias LockA.newlock_spec]
def newlock_spec (E : CoPset) : fspec.{g+1} «Σ» :=
  SchA.fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E
    (fspec_simple (X := Sigma (fun n : Nat => GTerm.t α n)) (fun P =>
      ((fun _ => GTermSem.t (β := β) P.1 P.2),
       (fun ret => iprop(∃ vl : val.{g+1}, ∃ γ : GName,
          ⌜ret = ((vl : val.{g+1})↑)⌝ ∗
            is_lock (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              γ vl P.2)))))

abbrev LockMeta :=
  GName × val.{g+1} × Sigma (fun n : Nat => GTerm.t α n)

@[rocq_alias LockA.acquire_spec]
def acquire_spec (E : CoPset) : fspec.{g+1} «Σ» :=
  SchA.fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E
    (fspec_simple (X := LockMeta (α := α)) (fun x =>
      let γ : GName := x.1
      let vl : val.{g+1} := x.2.1
      let P : Sigma (fun n : Nat => GTerm.t α n) := x.2.2
      ((fun arg => iprop(⌜arg = (([vl] : List val.{g+1})↑)⌝ ∗
          is_lock (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            γ vl P.2)),
       (fun ret => iprop(⌜ret = ((Vundef : val.{g+1})↑)⌝ ∗
          GTermSem.t (β := β) P.1
            (token (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) (n := P.1) γ) ∗
          GTermSem.t (β := β) P.1 P.2)))))

@[rocq_alias LockA.release_spec]
def release_spec (E : CoPset) : fspec.{g+1} «Σ» :=
  SchA.fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E
    (fspec_simple (X := LockMeta (α := α)) (fun x =>
      let γ : GName := x.1
      let vl : val.{g+1} := x.2.1
      let P : Sigma (fun n : Nat => GTerm.t α n) := x.2.2
      ((fun arg => iprop(⌜arg = (([vl] : List val.{g+1})↑)⌝ ∗
          is_lock (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            γ vl P.2 ∗
          GTermSem.t (β := β) P.1
            (token (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) (n := P.1) γ) ∗
          GTermSem.t (β := β) P.1 P.2)),
       (fun ret => iprop(⌜ret = ((Vundef : val.{g+1})↑)⌝)))))

@[rocq_alias LockA.sp]
def sp (E : CoPset) : specmap.{g+1} «Σ» :=
  (PartialMap.ofList
    [(fname.funid (fn_name SpinLockHdr.newlock.{g+1}),
        fspec_to_rel (newlock_spec (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) E)),
     (fname.funid (fn_name SpinLockHdr.acquire.{g+1}),
        fspec_to_rel (acquire_spec (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) E)),
     (fname.funid (fn_name SpinLockHdr.release.{g+1}),
        fspec_to_rel (release_spec (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (τ := τ) E))],
   false)

@[rocq_alias LockA.scopes]
def scopes : List String := []

@[rocq_alias LockA.newlock]
def newlock (_ : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  v <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (ULift.{g+2,g+1} val.{g+1})
    (coreE.Choose (ULift.{g+2,g+1} val.{g+1})) ;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) v.down

@[rocq_alias LockA.acquire]
def acquire (_ : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias LockA.release]
def release (_ : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  Sch.yield (E := crisE.{g+1} «Σ») ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef

@[rocq_alias LockA.fnsems]
def fnsems (E : CoPset) : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name SpinLockHdr.newlock.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (fspec_to_rel (newlock_spec (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) E)),
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.newlock.{g+1}
              (newlock («Σ» := «Σ»))))),
     (fname.funid (fn_name SpinLockHdr.acquire.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (fspec_to_rel (acquire_spec (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) E)),
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.acquire.{g+1}
              (acquire («Σ» := «Σ»))))),
     (fname.funid (fn_name SpinLockHdr.release.{g+1}),
        some (msk_scp scopes msk_true,
          (fsp_some (fspec_to_rel (release_spec (Γ := Γ) («Σ» := «Σ»)
              (α := α) (β := β) (τ := τ) E)),
            cfunU (E := crisE.{g+1} «Σ») SpinLockHdr.release.{g+1}
              (release («Σ» := «Σ»)))))]

private theorem fnsems_lookup_mask {E : CoPset} {fno : fname}
    {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) E) fno = some (some x) →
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
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

@[rocq_alias LockA.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias LockA.smod]
def smod (E : CoPset) : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (τ := τ) E
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup :
          PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) E) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) (E := E) (fno := fno)
                (x := y) hlookup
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

@[rocq_alias LockA.t]
def t (E : CoPset) (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
    (smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) E)

end LockA

end

end CRIS
