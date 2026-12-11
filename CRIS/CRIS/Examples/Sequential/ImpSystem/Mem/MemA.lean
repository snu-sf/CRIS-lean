/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Mem.MemHeader
public import CRIS.Library.Prophecy.ProphecyHeader
public import CRIS.Library.Helping.HelpingHeader
public import CRIS.Filter.CallFilter
public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.QpFrac
public import CRIS.IrisCompat.Algebra.Lib.DFracAgree
public import Iris.BI.BigOp.BigSepList
public import Iris.BI.Lib.Fractional
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract memory module and resource algebra

Lean port of `sequential/imp_system/mem/MemA.v`.
-/

namespace CRIS

open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

/-! ## Memory resource algebra -/

@[rocq_alias cris.valO]
abbrev valO.{g} := val.{g}

@[rocq_alias frac_valO]
abbrev frac_valO.{g} := DFracAgree.DFracAgreeR Qp valO.{g}

@[rocq_alias _memRA]
abbrev _memRA.{g} := mblock -d> ptrofs -d> Option frac_valO.{g}

abbrev MemInnerRA.{g} : Type g := Discrete.Auth Iris.Discrete.PNat _memRA.{g}

@[rocq_alias memRA]
abbrev memRA.{g} : Type (g+1) := ULift.{g+1,g} MemInnerRA.{g}

noncomputable instance instUCMRAMemRA : UCMRA memRA.{g} := inferInstance

@[rocq_alias memGpreS]
class memGpreS.{g} («Σ» : GRA.{g+1}) where
  mem_inG : inG memRA.{g} «Σ»

attribute [reducible, instance] memGpreS.mem_inG

@[rocq_alias memGS]
class memGS.{g} («Σ» : GRA.{g+1}) extends memGpreS «Σ» where
  mem_name : GName

@[reducible, rocq_alias memΓ]
noncomputable def memΓ.{g} : HRA.{g+1} where
  len := 1
  lookup _ := ⟨memRA.{g}, inferInstance⟩

@[reducible]
noncomputable def «memΣ».{g} : GRA.{g+1} where
  len := 1
  lookup _ := ⟨memRA.{g}, inferInstance⟩

@[rocq_alias subG_memGS]
instance subG_memGS.{g} («Σ» : GRA.{g+1}) [subG «memΣ».{g} «Σ»] :
    memGpreS «Σ» where
  mem_inG := inG_ofSubGIndex («Σ₁» := «memΣ».{g}) («Σ₂» := «Σ») 0

@[reducible]
noncomputable def subG_memGSH (Γ : HRA.{g+1}) («Σ» : GRA.{g+1}) [subHG Γ «Σ»]
    [subG (memΓ.{g}).toGRA Γ.toGRA] : memGpreS «Σ» where
  mem_inG :=
    let _ : inG memRA.{g} Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := (memΓ.{g}).toGRA) («Σ₂» := Γ.toGRA) 0
    in_subG_general Γ «Σ»

noncomputable instance inGΓ_mem {Γ : HRA.{g+1}} [MG : memGS Γ.toGRA] :
    inG memRA.{g} Γ.toGRA :=
  MG.tomemGpreS.mem_inG

@[reducible]
noncomputable def subHG_memGS {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} [subHG Γ «Σ»]
    (MG : memGS Γ.toGRA) : memGS «Σ» where
  tomemGpreS := by
    let _ : inG memRA.{g} Γ.toGRA := MG.tomemGpreS.mem_inG
    exact { mem_inG := in_subG_general Γ «Σ» (M := memRA.{g}) }
  mem_name := MG.mem_name

section MEM

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [memGS «Σ»]

@[rocq_alias mem_init_val]
def mem_init_val (genv : GEnv.t.{g+1}) (blk : mblock) (ofs : ptrofs) : Option Z.{g+1} :=
  match genv[blk]? with
  | some (g, gd) =>
      match Any.downcast (T := gdef.{g+1}) gd with
      | some (Gvar gv) => if ofs = 0 then some gv else none
      | _ => none
  | none => none

@[rocq_alias mem_init_auth_r]
def mem_init_auth_r (genv : GEnv.t.{g+1}) : memRA.{g+1} :=
  ULift.up (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
    (fun blk ofs =>
      match mem_init_val genv blk ofs with
      | some gv => some (DFracAgree.mk (DFrac.own (1 : Qp)) (Vint gv.down))
      | none => none))

@[rocq_alias mem_init_frag_r]
def mem_init_frag_r (genv : GEnv.t.{g+1}) : memRA.{g+1} :=
  ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat)
    (fun blk ofs =>
      match mem_init_val genv blk ofs with
      | some gv => some (DFracAgree.mk (DFrac.own (1 : Qp)) (Vint gv.down))
      | none => none))

@[rocq_alias mem_init_auth]
def mem_init_auth (genv : GEnv.t.{g+1}) : iProp «Σ» :=
  let _ : inG memRA.{g+1} «Σ» := memGS.tomemGpreS.mem_inG
  own (memGS.mem_name «Σ») (mem_init_auth_r genv)

@[rocq_alias mem_init_frag]
def mem_init_frag (genv : GEnv.t.{g+1}) : iProp «Σ» :=
  let _ : inG memRA.{g+1} «Σ» := memGS.tomemGpreS.mem_inG
  own (memGS.mem_name «Σ») (mem_init_frag_r genv)

@[rocq_alias mem_init]
def mem_init (genv : GEnv.t.{g+1}) : iProp «Σ» :=
  let _ : inG memRA.{g+1} «Σ» := memGS.tomemGpreS.mem_inG
  own (memGS.mem_name «Σ») (mem_init_auth_r genv • mem_init_frag_r genv)

end MEM

@[rocq_alias mem_alloc]
theorem mem_alloc {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
    [Hsub : subHG Γ «Σ»] [Hinv : invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
      [hpre : memGpreS «Σ»] (genv : GEnv.t.{g+1}) :
      ⊢@{iProp «Σ»} o=> ∃ (_ : memGS «Σ»), mem_init
        genv := by
    let instMem : inG memRA.{g+1} «Σ» := hpre.mem_inG
    let initial_fun : _memRA.{g+1} := fun blk ofs =>
      match mem_init_val genv blk ofs with
      | some gv => some (DFracAgree.mk (DFrac.own (1 : Qp)) (Vint gv.down))
      | none => none
    have hvalid : ✓ (mem_init_auth_r genv • mem_init_frag_r genv) := by
      unfold mem_init_auth_r mem_init_frag_r
      change ✓ ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) initial_fun) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat) initial_fun)
      rw [Discrete.Auth.both_dfrac_valid_discrete]
      refine ⟨Discrete.DFrac.valid_own_one, Discrete.CMRA.inc_refl _, ?_⟩
      intro blk ofs
      unfold initial_fun
      cases h : mem_init_val genv blk ofs with
      | none => trivial
      | some gv => exact ⟨Discrete.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩
    imod (own_alloc («Σ» := «Σ») (A := memRA.{g+1}) (iA := instMem)
      (a := mem_init_auth_r genv • mem_init_frag_r genv) hvalid) as (γm) H
    let Hmem : memGS «Σ» := { tomemGpreS := hpre, mem_name := γm }
    iapply own_bupd_intro
    iexists Hmem
    unfold mem_init
    iexact H

section MemRA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [memGS «Σ»]

@[rocq_alias mem_val]
abbrev mem_val : Type (g+1) := Qp × val.{g+1}

@[rocq_alias _points_to_r]
def _points_to_r (loc : mblock × ptrofs) (q : DFrac Qp) (mvs : List val.{g+1}) :
    _memRA.{g+1} :=
  let (b, ofs) := loc
  fun _b _ofs =>
    if _b = b ∧ ofs ≤ _ofs ∧ _ofs < ofs + Int.ofNat mvs.length then
      match mvs[(Int.toNat (_ofs - ofs))]? with
      | some v => some (DFracAgree.mk q v)
      | none => none
    else
      none

@[rocq_alias mem_points_to_singleton_r]
def mem_points_to_singleton_r (loc : mblock × ptrofs) (q : DFrac Qp)
    (v : val.{g+1}) : memRA.{g+1} :=
  ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat)
    (discreteFunSingleton loc.1
      (discreteFunSingleton loc.2 (some (DFracAgree.mk q v)))))

@[rocq_alias mem_points_to_singleton]
def mem_points_to_singleton (loc : mblock × ptrofs) (q : DFrac Qp)
    (v : val.{g+1}) : iProp «Σ» :=
  let _ : inG memRA.{g+1} «Σ» := memGS.tomemGpreS.mem_inG
  own (memGS.mem_name «Σ») (mem_points_to_singleton_r loc q v)

@[rocq_alias mem_points_to]
def mem_points_to (loc : mblock × ptrofs) (q : DFrac Qp) (vs : List val.{g+1}) :
    iProp «Σ» :=
  let (blk, ofs) := loc
  iprop([∗list] i ↦ v ∈ vs,
    mem_points_to_singleton («Σ» := «Σ»)
      (blk, ofs + Int.ofNat i) q v)

private theorem mem_points_to_singleton_op_eq (loc : mblock × ptrofs) (q₁ q₂ : Qp)
    (v : val.{g+1}) :
    (iprop(mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own q₁) v ∗
      mem_points_to_singleton («Σ» := «Σ»)
          loc (DFrac.own q₂) v : iProp «Σ»)) =
        mem_points_to_singleton («Σ» := «Σ»)
          loc (DFrac.own (q₁ + q₂)) v := by
    unfold mem_points_to_singleton
    change (iprop(own (memGS.mem_name «Σ»)
          (mem_points_to_singleton_r loc (DFrac.own q₁) v) ∗
        own (memGS.mem_name «Σ»)
          (mem_points_to_singleton_r loc (DFrac.own q₂) v) : iProp «Σ»)) =
      own (memGS.mem_name «Σ»)
        (mem_points_to_singleton_r loc (DFrac.own (q₁ + q₂)) v)
    rw [← own_op (memGS.mem_name «Σ»)
      (mem_points_to_singleton_r loc (DFrac.own q₁) v)
      (mem_points_to_singleton_r loc (DFrac.own q₂) v)]
    unfold mem_points_to_singleton_r
    let a₁ : _memRA.{g+1} :=
      discreteFunSingleton loc.1
        (discreteFunSingleton loc.2 (some (DFracAgree.mk (DFrac.own q₁) v)))
    let a₂ : _memRA.{g+1} :=
      discreteFunSingleton loc.1
        (discreteFunSingleton loc.2 (some (DFracAgree.mk (DFrac.own q₂) v)))
    let a₁₂ : _memRA.{g+1} :=
      discreteFunSingleton loc.1
        (discreteFunSingleton loc.2 (some (DFracAgree.mk (DFrac.own (q₁ + q₂)) v)))
    apply congrArg (fun r : memRA.{g+1} => own (memGS.mem_name «Σ») r)
    change ULift.up ((Discrete.Auth.frag (F := Iris.Discrete.PNat) a₁ : MemInnerRA.{g+1}) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat) a₂) =
      ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat) a₁₂)
    apply congrArg ULift.up
    rw [← Discrete.Auth.frag_op]
    unfold a₁ a₂ a₁₂
    rw [discreteFunSingletonOp]
    rw [discreteFunSingletonOp]
    rw [← OptionCMRA.some_op]
    rw [← DFracAgree.mk_op (DFrac.own q₁) (DFrac.own q₂) v]
    rfl

@[rocq_alias mem_points_to_singleton_fractional]
instance mem_points_to_singleton_fractional (l : mblock × ptrofs) (v : val.{g+1}) :
    Iris.Fractional (PROP := iProp «Σ»)
      (fun q => mem_points_to_singleton («Σ» := «Σ»)
        l (DFrac.own q) v) where
  fractional q₁ q₂ := by
    rw [mem_points_to_singleton_op_eq («Σ» := «Σ»)
      l q₁ q₂ v]
    exact BIBase.BiEntails.rfl

@[rocq_alias mem_points_to_singleton_as_fractional]
instance mem_points_to_singleton_as_fractional (l : mblock × ptrofs) (v : val.{g+1})
    (q : Qp) :
    Iris.AsFractional (PROP := iProp «Σ»)
      (mem_points_to_singleton («Σ» := «Σ»)
        l (DFrac.own q) v) ioΦ
      (fun q => mem_points_to_singleton («Σ» := «Σ»)
        l (DFrac.own q) v) ioq q where
  as_fractional := by
    exact BIBase.BiEntails.rfl
  as_fractional_fractional :=
    mem_points_to_singleton_fractional («Σ» := «Σ»)
      l v

  @[rocq_alias mem_points_to_persistent]
  instance mem_points_to_persistent (loc : mblock × ptrofs) (v : val.{g+1}) :
      Persistent (mem_points_to_singleton («Σ» := «Σ»)
        loc DFrac.discard v) := by
    unfold mem_points_to_singleton
    change Persistent (own (memGS.mem_name «Σ»)
      (mem_points_to_singleton_r loc DFrac.discard v))
    unfold mem_points_to_singleton_r
    exact own_core_persistent (memGS.mem_name «Σ») _

  private theorem mem_points_to_singleton_valid_2_sep (loc : mblock × ptrofs)
      (q₁ q₂ : DFrac Qp) (v₁ v₂ : val.{g+1}) :
      (iprop(mem_points_to_singleton («Σ» := «Σ») loc q₁ v₁ ∗
        mem_points_to_singleton («Σ» := «Σ») loc q₂ v₂ : iProp «Σ»)) ⊢
        (iprop(⌜✓ (q₁ • q₂) ∧ v₁ = v₂⌝) : iProp «Σ») := by
    let r₁ := mem_points_to_singleton_r loc q₁ v₁
    let r₂ := mem_points_to_singleton_r loc q₂ v₂
    unfold mem_points_to_singleton
    change (iprop(own (memGS.mem_name «Σ») r₁ ∗
        own (memGS.mem_name «Σ») r₂ : iProp «Σ»)) ⊢
        (iprop(⌜✓ (q₁ • q₂) ∧ v₁ = v₂⌝) : iProp «Σ»)
    refine BIBase.Entails.trans
      (own_valid_2 («Σ» := «Σ») (memGS.mem_name «Σ») r₁ r₂) ?_
    apply pure_mono
    intro hv
    unfold r₁ r₂ mem_points_to_singleton_r at hv
    let a₁ : _memRA.{g+1} :=
      discreteFunSingleton loc.1
        (discreteFunSingleton loc.2 (some (DFracAgree.mk q₁ v₁)))
    let a₂ : _memRA.{g+1} :=
      discreteFunSingleton loc.1
        (discreteFunSingleton loc.2 (some (DFracAgree.mk q₂ v₂)))
    change ✓ ((Discrete.Auth.frag (F := Iris.Discrete.PNat) a₁ : MemInnerRA.{g+1}) •
      Discrete.Auth.frag (F := Iris.Discrete.PNat) a₂) at hv
    rw [Discrete.Auth.frag_op_valid] at hv
    unfold a₁ a₂ at hv
    rw [discreteFunSingletonOp, discreteFunSingletonValid] at hv
    rw [discreteFunSingletonOp, discreteFunSingletonValid] at hv
    have hv' : ✓ (DFracAgree.mk q₁ v₁ • DFracAgree.mk q₂ v₂) := by
      simpa using! hv
    exact (DFracAgree.op_valid_L q₁ v₁ q₂ v₂).mp hv'

  private theorem mem_points_to_singleton_valid_2 (loc : mblock × ptrofs)
      (q₁ q₂ : DFrac Qp) (v₁ v₂ : val.{g+1}) :
      ⊢@{iProp «Σ»} iprop(mem_points_to_singleton («Σ» := «Σ») loc q₁ v₁ -∗
        mem_points_to_singleton («Σ» := «Σ») loc q₂ v₂ -∗
        ⌜✓ (q₁ • q₂) ∧ v₁ = v₂⌝) := by
    iintro H1 H2
    iapply (mem_points_to_singleton_valid_2_sep loc q₁ q₂ v₁ v₂)
    isplitl [H1]
    · iexact H1
    · iexact H2

instance into_sep_mem_points_to_singleton (loc : mblock × ptrofs) (q₁ q₂ : Qp)
    (v : val.{g+1}) :
    IntoSep
      (mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own (q₁ + q₂)) v)
      (mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own q₁) v)
      (mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own q₂) v) where
  into_sep := by
    rw [← mem_points_to_singleton_op_eq («Σ» := «Σ») loc q₁ q₂ v]

instance from_sep_mem_points_to_singleton (loc : mblock × ptrofs) (q₁ q₂ : Qp)
    (v : val.{g+1}) :
    FromSep
      (mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own (q₁ + q₂)) v)
      (mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own q₁) v)
      (mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own q₂) v) where
  from_sep := by
    rw [← mem_points_to_singleton_op_eq («Σ» := «Σ») loc q₁ q₂ v]

instance (priority := default - 10) combine_sep_as_mem_points_to_singleton
    (loc : mblock × ptrofs) (q₁ q₂ : Qp) (v : val.{g+1}) :
    CombineSepAs
      (mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own q₁) v)
      (mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own q₂) v)
      (mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own (q₁ + q₂)) v) where
  combine_sep_as := by
    rw [← mem_points_to_singleton_op_eq («Σ» := «Σ») loc q₁ q₂ v]

instance combine_sep_gives_mem_points_to_singleton
    (loc : mblock × ptrofs) (q₁ q₂ : Qp) (v₁ v₂ : val.{g+1}) :
    CombineSepGives
      (mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own q₁) v₁)
      (mem_points_to_singleton («Σ» := «Σ») loc (DFrac.own q₂) v₂)
        (iprop(⌜Iris.Discrete.Fraction.Proper (q₁ + q₂) ∧ v₁ = v₂⌝) : iProp «Σ») where
    combine_sep_gives := by
      refine BIBase.Entails.trans
        (mem_points_to_singleton_valid_2_sep (loc := loc)
          (q₁ := DFrac.own q₁) (q₂ := DFrac.own q₂) v₁ v₂) ?_
      refine BIBase.Entails.trans (pure_mono ?_) persistently_pure.2
      intro hv
      exact hv

@[rocq_alias mem_points_to_singleton_agree]
theorem mem_points_to_singleton_agree (loc : mblock × ptrofs) (q1 q2 : DFrac Qp)
    (v1 v2 : val.{g+1}) :
    ⊢@{iProp «Σ»} iprop(mem_points_to_singleton («Σ» := «Σ»)
        loc q1 v1 -∗
        mem_points_to_singleton («Σ» := «Σ»)
          loc q2 v2 -∗ ⌜v1 = v2⌝) := by
    iintro H1 H2
    ihave Hv := (mem_points_to_singleton_valid_2 loc q1 q2 v1 v2)
    ihave Hv := Hv $$ H1
    ihave Hv := Hv $$ H2
    icases Hv with %hv
    ipure_intro
    exact hv.2

@[rocq_alias mem_points_to_singleton_valid]
theorem mem_points_to_singleton_valid (loc : mblock × ptrofs) (q1 q2 : Qp)
    (v1 v2 : val.{g+1}) :
    ⊢@{iProp «Σ»} iprop(mem_points_to_singleton («Σ» := «Σ»)
        loc (DFrac.own q1) v1 -∗
        mem_points_to_singleton («Σ» := «Σ»)
          loc (DFrac.own q2) v2 -∗
        ⌜Iris.Discrete.Fraction.Proper (q1 + q2)⌝) := by
    iintro H1 H2
    ihave Hv := (mem_points_to_singleton_valid_2 loc
      (DFrac.own q1) (DFrac.own q2) v1 v2)
    ihave Hv := Hv $$ H1
    ihave Hv := Hv $$ H2
    icases Hv with %hv
    ipure_intro
    exact hv.1

@[rocq_alias mem_init_auth_r_valid]
theorem mem_init_auth_r_valid (genv : GEnv.t.{g+1}) (blk : mblock) (ofs : ptrofs)
    (v : Z.{g+1}) :
      mem_init_val genv blk ofs = some v →
        mem_points_to_singleton_r (blk, ofs) (DFrac.own (1 : Qp)) (Vint v.down) ≼
        mem_init_frag_r genv := by
    intro hinit
    unfold mem_points_to_singleton_r mem_init_frag_r
    apply ulift_included
    apply Discrete.Auth.frag_inc_of_inc
    let full : _memRA.{g+1} := fun blk' ofs' =>
      match mem_init_val genv blk' ofs' with
      | some gv => some (DFracAgree.mk (DFrac.own (1 : Qp)) (Vint gv.down))
      | none => none
    let frame : _memRA.{g+1} := fun blk' ofs' =>
      if blk = blk' ∧ ofs = ofs' then none else full blk' ofs'
    refine ⟨frame, ?_⟩
    funext blk' ofs'
    unfold frame
    by_cases hcell : blk = blk' ∧ ofs = ofs'
    · rcases hcell with ⟨hb, ho⟩
      subst blk'
      subst ofs'
      simp [hinit, full, discreteFunSingleton]
      exact (Discrete.CMRA.unit_right_id _).symm
    · by_cases hb : blk = blk'
      · subst blk'
        have hofs : ofs ≠ ofs' := by
          intro ho
          exact hcell ⟨rfl, ho⟩
        simp [discreteFunSingleton, full, hofs]
        exact Discrete.CMRA.unit_left_id.symm
      · simp [discreteFunSingleton, full, hb]
        exact Discrete.CMRA.unit_left_id.symm

end MemRA

section SynMem

variable {Γ : HRA.{g+2}} {α : GAT.t.{g+2}}
variable [SPropiProp.synG Γ α]
variable [MG : memGS Γ.toGRA]

@[rocq_alias syn_mem_points_to_singleton]
def syn_mem_points_to_singleton {n : level} (loc : mblock × ptrofs) (q : DFrac Qp)
    (v : val.{g+1}) : GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := memRA.{g+1}) (INM := inGΓ_mem (Γ := Γ))
    (memGS.mem_name Γ.toGRA) (mem_points_to_singleton_r loc q v)

@[rocq_alias syn_mem_points_to]
def syn_mem_points_to {τ : TypG.t.{g+2}} [SPropBi.synG τ α] {n : level}
    (loc : mblock × ptrofs) (q : DFrac Qp)
    (vs : List val.{g+1}) : GTerm.t α n :=
  SPropBi.syn_big_sepL (τ := τ)
    (fun i v => syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
      (loc.1, loc.2 + Int.ofNat i) q v) vs

variable {«Σ» : GRA.{g+2}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [SPropiProp.semG Γ α «Σ» β]
variable [SPropBi.synG τ α] [SPropBi.semG τ α (iProp «Σ») β]

@[rocq_alias mem_points_to_singleton_red]
instance mem_points_to_singleton_red (n : level) (loc : mblock × ptrofs) (q : DFrac Qp)
    (v : val.{g+1}) :
    SLRed n (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n) loc q v)
      (let _ : memGS «Σ» := subHG_memGS (Γ := Γ) («Σ» := «Σ») MG
       mem_points_to_singleton («Σ» := «Σ») loc q v) where
  sl_red := by
    show (GTermSem.t (β := β) n
      (syn_mem_points_to_singleton (Γ := Γ) (α := α) loc q v) : iProp «Σ») ⊣⊢ _
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := memRA.{g+1}) (INM := inGΓ_mem (Γ := Γ)) n
      (memGS.mem_name Γ.toGRA) (mem_points_to_singleton_r loc q v)).sl_red
    unfold syn_mem_points_to_singleton mem_points_to_singleton subHG_memGS
    exact h

@[rocq_alias mem_points_to_red]
instance mem_points_to_red (n : level) (loc : mblock × ptrofs) (q : DFrac Qp)
    (vs : List val.{g+1}) :
    SLRed n (syn_mem_points_to (Γ := Γ) (α := α) (τ := τ) (n := n) loc q vs)
      (let _ : memGS «Σ» := subHG_memGS (Γ := Γ) («Σ» := «Σ») MG
       mem_points_to («Σ» := «Σ») loc q vs) where
  sl_red := by
    let f : Nat → val.{g+1} → GTerm.t α n :=
      fun i v => syn_mem_points_to_singleton (Γ := Γ) (α := α)
        (n := n) (loc.1, loc.2 + Int.ofNat i) q v
    let P : Nat → val.{g+1} → iProp «Σ» :=
      fun i v =>
        let _ : memGS «Σ» := subHG_memGS (Γ := Γ) («Σ» := «Σ») MG
        mem_points_to_singleton («Σ» := «Σ») (loc.1, loc.2 + Int.ofNat i) q v
    unfold syn_mem_points_to mem_points_to
    change (GTermSem.t (β := β) n (SPropBi.syn_big_sepL (τ := τ) f vs) :
        iProp «Σ») ⊣⊢ Iris.BI.bigSepL P vs
    haveI hf : ∀ i v, SLRed n (f i v) (P i v) := by
      intro i v
      infer_instance
    have Hred : SLRed n (SPropBi.syn_big_sepL (τ := τ) f vs)
        (Iris.BI.bigSepL P vs) := inferInstance
    exact Hred.sl_red

end SynMem

attribute [irreducible] mem_points_to_singleton_r

namespace MemA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [memGS «Σ»]

@[rocq_alias MemA.alloc]
def alloc : fspec.{g+1} «Σ» :=
  fspec_simple (X := ULift.{g+1,0} Nat) (fun sz =>
    ((fun arg => iprop(⌜arg = (([Vint (Int.ofNat sz.down)] : List val.{g+1})↑) ∧
        8 * Int.ofNat sz.down < modulus_64⌝)),
     (fun ret => iprop(∃ b : mblock,
        ⌜ret = (((Vptr (b, 0) : val.{g+1})↑) : Any.t.{g+1})⌝ ∗
        mem_points_to («Σ» := «Σ»)
          (b, 0) (DFrac.own (1 : Qp)) (List.replicate sz.down Vundef)))))

@[rocq_alias MemA.free]
def free : fspec.{g+1} «Σ» :=
  fspec_simple (X := mblock × ptrofs × val.{g+1}) (fun x =>
    let b := x.1
    let ofs := x.2.1
    let v := x.2.2
    ((fun arg => iprop(⌜arg = (([Vptr (b, ofs)] : List val.{g+1})↑)⌝ ∗
        mem_points_to_singleton («Σ» := «Σ»)
          (b, ofs) (DFrac.own (1 : Qp)) v)),
     (fun ret => iprop(⌜ret = (((Vint 0 : val.{g+1})↑) : Any.t.{g+1})⌝))))

@[rocq_alias MemA.load]
def load : fspec.{g+1} «Σ» :=
  fspec_simple (X := mblock × ptrofs × Qp × val.{g+1}) (fun x =>
    let b := x.1
    let ofs := x.2.1
    let q := x.2.2.1
    let v := x.2.2.2
    ((fun arg => iprop(⌜arg = (([Vptr (b, ofs)] : List val.{g+1})↑)⌝ ∗
        mem_points_to_singleton («Σ» := «Σ»)
          (b, ofs) (DFrac.own q) v)),
     (fun ret => iprop(mem_points_to_singleton («Σ» := «Σ»)
        (b, ofs) (DFrac.own q) v ∗
        ⌜ret = ((v↑) : Any.t.{g+1})⌝))))

@[rocq_alias MemA.store]
def store : fspec.{g+1} «Σ» :=
  fspec_simple (X := mblock × ptrofs × val.{g+1} × val.{g+1}) (fun x =>
    let b := x.1
    let ofs := x.2.1
    let v_old := x.2.2.1
    let v_new := x.2.2.2
    ((fun arg => iprop(⌜arg = (([Vptr (b, ofs), v_new] : List val.{g+1})↑)⌝ ∗
        mem_points_to_singleton («Σ» := «Σ»)
          (b, ofs) (DFrac.own (1 : Qp)) v_old)),
     (fun ret => iprop(mem_points_to_singleton («Σ» := «Σ»)
        (b, ofs) (DFrac.own (1 : Qp)) v_new ∗
        ⌜ret = (((Vint 0 : val.{g+1})↑) : Any.t.{g+1})⌝))))

@[rocq_alias MemA.val_r]
def val_r (arg : val.{g+1}) (q : Qp) (v : val.{g+1}) : iProp «Σ» :=
  match arg with
  | Vptr (b, ofs) =>
      mem_points_to_singleton («Σ» := «Σ»)
        (b, ofs) (DFrac.own q) v
  | _ => iprop(True)

@[rocq_alias MemA.compare_val]
def compare_val (v0 v1 : val.{g+1}) : val.{g+1} :=
  match v0, v1 with
  | Vint i0, Vint i1 => Vint (if i0 = i1 then 1 else 0)
  | Vint 0, Vptr _ => Vint 0
  | Vptr _, Vint 0 => Vint 0
  | Vptr (b0, ofs0), Vptr (b1, ofs1) =>
      if b0 = b1 ∧ ofs0 = ofs1 then Vint 1 else Vint 0
  | _, _ => Vundef

@[rocq_alias MemA.cmp]
def cmp : fspec.{g+1} «Σ» :=
  fspec_simple (X := val.{g+1} × val.{g+1} × Int × iProp «Σ») (fun x =>
    let v1 := x.1
    let v2 := x.2.1
    let succ := x.2.2.1
    let E := x.2.2.2
    ((fun arg => iprop(⌜arg = (([v1, v2] : List val.{g+1})↑) ∧
            compare_val v1 v2 =
            Vint succ⌝ ∗ E ∗
        (E ==∗ ∃ q0 : Qp, ∃ q1 : Qp, ∃ v1' : val.{g+1},
          ∃ v2' : val.{g+1},
          val_r («Σ» := «Σ») v1 q0 v1' ∗
          val_r («Σ» := «Σ») v2 q1 v2' ∗
          (val_r («Σ» := «Σ») v1 q0 v1' ∗
           val_r («Σ» := «Σ») v2 q1 v2'
            ==∗ E)))),
     (fun ret => iprop(⌜ret = (((Vint succ : val.{g+1})↑) : Any.t.{g+1})⌝ ∗ E))))

@[rocq_alias MemA.cas]
def cas : fspec.{g+1} «Σ» :=
  fspec_simple
    (X := mblock × ptrofs × val.{g+1} × val.{g+1} × val.{g+1} × Int × iProp «Σ»)
    (fun x =>
      let b := x.1
      let ofs := x.2.1
      let v_cur := x.2.2.1
      let v_old := x.2.2.2.1
      let v_new := x.2.2.2.2.1
      let succ := x.2.2.2.2.2.1
      let E := x.2.2.2.2.2.2
      ((fun arg => iprop(⌜arg = (([Vptr (b, ofs), v_old, v_new] : List val.{g+1})↑) ∧
              compare_val v_cur v_old = Vint succ⌝ ∗
          mem_points_to_singleton («Σ» := «Σ»)
            (b, ofs) (DFrac.own (1 : Qp)) v_cur ∗ E ∗
          (E ==∗ ∃ q0 : Qp, ∃ q1 : Qp, ∃ v0 : val.{g+1},
            ∃ v1 : val.{g+1},
            val_r («Σ» := «Σ») v_cur q0 v0 ∗
            val_r («Σ» := «Σ») v_old q1 v1 ∗
            (val_r («Σ» := «Σ») v_cur q0 v0 ∗
             val_r («Σ» := «Σ») v_old q1 v1
              ==∗ E)))),
       (fun ret => iprop(⌜ret = ((v_cur↑) : Any.t.{g+1})⌝ ∗
          mem_points_to_singleton («Σ» := «Σ»)
            (b, ofs) (DFrac.own (1 : Qp))
            (if succ = 1 then v_new else v_cur) ∗ E))))

@[rocq_alias MemA.scopes]
def scopes : List String := ["Mem"]

@[rocq_alias MemA.mask]
def mask : emask.{g+1} «Σ» :=
  msk_scp scopes (CFilter.msk_filter_in (∅ : GSet String) msk_true)

omit [memGS «Σ»] in
theorem mask_img : img_msk (mask («Σ» := «Σ»)) := by
  unfold img_msk
  constructor
  · intro T
    simp [mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_core_cris_eq]
  constructor
  · intro T
    simp [mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_core_cris_eq]
  constructor
  · intro P
    simp [mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_ag_cris_eq]
  constructor
  · intro r
    simp [mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_ag_cris_eq]
  · intro P
    simp [mask, msk_scp, CFilter.msk_filter_in, msk_true,
      subevent_ag_cris_eq]

@[rocq_alias MemA.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name MemHdr.alloc.{g+1}),
        some (mask,
          (fsp_some (alloc («Σ» := «Σ»)),
            fbody_trivial))),
     (fname.funid (fn_name MemHdr.free.{g+1}),
        some (mask,
          (fsp_some (free («Σ» := «Σ»)),
            fbody_trivial))),
     (fname.funid (fn_name MemHdr.load.{g+1}),
        some (mask,
          (fsp_some (load («Σ» := «Σ»)),
            fbody_trivial))),
     (fname.funid (fn_name MemHdr.store.{g+1}),
        some (mask,
          (fsp_some (store («Σ» := «Σ»)),
            fbody_trivial))),
     (fname.funid (fn_name MemHdr.cmp.{g+1}),
        some (mask,
          (fsp_some (cmp («Σ» := «Σ»)),
            fbody_trivial))),
     (fname.funid (fn_name MemHdr.cas.{g+1}),
        some (mask,
          (fsp_some (cas («Σ» := «Σ»)),
            fbody_trivial)))]

private theorem fnsems_lookup_mask {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems («Σ» := «Σ»)) fno = some (some x) →
      x.1 = mask («Σ» := «Σ») := by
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

omit [memGS «Σ»] in
private theorem msk_filter_out_mask (bl : GSet String) :
    CFilter.msk_filter_out bl (mask («Σ» := «Σ»)) =
      mask («Σ» := «Σ») := by
  funext X e
  cases e with
  | inl1 ag =>
      rfl
  | inr1 rest =>
      cases rest with
      | inl1 c =>
          cases c with
          | Call fn arg =>
              simp [CFilter.msk_filter_out, mask, msk_scp, CFilter.msk_filter_in,
                LawfulSet.mem_empty, bool_decide_False]
          | Spawn fn arg =>
              simp [CFilter.msk_filter_out, mask, msk_scp, CFilter.msk_filter_in,
                LawfulSet.mem_empty, bool_decide_False]
          | Yield tid =>
              rfl
          | GetTid =>
              rfl
      | inr1 rest =>
          cases rest with
          | inl1 pg =>
              rfl
          | inr1 core =>
              rfl

@[rocq_alias MemA.smod]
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
      cases hlookup : PartialMap.get? (fnsems («Σ» := «Σ»)) fno with
      | none =>
          simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none =>
              simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (fno := fno) (x := y) hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [mask, msk_scp, subevent_pg_cris_eq]
                  at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [mask, msk_scp, subevent_pg_cris_eq]
                  at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{g+1}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias MemA.init_cond]
def init_cond (genv : GEnv.t.{g+1}) : iProp «Σ» :=
  mem_init_auth genv

@[rocq_alias MemA.t]
def t (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (smod («Σ» := «Σ»))

@[rocq_alias MemA.filter_prophecy]
theorem filter_prophecy (mn : String) (sp : specmap.{g+1} «Σ») :
    CFilter.filter (Prophecy.exports mn)
      (t (Γ := Γ) (α := α) (β := β) (τ := τ) sp) =
    t (Γ := Γ) (α := α) (β := β) (τ := τ) sp := by
  apply Mod.t_eq
  · rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fno
    unfold CFilter.filter t SMod.to_mod Mod.fnsems SMod.fnsems smod
    simp only [Std.ExtTreeMap.getElem?_map]
    cases hfn : (fnsems («Σ» := «Σ»))[fno]? with
    | none =>
        simp
    | some opt =>
        cases opt with
        | none =>
            simp
        | some x =>
            have hmask := fnsems_lookup_mask (fno := fno) (x := x) hfn
            cases x with
            | mk msk bd =>
                simp [SMod.fnsem_to_mod, CFilter.filter_fnsem]
                have hmask' : msk = mask («Σ» := «Σ») := by
                  simpa using hmask
                rw [hmask']
                exact msk_filter_out_mask («Σ» := «Σ») (Prophecy.exports mn)
  · rfl

@[rocq_alias MemA.filter_helping]
theorem filter_helping (mn : String) (sp : specmap.{g+1} «Σ») :
    CFilter.filter (Helping.exports mn)
      (t (Γ := Γ) (α := α) (β := β) (τ := τ) sp) =
    t (Γ := Γ) (α := α) (β := β) (τ := τ) sp := by
  apply Mod.t_eq
  · rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fno
    unfold CFilter.filter t SMod.to_mod Mod.fnsems SMod.fnsems smod
    simp only [Std.ExtTreeMap.getElem?_map]
    cases hfn : (fnsems («Σ» := «Σ»))[fno]? with
    | none =>
        simp
    | some opt =>
        cases opt with
        | none =>
            simp
        | some x =>
            have hmask := fnsems_lookup_mask (fno := fno) (x := x) hfn
            cases x with
            | mk msk bd =>
                simp [SMod.fnsem_to_mod, CFilter.filter_fnsem]
                have hmask' : msk = mask («Σ» := «Σ») := by
                  simpa using hmask
                rw [hmask']
                exact msk_filter_out_mask («Σ» := «Σ») (Helping.exports mn)
  · rfl

end MemA

end

end CRIS
