/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Concurrent.EliminationStack.StackHeader
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Library.Helping.HelpingTactics
public import CRIS.Library.Scheduler.Atomic
public import CRIS.Library.Scheduler.SchA
public import CRIS.IrisCompat.Algebra.Auth
public import CRIS.IrisCompat.Algebra.Excl
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract elimination stack module

Lean port of `concurrent/elimination_stack/StackA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

/-! ## Stack resource algebra -/

abbrev stackTokRA.{g} : Type (g+2) :=
  ULift.{g+2,0} (Iris.Discrete.Excl Unit)

abbrev stackStateInnerRA.{g} : Type (g+1) :=
  Discrete.Auth Iris.Discrete.PNat (Option (Iris.Discrete.Excl (List val.{g+1})))

abbrev stackStateRA.{g} : Type (g+2) :=
  ULift.{g+2,g+1} stackStateInnerRA.{g}

@[rocq_alias stackG]
class stackG.{g} («Σ» : GRA.{g+2}) where
  stack_tokG : inG stackTokRA.{g} «Σ»
  stack_stateG : inG stackStateRA.{g} «Σ»
  stack_helpingG : helpingGpreS.{g} «Σ»

attribute [reducible, instance]
  stackG.stack_tokG stackG.stack_stateG stackG.stack_helpingG

@[reducible, rocq_alias stackΓ]
noncomputable def stackΓ.{g} : HRA.{g+2} where
  len := 4
  lookup
    | 0 => ⟨stackTokRA.{g}, inferInstance⟩
    | 1 => ⟨stackStateRA.{g}, inferInstance⟩
    | 2 => ⟨helpingRA.{g}, inferInstance⟩
    | _ => ⟨helpingTokenRA.{g}, inferInstance⟩

@[rocq_alias subG_stackG]
instance subG_stackG.{g} («Σ» : GRA.{g+2})
    [subG (stackΓ.{g}).toGRA «Σ»] : stackG.{g} «Σ» where
  stack_tokG :=
    inG_ofSubGIndex («Σ₁» := (stackΓ.{g}).toGRA) («Σ₂» := «Σ») 0
  stack_stateG :=
    inG_ofSubGIndex («Σ₁» := (stackΓ.{g}).toGRA) («Σ₂» := «Σ») 1
  stack_helpingG :=
    { helping_inG :=
        inG_ofSubGIndex («Σ₁» := (stackΓ.{g}).toGRA) («Σ₂» := «Σ») 2
      tokenG :=
        inG_ofSubGIndex («Σ₁» := (stackΓ.{g}).toGRA) («Σ₂» := «Σ») 3 }

@[rocq_alias stackGS]
class stackGS.{g} («Σ» : GRA.{g+2}) extends stackG.{g} «Σ» where
  stack_helpingGS : helpingGS.{g} «Σ»

attribute [reducible, instance] stackGS.stack_helpingGS

@[reducible]
noncomputable def subHG_stackG.{g} {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
    [subHG Γ «Σ»] (SG : stackG.{g} Γ.toGRA) : stackG.{g} «Σ» where
  stack_tokG := by
    let _ : inG stackTokRA.{g} Γ.toGRA := SG.stack_tokG
    exact in_subG_general Γ «Σ» (M := stackTokRA.{g})
  stack_stateG := by
    let _ : inG stackStateRA.{g} Γ.toGRA := SG.stack_stateG
    exact in_subG_general Γ «Σ» (M := stackStateRA.{g})
  stack_helpingG := subHG_helpingGpreS SG.stack_helpingG

@[reducible]
noncomputable def subHG_stackGS.{g} {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
    [subHG Γ «Σ»] (SG : stackGS.{g} Γ.toGRA) : stackGS.{g} «Σ» where
  tostackG := subHG_stackG SG.tostackG
  stack_helpingGS := subHG_helpingGS SG.stack_helpingGS

noncomputable instance inGΓ_stackTok {Γ : HRA.{g+2}} [SG : stackG.{g} Γ.toGRA] :
    inG stackTokRA.{g} Γ.toGRA :=
  SG.stack_tokG

noncomputable instance inGΓ_stackState {Γ : HRA.{g+2}} [SG : stackG.{g} Γ.toGRA] :
    inG stackStateRA.{g} Γ.toGRA :=
  SG.stack_stateG

abbrev StackSTBlock.{g} : Type (g+1) := ULift.{g+1,0} mblock
abbrev StackSTOfs.{g} : Type (g+1) := ULift.{g+1,0} ptrofs
abbrev StackSTQp.{g} : Type (g+1) := ULift.{g+1,0} Qp
abbrev StackSTInt.{g} : Type (g+1) := ULift.{g+1,0} Int
abbrev StackSTNat.{g} : Type (g+1) := ULift.{g+1,0} Nat
abbrev StackSTGName.{g} : Type (g+1) := ULift.{g+1,0} GName
abbrev StackSTVal.{g} : Type (g+1) := val.{g+1}
abbrev StackSTList.{g} : Type (g+1) := List val.{g+1}

abbrev StackLevelMeta.{g} : Type (g+2) := ULift.{g+2,0} level
abbrev StackPushMeta.{g} : Type (g+2) := ULift.{g+2,g+1} (val.{g+1} × GName)
abbrev StackPopMeta.{g} : Type (g+2) := ULift.{g+2,0} GName
abbrev StackListMeta.{g} : Type (g+2) := ULift.{g+2,g+1} (List val.{g+1})
abbrev StackUnitMeta.{g} : Type (g+2) := ULift.{g+2,0} Unit
abbrev StackJobArgSAny.{g} : Type g := val.{g} × GName

/-! ## Stack predicates -/

section definitions

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [STτ.t.{g+1} τ]
variable [memGS Γ.toGRA] [stackGS.{g} Γ.toGRA] [schGS Γ «Σ» α]

@[rocq_alias offerN]
def offerN (N : Namespace) : Namespace :=
  N .@ "offer"

@[rocq_alias stackN]
def stackN (N : Namespace) : Namespace :=
  N .@ "stack"

def stackStateAuth (l : List val.{g+1}) : stackStateRA.{g} :=
  ULift.up (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
    (some (Excl.excl l)) : stackStateInnerRA.{g})

def stackStateFrag (l : List val.{g+1}) : stackStateRA.{g} :=
  ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat) (some (Excl.excl l)) :
    stackStateInnerRA.{g})

def stackToken : stackTokRA.{g} :=
  ULift.up (Excl.excl (α := Unit) ())

def stack_help_arg_sany (v : val.{g+1}) (γs : GName) : SAny.t.{g} :=
  SAny.upcast (T := StackJobArgSAny.{g}) (StackHdr.val_shrink v, γs)

def stack_help_ret_sany (v : val.{g+1}) : SAny.t.{g} :=
  SAny.upcast (T := val.{g}) (StackHdr.val_shrink v)

@[rocq_alias stack_content]
def stack_content (γs : GName) (l : List val.{g+1}) : iProp «Σ» := by
  letI : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  exact own γs (stackStateFrag l)

@[rocq_alias syn_stack_content]
def syn_stack_content {n : level} (γs : GName) (l : List val.{g+1}) :
    GTerm.t α n := by
  letI : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  exact SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
      (M := stackStateRA.{g}) (INM := inGΓ_stackState (Γ := Γ))
      γs (stackStateFrag l)

@[rocq_alias stack_content_red]
instance stack_content_red (n : level) (γs : GName) (l : List val.{g+1}) :
    SLRed n (syn_stack_content (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) (n := n) γs l)
      (stack_content (Γ := Γ) («Σ» := «Σ») (γs := γs) l) where
  sl_red := by
    letI : SPropiProp.synG Γ α :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
    letI : SPropiProp.semG Γ α «Σ» β :=
      (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := stackStateRA.{g}) (INM := inGΓ_stackState (Γ := Γ)) n γs
      (stackStateFrag l)).sl_red
    unfold syn_stack_content stack_content subHG_stackG
    exact h

omit [memGS Γ.toGRA] in
@[rocq_alias stack_content_exclusive]
theorem stack_content_exclusive (γs : GName) (l₁ l₂ : List val.{g+1}) :
    ⊢@{iProp «Σ»} iprop(stack_content (Γ := Γ) («Σ» := «Σ») γs l₁ -∗
      stack_content (Γ := Γ) («Σ» := «Σ») γs l₂ -∗ False) := by
  letI : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  unfold stack_content
  have Hexclusive :
      (iprop(own γs (stackStateFrag l₁) ∗ own γs (stackStateFrag l₂) :
        iProp «Σ»)) ⊢ iprop(False) := by
    refine BIBase.Entails.trans
      (own_valid_2 («Σ» := «Σ») γs (stackStateFrag l₁) (stackStateFrag l₂)) ?_
    apply pure_mono
    intro Hvalid
    unfold stackStateFrag at Hvalid
    have HvalidInner :
        ✓ ((Discrete.Auth.frag (F := Iris.Discrete.PNat) (some (Excl.excl l₁)) :
              stackStateInnerRA.{g}) •
            Discrete.Auth.frag (F := Iris.Discrete.PNat) (some (Excl.excl l₂))) := Hvalid
    rw [Discrete.Auth.frag_op_valid] at HvalidInner
    change ✓ ((some (Excl.excl l₁) : Option (Excl (List val.{g+1}))) •
      some (Excl.excl l₂)) at HvalidInner
    simpa using! HvalidInner
  iintro Hl1
  iintro Hl2
  iapply Hexclusive
  isplitl [Hl1]
  · iexact Hl1
  · iexact Hl2

@[rocq_alias syn_list_inv]
def syn_list_inv {n : level} : List val.{g+1} → val.{g+1} → GTerm.t α n
  | [], rep =>
      let _ : SPropBi.synG τ α :=
        (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
      SPropBi.syn_pure (τ := τ) (rep = Vint 0)
  | v :: l, rep =>
      let _ : SPropiProp.synG Γ α :=
        (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
      let _ : SPropBi.synG τ α :=
        (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
      SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTBlock.{g}) (fun blk =>
      SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTOfs.{g}) (fun ofs =>
      SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTVal.{g}) (fun rep' =>
      SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTQp.{g}) (fun q₀ =>
      SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTQp.{g}) (fun q₁ =>
      SPropBi.syn_sep (τ := τ)
        (SPropBi.syn_pure (τ := τ) (rep = Vptr (blk.down.down, ofs.down.down)))
        (SPropBi.syn_sep (τ := τ)
          (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
            (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v)
          (SPropBi.syn_sep (τ := τ)
            (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
              (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
              (rep'.down))
            (syn_list_inv l (rep'.down)))))))))

@[rocq_alias list_inv]
def list_inv : List val.{g+1} → val.{g+1} → iProp «Σ»
  | [], rep =>
      iprop(⌜rep = Vint 0⌝)
  | v :: l, rep =>
      let _ : memGS «Σ» :=
        subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
      iprop(∃ blk : mblock, ∃ ofs : ptrofs, ∃ rep' : val.{g+1},
        ∃ q₀ : Qp, ∃ q₁ : Qp,
          ⌜rep = Vptr (blk, ofs)⌝ ∗
          mem_points_to_singleton («Σ» := «Σ») (blk, ofs) (DFrac.own q₀) v ∗
          mem_points_to_singleton («Σ» := «Σ») (blk, ofs + 1)
            (DFrac.own q₁) rep' ∗
          list_inv l rep')

@[rocq_alias list_inv_SLRed]
instance list_inv_SLRed (n : level) (l : List val.{g+1}) (rep : val.{g+1}) :
    SLRed n (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) (n := n) l rep)
      (list_inv (Γ := Γ) («Σ» := «Σ») l rep) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  letI : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  letI : SPropiProp.semG Γ α «Σ» β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
  letI : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  letI : SPropBi.semG τ α (iProp «Σ») β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
  induction l generalizing rep with
  | nil =>
      unfold syn_list_inv list_inv
      change SLRed n (SPropBi.syn_pure (τ := τ) (rep = Vint 0))
        (iprop(⌜rep = Vint 0⌝) : iProp «Σ»)
      infer_instance
  | cons v l ih =>
      unfold syn_list_inv list_inv
      letI : ∀ rep' : val.{g+1},
          SLRed n (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (n := n) l rep')
            (list_inv (Γ := Γ) («Σ» := «Σ») l rep') := ih
      let Pmem1 (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (q₀ : ULift.{g+2,g+1} StackSTQp.{g}) : iProp «Σ» :=
        let _ : memGS «Σ» :=
          subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
        mem_points_to_singleton («Σ» := «Σ»)
          (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v
      let Pmem2 (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g})
          (q₁ : ULift.{g+2,g+1} StackSTQp.{g}) : iProp «Σ» :=
        let _ : memGS «Σ» :=
          subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
        mem_points_to_singleton («Σ» := «Σ»)
          (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
          (rep'.down)
      let Prec (rep' : ULift.{g+2,g+1} StackSTVal.{g}) : iProp «Σ» :=
        list_inv (Γ := Γ) («Σ» := «Σ») l (rep'.down)
      let Ptail2 (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g})
          (q₁ : ULift.{g+2,g+1} StackSTQp.{g}) : iProp «Σ» :=
        BIBase.sep (Pmem2 blk ofs rep' q₁) (Prec rep')
      let Ptail1 (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g})
          (q₀ q₁ : ULift.{g+2,g+1} StackSTQp.{g}) : iProp «Σ» :=
        BIBase.sep (Pmem1 blk ofs q₀) (Ptail2 blk ofs rep' q₁)
      let Pbase (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g})
          (q₀ q₁ : ULift.{g+2,g+1} StackSTQp.{g}) : iProp «Σ» :=
        BIBase.sep (iprop(⌜rep = Vptr (blk.down.down, ofs.down.down)⌝) : iProp «Σ»)
          (Ptail1 blk ofs rep' q₀ q₁)
      haveI hmem1 : ∀ (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (q₀ : ULift.{g+2,g+1} StackSTQp.{g}),
          SLRed n
            (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
              (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v)
            (Pmem1 blk ofs q₀) := by
        intro blk ofs q₀
        unfold Pmem1
        infer_instance
      haveI hmem2 : ∀ (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g})
          (q₁ : ULift.{g+2,g+1} StackSTQp.{g}),
          SLRed n
            (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
              (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
              (rep'.down))
            (Pmem2 blk ofs rep' q₁) := by
        intro blk ofs rep' q₁
        unfold Pmem2
        infer_instance
      haveI hrec : ∀ (rep' : ULift.{g+2,g+1} StackSTVal.{g}),
          SLRed n
            (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
              (β := β) (τ := τ) (n := n) l (rep'.down))
            (Prec rep') := by
        intro rep'
        unfold Prec
        infer_instance
      haveI htail2 : ∀ (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g})
          (q₁ : ULift.{g+2,g+1} StackSTQp.{g}),
          SLRed n
            (SPropBi.syn_sep (τ := τ)
              (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
                (rep'.down))
              (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (n := n) l (rep'.down)))
            (Ptail2 blk ofs rep' q₁) := by
        intro blk ofs rep' q₁
        unfold Ptail2
        infer_instance
      haveI htail1 : ∀ (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g})
          (q₀ q₁ : ULift.{g+2,g+1} StackSTQp.{g}),
          SLRed n
            (SPropBi.syn_sep (τ := τ)
              (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v)
              (SPropBi.syn_sep (τ := τ)
                (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                  (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
                  (rep'.down))
                (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) (n := n) l (rep'.down))))
            (Ptail1 blk ofs rep' q₀ q₁) := by
        intro blk ofs rep' q₀ q₁
        unfold Ptail1
        infer_instance
      haveI hbase : ∀ (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g})
          (q₀ q₁ : ULift.{g+2,g+1} StackSTQp.{g}),
          SLRed n
            (SPropBi.syn_sep (τ := τ)
              (SPropBi.syn_pure (τ := τ) (rep = Vptr (blk.down.down, ofs.down.down)))
              (SPropBi.syn_sep (τ := τ)
                (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                  (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v)
                (SPropBi.syn_sep (τ := τ)
                  (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                    (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
                    (rep'.down))
                  (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := n) l
                    (rep'.down)))))
            (Pbase blk ofs rep' q₀ q₁) := by
        intro blk ofs rep' q₀ q₁
        unfold Pbase
        infer_instance
      haveI hq₁ : ∀ (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g})
          (q₀ : ULift.{g+2,g+1} StackSTQp.{g}),
          SLRed n
            (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTQp.{g}) (fun q₁ =>
            SPropBi.syn_sep (τ := τ)
              (SPropBi.syn_pure (τ := τ) (rep = Vptr (blk.down.down, ofs.down.down)))
              (SPropBi.syn_sep (τ := τ)
                (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                  (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v)
                (SPropBi.syn_sep (τ := τ)
                  (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                    (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
                    (rep'.down))
                  (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := n) l
                    (rep'.down))))))
            (BIBase.exists (fun q₁ : ULift.{g+2,g+1} StackSTQp.{g} =>
              Pbase blk ofs rep' q₀ q₁)) := by
        intro blk ofs rep' q₀
        exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
          (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTQp.{g}) _ _
          (hf := fun z => hbase blk ofs rep' q₀ z)
      haveI hq₀ : ∀ (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g})
          (rep' : ULift.{g+2,g+1} StackSTVal.{g}),
          SLRed n
            (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTQp.{g}) (fun q₀ =>
            SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTQp.{g}) (fun q₁ =>
            SPropBi.syn_sep (τ := τ)
              (SPropBi.syn_pure (τ := τ) (rep = Vptr (blk.down.down, ofs.down.down)))
              (SPropBi.syn_sep (τ := τ)
                (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                  (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v)
                (SPropBi.syn_sep (τ := τ)
                  (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                    (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
                    (rep'.down))
                  (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := n) l
                    (rep'.down)))))))
            (BIBase.exists (fun q₀ : ULift.{g+2,g+1} StackSTQp.{g} =>
              BIBase.exists (fun q₁ : ULift.{g+2,g+1} StackSTQp.{g} =>
                Pbase blk ofs rep' q₀ q₁))) := by
        intro blk ofs rep'
        exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
          (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTQp.{g}) _ _
          (hf := fun z => hq₁ blk ofs rep' z)
      haveI hrep : ∀ (blk : ULift.{g+2,g+1} StackSTBlock.{g})
          (ofs : ULift.{g+2,g+1} StackSTOfs.{g}),
          SLRed n
            (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTVal.{g}) (fun rep' =>
            SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTQp.{g}) (fun q₀ =>
            SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTQp.{g}) (fun q₁ =>
            SPropBi.syn_sep (τ := τ)
              (SPropBi.syn_pure (τ := τ) (rep = Vptr (blk.down.down, ofs.down.down)))
              (SPropBi.syn_sep (τ := τ)
                (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                  (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v)
                (SPropBi.syn_sep (τ := τ)
                  (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                    (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
                    (rep'.down))
                  (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := n) l
                    (rep'.down))))))))
            (BIBase.exists (fun rep' : ULift.{g+2,g+1} StackSTVal.{g} =>
              BIBase.exists (fun q₀ : ULift.{g+2,g+1} StackSTQp.{g} =>
              BIBase.exists (fun q₁ : ULift.{g+2,g+1} StackSTQp.{g} =>
                Pbase blk ofs rep' q₀ q₁)))) := by
        intro blk ofs
        exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
          (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTVal.{g}) _ _
          (hf := fun z => hq₀ blk ofs z)
      haveI hofs : ∀ (blk : ULift.{g+2,g+1} StackSTBlock.{g}),
          SLRed n
            (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTOfs.{g}) (fun ofs =>
            SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTVal.{g}) (fun rep' =>
            SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTQp.{g}) (fun q₀ =>
            SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTQp.{g}) (fun q₁ =>
            SPropBi.syn_sep (τ := τ)
              (SPropBi.syn_pure (τ := τ) (rep = Vptr (blk.down.down, ofs.down.down)))
              (SPropBi.syn_sep (τ := τ)
                (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                  (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v)
                (SPropBi.syn_sep (τ := τ)
                  (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                    (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
                    (rep'.down))
                  (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                    (β := β) (τ := τ) (n := n) l
                    (rep'.down)))))))))
            (BIBase.exists (fun ofs : ULift.{g+2,g+1} StackSTOfs.{g} =>
              BIBase.exists (fun rep' : ULift.{g+2,g+1} StackSTVal.{g} =>
              BIBase.exists (fun q₀ : ULift.{g+2,g+1} StackSTQp.{g} =>
              BIBase.exists (fun q₁ : ULift.{g+2,g+1} StackSTQp.{g} =>
                Pbase blk ofs rep' q₀ q₁))))) := by
        intro blk
        exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
          (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTOfs.{g}) _ _
          (hf := fun z => hrep blk z)
      let Pwrap : iProp «Σ» :=
        BIBase.exists (fun blk : ULift.{g+2,g+1} StackSTBlock.{g} =>
        BIBase.exists (fun ofs : ULift.{g+2,g+1} StackSTOfs.{g} =>
        BIBase.exists (fun rep' : ULift.{g+2,g+1} StackSTVal.{g} =>
        BIBase.exists (fun q₀ : ULift.{g+2,g+1} StackSTQp.{g} =>
        BIBase.exists (fun q₁ : ULift.{g+2,g+1} StackSTQp.{g} =>
          Pbase blk ofs rep' q₀ q₁)))))
      have Hred : SLRed n
          (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTBlock.{g}) (fun blk =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTOfs.{g}) (fun ofs =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTVal.{g}) (fun rep' =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTQp.{g}) (fun q₀ =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTQp.{g}) (fun q₁ =>
          SPropBi.syn_sep (τ := τ)
            (SPropBi.syn_pure (τ := τ) (rep = Vptr (blk.down.down, ofs.down.down)))
            (SPropBi.syn_sep (τ := τ)
              (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                (blk.down.down, ofs.down.down) (DFrac.own q₀.down.down) v)
              (SPropBi.syn_sep (τ := τ)
                (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                  (blk.down.down, ofs.down.down + 1) (DFrac.own q₁.down.down)
                  (rep'.down))
                (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α)
                  (β := β) (τ := τ) (n := n) l
                  (rep'.down))))))))))
          (Pwrap) := by
        unfold Pwrap
        exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
          (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTBlock.{g}) _ _
          (hf := fun z => hofs z)
      refine ⟨?_⟩
      exact Hred.sl_red.trans (by
        unfold Pwrap
        isplit
        · iintro H
          icases H as (blk) H
          icases H as (ofs) H
          icases H as (rep') H
          icases H as (q₀) H
          icases H as (q₁) H
          iunfold Pbase, Ptail1, Ptail2, Pmem1, Pmem2, Prec in H
          iexists blk.down.down
          iexists ofs.down.down
          iexists (rep'.down)
          iexists q₀.down.down
          iexists q₁.down.down
          iexact H
        · iintro H
          icases H as (blk) H
          icases H as (ofs) H
          icases H as (rep') H
          icases H as (q₀) H
          icases H as (q₁) H
          iexists (ULift.up (ULift.up blk))
          iexists (ULift.up (ULift.up ofs))
          iexists (ULift.up rep')
          iexists (ULift.up (ULift.up q₀))
          iexists (ULift.up (ULift.up q₁))
          iunfold Pbase, Ptail1, Ptail2, Pmem1, Pmem2, Prec
          iexact H)

omit [stackGS.{g} Γ.toGRA] in
@[rocq_alias list_inv_comparable]
theorem list_inv_comparable (l : List val.{g+1}) (rep : val.{g+1}) :
    ⊢@{iProp «Σ»} iprop(list_inv (Γ := Γ) («Σ» := «Σ») l rep -∗
      list_inv (Γ := Γ) («Σ» := «Σ») l rep ∗
      (∃ q : Qp, ∃ v : val.{g+1},
        let _ : memGS «Σ» :=
          subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
        MemA.val_r («Σ» := «Σ») rep q v) ∗
      □ (BIBase.forall (fun l' : List val.{g+1} =>
        BIBase.forall (fun rep' : val.{g+1} =>
          BIBase.wand (list_inv (Γ := Γ) («Σ» := «Σ») l' rep')
            (iprop(∃ succ : Int, ⌜MemA.compare_val rep' rep = Vint succ⌝) :
              iProp «Σ»))))) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  iintro L
  ihave %Hrep :
      iprop(⌜rep = Vint 0 ∨ ∃ b : mblock, ∃ ofs : ptrofs, rep = Vptr (b, ofs)⌝) $$
      [L]
  · cases l with
    | nil =>
        iunfold list_inv in L
        isimpl in L
        icases L with %HL
        subst rep
        ipure_intro
        exact Or.inl rfl
    | cons v l =>
        iunfold list_inv in L
        isimpl in L
        icases L with ⟨%b, %ofs, %rep', %q₀, %q₁, Hrep, Hrest⟩
        ipure Hrep
        subst rep
        ipure_intro
        exact Or.inr ⟨b, ofs, rfl⟩
  ihave Hsplit : iprop(list_inv (Γ := Γ) («Σ» := «Σ») l rep ∗
      ∃ v : val.{g+1}, ∃ q : Qp, MemA.val_r («Σ» := «Σ») rep q v) $$ [L]
  · cases rep with
    | Vint z =>
        isplitl [L]
        · iexact L
        · iexists Vundef
          iexists (1 : Qp)
          unfold MemA.val_r
          dsimp
          ipure_intro
          trivial
    | Vundef =>
        isplitl [L]
        · iexact L
        · iexists Vundef
          iexists (1 : Qp)
          unfold MemA.val_r
          dsimp
          ipure_intro
          trivial
    | Vptr bofs =>
        cases l with
        | nil =>
            iunfold list_inv in L
            isimpl in L
            icases L with %HL
            cases HL
        | cons v l =>
            iunfold list_inv in L
            isimpl in L
            icases L with ⟨%b, %ofs, %rep', %q₀, %q₁, Hrep, Hpt, Hnext, R⟩
            ipure Hrep
            cases Hrep
            ieval (rewrite [← Qp.div_2 q₀]) in Hpt
            icases Hpt with ⟨HptList, HptVal⟩
            isplitl [HptList Hnext R]
            · iunfold list_inv
              iexists b
              iexists ofs
              iexists rep'
              iexists (q₀ / 2)
              iexists q₁
              isplit
              · ipure_intro
                rfl
              · isplitl [HptList]
                · iexact HptList
                · isplitl [Hnext]
                  · iexact Hnext
                  · iexact R
            · iexists v
              iexists (q₀ / 2)
              unfold MemA.val_r
              dsimp
              iexact HptVal
  icases Hsplit with ⟨L, Hval⟩
  icases Hval with ⟨%v, Hval⟩
  icases Hval with ⟨%q, Hval⟩
  isplitl [L]
  · iexact L
  isplitl [Hval]
  · iexists q
    iexists v
    iexact Hval
  iintro !>
  iintro %l'
  iintro %rep'
  iintro L'
  cases l' with
  | nil =>
      iunfold list_inv in L'
      isimpl in L'
      icases L' with %HL'
      subst rep'
      iexists (if rep = Vint 0 then 1 else 0)
      ipure_intro
      cases rep with
      | Vint z =>
          simp [MemA.compare_val, eq_comm]
      | Vptr bofs =>
          simp [MemA.compare_val]
      | Vundef =>
          rcases Hrep with h | h
          · cases h
          · rcases h with ⟨b, ofs, h⟩
            cases h
  | cons v' l' =>
      iunfold list_inv in L'
      isimpl in L'
      icases L' with ⟨%b, %ofs, %rep'', %q₀, %q₁, Hrep', Hrest⟩
      ipure Hrep'
      subst rep'
      iexists (if Vptr (b, ofs) = rep then 1 else 0)
      ipure_intro
      cases rep with
      | Vint z =>
          rcases Hrep with h | h
          · injection h with hz
            subst z
            simp [MemA.compare_val]
          · rcases h with ⟨b0, ofs0, h⟩
            cases h
      | Vptr bofs =>
          rcases bofs with ⟨b0, ofs0⟩
          by_cases hb : b = b0
          · subst b0
            by_cases ho : ofs = ofs0
            · subst ofs0
              simp [MemA.compare_val]
            · simp [MemA.compare_val, ho]
          · simp [MemA.compare_val, hb]
      | Vundef =>
          rcases Hrep with h | h
          · cases h
          · rcases h with ⟨b0, ofs0, h⟩
            cases h

@[rocq_alias syn_offer_inv]
def syn_offer_inv {n : level} (N : Namespace) (γo : GName)
    (offer : mblock × ptrofs) (rid : Nat) (v : val.{g+1}) (γ : GName) :
    GTerm.t α n :=
  let _ : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT StackSTInt.{g}) (fun offerst =>
      SPropBi.syn_sep (τ := τ)
        (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
          (offer.1, offer.2 + 1) (DFrac.own (1 : Qp)) (Vint offerst.down.down))
        (if offerst.down.down = 0 then
          SPropBi.syn_sep (τ := τ)
            (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
              offer (DFrac.own (1 : Qp)) v)
            (syn_HelpPend (Γ := Γ) (α := α) (n := n) rid
              (some N) (stack_help_arg_sany v γ))
        else if offerst.down.down = 1 then
          syn_HelpDone (Γ := Γ) (α := α) (n := n) rid
            (stack_help_ret_sany Vundef)
        else if offerst.down.down = 2 then
          SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
            (M := stackTokRA.{g}) (INM := inGΓ_stackTok (Γ := Γ))
            γo (stackToken)
        else
          SPropBi.syn_pure (τ := τ) False))

@[rocq_alias offer_inv]
def offer_inv (N : Namespace) (γo : GName) (offer : mblock × ptrofs)
    (rid : Nat) (v : val.{g+1}) (γ : GName) : iProp «Σ» :=
  let _ : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  let _ : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  let _ : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ») (inferInstance : helpingGS.{g} Γ.toGRA)
  iprop(∃ offerst : Int,
    mem_points_to_singleton («Σ» := «Σ») (offer.1, offer.2 + 1)
      (DFrac.own (1 : Qp)) (Vint offerst) ∗
    if offerst = 0 then
      mem_points_to_singleton («Σ» := «Σ») offer (DFrac.own (1 : Qp)) v ∗
        HelpPend (hhelp := inferInstance) rid (some N) (stack_help_arg_sany v γ)
    else if offerst = 1 then
      HelpDone (hhelp := inferInstance) rid (stack_help_ret_sany Vundef)
    else if offerst = 2 then
      own γo (stackToken)
    else
      False)

@[rocq_alias SLRed_offer_inv]
instance SLRed_offer_inv (n : level) (N : Namespace) (γo : GName)
    (offer : mblock × ptrofs) (rid : Nat) (v : val.{g+1}) (γ : GName) :
    SLRed n (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) (n := n)
        N γo offer rid v γ)
      (offer_inv (Γ := Γ) («Σ» := «Σ») N γo offer rid v γ) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  letI : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ») (inferInstance : helpingGS.{g} Γ.toGRA)
  letI : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  letI : SPropiProp.semG Γ α «Σ» β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
  letI : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  letI : SPropBi.semG τ α (iProp «Σ») β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
  unfold syn_offer_inv offer_inv
  let Pmem (offerst : ULift.{g+2,g+1} StackSTInt.{g}) : iProp «Σ» :=
    mem_points_to_singleton («Σ» := «Σ») (offer.1, offer.2 + 1)
      (DFrac.own (1 : Qp)) (Vint offerst.down.down)
  let Pbody (offerst : ULift.{g+2,g+1} StackSTInt.{g}) : iProp «Σ» :=
    if offerst.down.down = 0 then
      iprop(mem_points_to_singleton («Σ» := «Σ») offer (DFrac.own (1 : Qp)) v ∗
        HelpPend (hhelp := inferInstance) rid (some N) (stack_help_arg_sany v γ))
    else if offerst.down.down = 1 then
      HelpDone (hhelp := inferInstance) rid (stack_help_ret_sany Vundef)
    else if offerst.down.down = 2 then
      own γo stackToken
    else
      iprop(False)
  let Pbase (offerst : ULift.{g+2,g+1} StackSTInt.{g}) : iProp «Σ» :=
    BIBase.sep (Pmem offerst) (Pbody offerst)
  let Pwrap : iProp «Σ» :=
    iprop(∃ offerst : ULift.{g+2,g+1} StackSTInt.{g}, Pbase offerst)
  haveI hmem : ∀ offerst : ULift.{g+2,g+1} StackSTInt.{g},
      SLRed n
        (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
          (offer.1, offer.2 + 1) (DFrac.own (1 : Qp)) (Vint offerst.down.down))
        (Pmem offerst) := by
    intro offerst
    unfold Pmem
    infer_instance
  haveI hbody : ∀ offerst : ULift.{g+2,g+1} StackSTInt.{g},
      SLRed n
        (if offerst.down.down = 0 then
          SPropBi.syn_sep (τ := τ)
            (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
              offer (DFrac.own (1 : Qp)) v)
            (syn_HelpPend (Γ := Γ) (α := α) (n := n) rid
              (some N) (stack_help_arg_sany v γ))
        else if offerst.down.down = 1 then
          syn_HelpDone (Γ := Γ) (α := α) (n := n) rid
            (stack_help_ret_sany Vundef)
        else if offerst.down.down = 2 then
          SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
            (M := stackTokRA.{g}) (INM := inGΓ_stackTok (Γ := Γ))
            γo stackToken
        else
          SPropBi.syn_pure (τ := τ) False)
        (Pbody offerst) := by
    intro offerst
    unfold Pbody
    by_cases h0 : offerst.down.down = 0
    · simp [h0]
      infer_instance
    · by_cases h1 : offerst.down.down = 1
      · simp [h1]
        infer_instance
      · by_cases h2 : offerst.down.down = 2
        · simp [h2]
          infer_instance
        · simp [h0, h1, h2]
          infer_instance
  haveI hbase : ∀ offerst : ULift.{g+2,g+1} StackSTInt.{g},
      SLRed n
        (SPropBi.syn_sep (τ := τ)
          (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
            (offer.1, offer.2 + 1) (DFrac.own (1 : Qp)) (Vint offerst.down.down))
          (if offerst.down.down = 0 then
            SPropBi.syn_sep (τ := τ)
              (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                offer (DFrac.own (1 : Qp)) v)
              (syn_HelpPend (Γ := Γ) (α := α) (n := n) rid
                (some N) (stack_help_arg_sany v γ))
          else if offerst.down.down = 1 then
            syn_HelpDone (Γ := Γ) (α := α) (n := n) rid
              (stack_help_ret_sany Vundef)
          else if offerst.down.down = 2 then
            SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
              (M := stackTokRA.{g}) (INM := inGΓ_stackTok (Γ := Γ))
              γo stackToken
          else
            SPropBi.syn_pure (τ := τ) False))
        (Pbase offerst) := by
    intro offerst
    unfold Pbase
    infer_instance
  have Hred : SLRed n
      (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTInt.{g}) (fun offerst =>
        SPropBi.syn_sep (τ := τ)
          (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
            (offer.1, offer.2 + 1) (DFrac.own (1 : Qp)) (Vint offerst.down.down))
          (if offerst.down.down = 0 then
            SPropBi.syn_sep (τ := τ)
              (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
                offer (DFrac.own (1 : Qp)) v)
              (syn_HelpPend (Γ := Γ) (α := α) (n := n) rid
                (some N) (stack_help_arg_sany v γ))
          else if offerst.down.down = 1 then
            syn_HelpDone (Γ := Γ) (α := α) (n := n) rid
              (stack_help_ret_sany Vundef)
          else if offerst.down.down = 2 then
            SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
              (M := stackTokRA.{g}) (INM := inGΓ_stackTok (Γ := Γ))
              γo stackToken
          else
            SPropBi.syn_pure (τ := τ) False)))
      Pwrap := by
    unfold Pwrap
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
      (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTInt.{g}) _ _
      (hf := fun z => hbase z)
  refine ⟨?_⟩
  exact Hred.sl_red.trans (by
    unfold Pwrap
    isplit
    · iintro H
      icases H with ⟨%offerst, H⟩
      iunfold Pbase, Pmem, Pbody in H
      iexists offerst.down.down
      iexact H
    · iintro H
      icases H with ⟨%offerst, H⟩
      iexists (ULift.up (ULift.up offerst))
      iunfold Pbase, Pmem, Pbody
      iexact H)

@[rocq_alias syn_is_offer]
def syn_is_offer {n : level} (N : Namespace) (γs : GName) (offerRep : val.{g+1}) :
    GTerm.t α n :=
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  match offerRep with
  | Vptr offer =>
      SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTGName.{g}) (fun γ =>
      SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTGName.{g}) (fun γo =>
      SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTVal.{g}) (fun v =>
      SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTNat.{g}) (fun rid =>
        syn_hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
          (offerN N) γ.down.down
          (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) (n := n)
            N γo.down.down offer rid.down.down (v.down) γs)))))
  | Vint 0 => SPropBi.syn_pure (τ := τ) True
  | _ => SPropBi.syn_pure (τ := τ) False

@[rocq_alias is_offer]
def is_offer (n : level) (N : Namespace) (γs : GName) (offerRep : val.{g+1}) :
    iProp «Σ» :=
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  let _ : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ») (inferInstance : helpingGS.{g} Γ.toGRA)
  match offerRep with
  | Vptr offer =>
      iprop(∃ γ : GName, ∃ γo : GName, ∃ v : val.{g+1}, ∃ rid : Nat,
        hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
          (offerN N) γ
          (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) (n := n)
            N γo offer rid v γs))
  | Vint 0 => iprop(True)
  | _ => iprop(False)

@[rocq_alias SLRed_is_offer]
instance SLRed_is_offer (n : level) (N : Namespace) (γs : GName)
    (offerRep : val.{g+1}) :
    SLRed n (syn_is_offer (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (n := n) N γs offerRep)
      (is_offer (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (n := n) N γs offerRep) := by
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ») (inferInstance : helpingGS.{g} Γ.toGRA)
  letI : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  letI : SPropiProp.semG Γ α «Σ» β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
  letI : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  letI : SPropBi.semG τ α (iProp «Σ») β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
  cases offerRep with
  | Vint z =>
      by_cases hz : z = 0
      · subst z
        unfold syn_is_offer is_offer
        change SLRed n (SPropBi.syn_pure (τ := τ) True) (iprop(True) : iProp «Σ»)
        infer_instance
      · unfold syn_is_offer is_offer
        simp [hz]
        change SLRed n (SPropBi.syn_pure (τ := τ) False) (iprop(False) : iProp «Σ»)
        infer_instance
  | Vptr offer =>
      unfold syn_is_offer is_offer
      let Pbody (γ γo : ULift.{g+2,g+1} StackSTGName.{g})
          (v : ULift.{g+2,g+1} StackSTVal.{g})
          (rid : ULift.{g+2,g+1} StackSTNat.{g}) : iProp «Σ» :=
        hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
          (offerN N) γ.down.down
          (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (n := n) N γo.down.down offer rid.down.down (v.down) γs)
      let Prid (γ γo : ULift.{g+2,g+1} StackSTGName.{g})
          (v : ULift.{g+2,g+1} StackSTVal.{g}) : iProp «Σ» :=
        iprop(∃ rid : ULift.{g+2,g+1} StackSTNat.{g}, Pbody γ γo v rid)
      let Pv (γ γo : ULift.{g+2,g+1} StackSTGName.{g}) : iProp «Σ» :=
        iprop(∃ v : ULift.{g+2,g+1} StackSTVal.{g}, Prid γ γo v)
      let Pγo (γ : ULift.{g+2,g+1} StackSTGName.{g}) : iProp «Σ» :=
        iprop(∃ γo : ULift.{g+2,g+1} StackSTGName.{g}, Pv γ γo)
      let Pwrap : iProp «Σ» :=
        iprop(∃ γ : ULift.{g+2,g+1} StackSTGName.{g}, Pγo γ)
      haveI hbody : ∀ (γ γo : ULift.{g+2,g+1} StackSTGName.{g})
          (v : ULift.{g+2,g+1} StackSTVal.{g})
          (rid : ULift.{g+2,g+1} StackSTNat.{g}),
          SLRed n
            (syn_hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
              (offerN N) γ.down.down
              (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) (n := n) N γo.down.down offer rid.down.down
                (v.down) γs))
            (Pbody γ γo v rid) := by
        intro γ γo v rid
        unfold Pbody
        infer_instance
      haveI hrid : ∀ (γ γo : ULift.{g+2,g+1} StackSTGName.{g})
          (v : ULift.{g+2,g+1} StackSTVal.{g}),
          SLRed n
            (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTNat.{g}) (fun rid =>
              syn_hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
                (offerN N) γ.down.down
                (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) (n := n) N γo.down.down offer rid.down.down
                  (v.down) γs)))
            (Prid γ γo v) := by
        intro γ γo v
        unfold Prid
        exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
          (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTNat.{g}) _ _
      haveI hv : ∀ (γ γo : ULift.{g+2,g+1} StackSTGName.{g}),
          SLRed n
            (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTVal.{g}) (fun v =>
              SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
                (ST.type.baseT StackSTNat.{g}) (fun rid =>
                syn_hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
                  (offerN N) γ.down.down
                  (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    (τ := τ) (n := n) N γo.down.down offer rid.down.down
                    (v.down) γs))))
            (Pv γ γo) := by
        intro γ γo
        unfold Pv
        exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
          (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTVal.{g}) _ _
          (hf := fun z => hrid γ γo z)
      haveI hγo : ∀ γ : ULift.{g+2,g+1} StackSTGName.{g},
          SLRed n
            (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
              (ST.type.baseT StackSTGName.{g}) (fun γo =>
              SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
                (ST.type.baseT StackSTVal.{g}) (fun v =>
                SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
                  (ST.type.baseT StackSTNat.{g}) (fun rid =>
                  syn_hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
                    (offerN N) γ.down.down
                    (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                      (τ := τ) (n := n) N γo.down.down offer rid.down.down
                      (v.down) γs)))))
            (Pγo γ) := by
        intro γ
        unfold Pγo
        exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
          (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTGName.{g}) _ _
          (hf := fun z => hv γ z)
      have Hred : SLRed n
          (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTGName.{g}) (fun γ =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTGName.{g}) (fun γo =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTVal.{g}) (fun v =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTNat.{g}) (fun rid =>
            syn_hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
              (offerN N) γ.down.down
              (syn_offer_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) (n := n) N γo.down.down offer rid.down.down
                (v.down) γs))))))
          Pwrap := by
        unfold Pwrap
        exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
          (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTGName.{g}) _ _
          (hf := fun z => hγo z)
      refine ⟨?_⟩
      exact Hred.sl_red.trans (by
        unfold Pwrap
        isplit
        · iintro H
          icases H with ⟨%γ, %γo, %v, %rid, H⟩
          iunfold Pbody in H
          iexists γ.down.down
          iexists γo.down.down
          iexists (v.down)
          iexists rid.down.down
          iexact H
        · iintro H
          icases H with ⟨%γ, %γo, %v, %rid, H⟩
          iexists (ULift.up (ULift.up γ))
          iexists (ULift.up (ULift.up γo))
          iexists (ULift.up v)
          iexists (ULift.up (ULift.up rid))
          iunfold Pbody
          iexact H)
  | Vundef =>
      unfold syn_is_offer is_offer
      change SLRed n (SPropBi.syn_pure (τ := τ) False) (iprop(False) : iProp «Σ»)
      infer_instance

@[rocq_alias syn_stack_inv]
def syn_stack_inv {n : level} (N : Namespace) (γs : GName)
    (stackb : mblock) (stackofs : ptrofs) : GTerm.t α n :=
  let _ : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT StackSTVal.{g}) (fun stackRep =>
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT StackSTVal.{g}) (fun offerRep =>
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT StackSTList.{g}) (fun l =>
  SPropBi.syn_sep (τ := τ)
    (SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
      (M := stackStateRA.{g}) (INM := inGΓ_stackState (Γ := Γ))
      γs (stackStateAuth (l.down)))
    (SPropBi.syn_sep (τ := τ)
      (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
        (stackb, stackofs) (DFrac.own (1 : Qp)) (stackRep.down))
      (SPropBi.syn_sep (τ := τ)
        (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) (n := n)
          (l.down) (stackRep.down))
        (SPropBi.syn_sep (τ := τ)
          (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
            (stackb, stackofs + 1) (DFrac.own (1 : Qp)) (offerRep.down))
          (syn_is_offer (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (n := n) N γs (offerRep.down))))))))

@[rocq_alias stack_inv]
def stack_inv (n : level) (N : Namespace) (γs : GName)
    (stackb : mblock) (stackofs : ptrofs) : iProp «Σ» :=
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  let _ : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  let _ : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  iprop(∃ stackRep : val.{g+1}, ∃ offerRep : val.{g+1}, ∃ l : List val.{g+1},
    own γs (stackStateAuth l) ∗
    mem_points_to_singleton («Σ» := «Σ») (stackb, stackofs)
      (DFrac.own (1 : Qp)) stackRep ∗
    list_inv (Γ := Γ) («Σ» := «Σ») l stackRep ∗
    mem_points_to_singleton («Σ» := «Σ») (stackb, stackofs + 1)
      (DFrac.own (1 : Qp)) offerRep ∗
    is_offer (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) n N γs offerRep)

@[rocq_alias SLRed_stack_inv]
instance SLRed_stack_inv (n : level) (N : Namespace) (γs : GName)
    (stackb : mblock) (stackofs : ptrofs) :
    SLRed n (syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (n := n) N γs stackb stackofs)
      (stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        n N γs stackb stackofs) := by
  letI : memGS «Σ» :=
    subHG_memGS (Γ := Γ) («Σ» := «Σ») (inferInstance : memGS Γ.toGRA)
  letI : stackG.{g} «Σ» :=
    subHG_stackG (Γ := Γ) («Σ» := «Σ») (inferInstance : stackG.{g} Γ.toGRA)
  letI : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  letI : SPropiProp.semG Γ α «Σ» β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
  letI : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  letI : SPropBi.semG τ α (iProp «Σ») β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
  unfold syn_stack_inv stack_inv
  let Sbody (stackRep offerRep : ULift.{g+2,g+1} StackSTVal.{g})
      (l : ULift.{g+2,g+1} StackSTList.{g}) : GTerm.t α n :=
    SPropBi.syn_sep (τ := τ)
      (SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
        (M := stackStateRA.{g}) (INM := inGΓ_stackState (Γ := Γ))
        γs (stackStateAuth (l.down)))
      (SPropBi.syn_sep (τ := τ)
        (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
          (stackb, stackofs) (DFrac.own (1 : Qp)) (stackRep.down))
        (SPropBi.syn_sep (τ := τ)
          (syn_list_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (n := n) (l.down) (stackRep.down))
          (SPropBi.syn_sep (τ := τ)
            (syn_mem_points_to_singleton (Γ := Γ) (α := α) (n := n)
              (stackb, stackofs + 1) (DFrac.own (1 : Qp))
              (offerRep.down))
            (syn_is_offer (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              (n := n) N γs (offerRep.down)))))
  let Pbody (stackRep offerRep : ULift.{g+2,g+1} StackSTVal.{g})
      (l : ULift.{g+2,g+1} StackSTList.{g}) : iProp «Σ» :=
    iprop(own γs (stackStateAuth (l.down)) ∗
      mem_points_to_singleton («Σ» := «Σ») (stackb, stackofs)
        (DFrac.own (1 : Qp)) (stackRep.down) ∗
      list_inv (Γ := Γ) («Σ» := «Σ») (l.down)
        (stackRep.down) ∗
      mem_points_to_singleton («Σ» := «Σ») (stackb, stackofs + 1)
        (DFrac.own (1 : Qp)) (offerRep.down) ∗
      is_offer (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        n N γs (offerRep.down))
  let Pl (stackRep offerRep : ULift.{g+2,g+1} StackSTVal.{g}) : iProp «Σ» :=
    iprop(∃ l : ULift.{g+2,g+1} StackSTList.{g}, Pbody stackRep offerRep l)
  let Poffer (stackRep : ULift.{g+2,g+1} StackSTVal.{g}) : iProp «Σ» :=
    iprop(∃ offerRep : ULift.{g+2,g+1} StackSTVal.{g}, Pl stackRep offerRep)
  let Pwrap : iProp «Σ» :=
    iprop(∃ stackRep : ULift.{g+2,g+1} StackSTVal.{g}, Poffer stackRep)
  haveI hbody : ∀ (stackRep offerRep : ULift.{g+2,g+1} StackSTVal.{g})
      (l : ULift.{g+2,g+1} StackSTList.{g}),
      SLRed n (Sbody stackRep offerRep l) (Pbody stackRep offerRep l) := by
    intro stackRep offerRep l
    unfold Sbody Pbody
    infer_instance
  haveI hl : ∀ (stackRep offerRep : ULift.{g+2,g+1} StackSTVal.{g}),
      SLRed n
        (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
          (ST.type.baseT StackSTList.{g}) (fun l => Sbody stackRep offerRep l))
        (Pl stackRep offerRep) := by
    intro stackRep offerRep
    unfold Pl
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
      (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTList.{g}) _ _
  haveI hoffer : ∀ stackRep : ULift.{g+2,g+1} StackSTVal.{g},
      SLRed n
        (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
          (ST.type.baseT StackSTVal.{g}) (fun offerRep =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTList.{g}) (fun l => Sbody stackRep offerRep l)))
        (Poffer stackRep) := by
    intro stackRep
    unfold Poffer
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
      (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTVal.{g}) _ _
      (hf := fun z => hl stackRep z)
  have Hred : SLRed n
      (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTVal.{g}) (fun stackRep =>
        SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
          (ST.type.baseT StackSTVal.{g}) (fun offerRep =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTList.{g}) (fun l => Sbody stackRep offerRep l))))
      Pwrap := by
    unfold Pwrap
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
      (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTVal.{g}) _ _
      (hf := fun z => hoffer z)
  refine ⟨?_⟩
  exact Hred.sl_red.trans (by
    unfold Pwrap
    isplit
    · iintro H
      icases H with ⟨%stackRep, %offerRep, %l, H⟩
      iunfold Pbody in H
      iexists (stackRep.down)
      iexists (offerRep.down)
      iexists (l.down)
      iexact H
    · iintro H
      icases H with ⟨%stackRep, %offerRep, %l, H⟩
      iexists (ULift.up stackRep)
      iexists (ULift.up offerRep)
      iexists (ULift.up l)
      iunfold Pbody
      iexact H)

@[rocq_alias is_stack]
def is_stack (N : Namespace) (n : level) (γs : GName) (s : val.{g+1}) :
    iProp «Σ» :=
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  let _ : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ») (inferInstance : helpingGS.{g} Γ.toGRA)
  iprop(∃ stackb : mblock, ∃ stackofs : ptrofs, ∃ γ : GName,
    ⌜s = Vptr (stackb, stackofs)⌝ ∗
    hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
      (stackN N) γ
      (syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (n := n) N γs stackb stackofs))

@[rocq_alias syn_is_stack]
def syn_is_stack {n : level} (N : Namespace) (γs : GName) (s : val.{g+1}) :
    GTerm.t α n :=
  let _ : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT StackSTBlock.{g}) (fun stackb =>
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT StackSTOfs.{g}) (fun stackofs =>
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT StackSTGName.{g}) (fun γ =>
  SPropBi.syn_sep (τ := τ)
    (SPropBi.syn_pure (τ := τ) (s = Vptr (stackb.down.down, stackofs.down.down)))
    (syn_hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
      (stackN N) γ.down.down
      (syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (n := n) N γs stackb.down.down stackofs.down.down)))))

@[rocq_alias SLRed_is_stack]
instance SLRed_is_stack (N : Namespace) (γs : GName) (s : val.{g+1}) (n : level) :
    SLRed n (syn_is_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (n := n) N γs s)
      (is_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) N n γs s) := by
  letI : helpingGS.{g} «Σ» :=
    subHG_helpingGS (Γ := Γ) («Σ» := «Σ») (inferInstance : helpingGS.{g} Γ.toGRA)
  letI : SPropiProp.synG Γ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_iProp
  letI : SPropiProp.semG Γ α «Σ» β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_iProp
  letI : SPropBi.synG τ α :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_synG.synG_SL.synG_Bi
  letI : SPropBi.semG τ α (iProp «Σ») β :=
    (inferInstance : crisG Γ «Σ» α β τ).cris_core.cris_semG.semG_SL.semG_Bi
  unfold syn_is_stack is_stack
  let Sbody (stackb : ULift.{g+2,g+1} StackSTBlock.{g})
      (stackofs : ULift.{g+2,g+1} StackSTOfs.{g})
      (γ : ULift.{g+2,g+1} StackSTGName.{g}) : GTerm.t α n :=
    SPropBi.syn_sep (τ := τ)
      (SPropBi.syn_pure (τ := τ) (s = Vptr (stackb.down.down, stackofs.down.down)))
      (syn_hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
        (stackN N) γ.down.down
        (syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (n := n) N γs stackb.down.down stackofs.down.down))
  let Pbody (stackb : ULift.{g+2,g+1} StackSTBlock.{g})
      (stackofs : ULift.{g+2,g+1} StackSTOfs.{g})
      (γ : ULift.{g+2,g+1} StackSTGName.{g}) : iProp «Σ» :=
    iprop(⌜s = Vptr (stackb.down.down, stackofs.down.down)⌝ ∗
      hinv (Γ := Γ) («Σ» := «Σ») (τ := τ) (α := α)
        (stackN N) γ.down.down
        (syn_stack_inv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (n := n) N γs stackb.down.down stackofs.down.down))
  let Pγ (stackb : ULift.{g+2,g+1} StackSTBlock.{g})
      (stackofs : ULift.{g+2,g+1} StackSTOfs.{g}) : iProp «Σ» :=
    iprop(∃ γ : ULift.{g+2,g+1} StackSTGName.{g}, Pbody stackb stackofs γ)
  let Pofs (stackb : ULift.{g+2,g+1} StackSTBlock.{g}) : iProp «Σ» :=
    iprop(∃ stackofs : ULift.{g+2,g+1} StackSTOfs.{g}, Pγ stackb stackofs)
  let Pwrap : iProp «Σ» :=
    iprop(∃ stackb : ULift.{g+2,g+1} StackSTBlock.{g}, Pofs stackb)
  haveI hbody : ∀ (stackb : ULift.{g+2,g+1} StackSTBlock.{g})
      (stackofs : ULift.{g+2,g+1} StackSTOfs.{g})
      (γ : ULift.{g+2,g+1} StackSTGName.{g}),
      SLRed n (Sbody stackb stackofs γ) (Pbody stackb stackofs γ) := by
    intro stackb stackofs γ
    unfold Sbody Pbody
    infer_instance
  haveI hγ : ∀ (stackb : ULift.{g+2,g+1} StackSTBlock.{g})
      (stackofs : ULift.{g+2,g+1} StackSTOfs.{g}),
      SLRed n
        (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
          (ST.type.baseT StackSTGName.{g}) (fun γ => Sbody stackb stackofs γ))
        (Pγ stackb stackofs) := by
    intro stackb stackofs
    unfold Pγ
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
      (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTGName.{g}) _ _
  haveI hofs : ∀ stackb : ULift.{g+2,g+1} StackSTBlock.{g},
      SLRed n
        (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
          (ST.type.baseT StackSTOfs.{g}) (fun stackofs =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTGName.{g}) (fun γ => Sbody stackb stackofs γ)))
        (Pofs stackb) := by
    intro stackb
    unfold Pofs
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
      (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTOfs.{g}) _ _
      (hf := fun z => hγ stackb z)
  have Hred : SLRed n
      (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
        (ST.type.baseT StackSTBlock.{g}) (fun stackb =>
        SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
          (ST.type.baseT StackSTOfs.{g}) (fun stackofs =>
          SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT StackSTGName.{g}) (fun γ => Sbody stackb stackofs γ))))
      Pwrap := by
    unfold Pwrap
    exact SPropBi.exist_red_ST (τ' := τ) (α' := α)
      (PROP' := iProp «Σ») (β' := β) n (A := ST.type.baseT StackSTBlock.{g}) _ _
      (hf := fun z => hofs z)
  refine ⟨?_⟩
  exact Hred.sl_red.trans (by
    unfold Pwrap
    isplit
    · iintro H
      icases H with ⟨%stackb, %stackofs, %γ, H⟩
      iunfold Pbody in H
      iexists stackb.down.down
      iexists stackofs.down.down
      iexists γ.down.down
      iexact H
    · iintro H
      icases H with ⟨%stackb, %stackofs, %γ, H⟩
      iexists (ULift.up (ULift.up stackb))
      iexists (ULift.up (ULift.up stackofs))
      iexists (ULift.up (ULift.up γ))
      iunfold Pbody
      iexact H)

end definitions

namespace StackM

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [schGS Γ «Σ» α] [memGS Γ.toGRA] [stackGS.{g} Γ.toGRA]

@[rocq_alias StackM.scopes]
def scopes : List String := []

@[rocq_alias StackM.jobCode]
def jobCode (arg : SAny.t.{g}) :
    itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}) :=
  vg <- unwrapU (E := crisE.{g+1} «Σ») (X := StackJobArgSAny.{g})
    (SAny.downcast (T := StackJobArgSAny.{g}) arg) ;;
  let v := StackHdr.val_lift vg.1
  let γs := vg.2
  lU <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    StackListMeta.{g} (coreE.Take StackListMeta.{g})
    ;;
  let l := lU.down
  trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
    EventUnit.{g+1}
    (agE.Assume (stack_content (Γ := Γ) («Σ» := «Σ») γs l)) ;;;
  trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
    EventUnit.{g+1}
    (agE.Guarantee
      (stack_content (Γ := Γ) («Σ» := «Σ») γs (v :: l))) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := SAny.t.{g} ⊕ SAny.t.{g})
    (Sum.inr (stack_help_ret_sany Vundef))

@[rocq_alias StackM.new_stack]
def new_stack : fbody.{g+1} «Σ» := fun arg =>
  atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (X := StackLevelMeta.{g}) (X2 := StackUnitMeta.{g})
    (fun _N nU =>
      iprop(∃ v : List val.{g+1}, ⌜arg = ((v↑) : Any.t.{g+1})⌝))
    (fun N _nU =>
      Sch.yield_namespace (E := crisE.{g+1} «Σ») (Γ := Γ)
        («Σ» := «Σ») (α := α) (β := β) (some N) ;;;
      trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (Any.t.{g+1} × StackUnitMeta.{g})
        (coreE.Choose (Any.t.{g+1} × StackUnitMeta.{g})))
    (fun N nU _unit ret =>
      let n := nU.down
      iprop(∃ v : val.{g+1}, ∃ γs : GName,
        ⌜ret = ((v↑) : Any.t.{g+1})⌝ ∗
        is_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) N n γs v ∗
        stack_content (Γ := Γ) («Σ» := «Σ») γs []))

@[rocq_alias StackM.push]
def push (mn : String) : fbody.{g+1} «Σ» := fun arg =>
  atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (X := StackPushMeta.{g}) (X2 := StackUnitMeta.{g})
    (fun N xU =>
      let x : val.{g+1} × GName := xU.down
      let v : val.{g+1} := x.1
      let γs : GName := x.2
      iprop(∃ s : val.{g+1},
        ⌜arg = ((([s, v] : List val.{g+1})↑) : Any.t.{g+1})⌝ ∗
        ∃ n : level, is_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) N n γs s))
    (fun N xU =>
      let x : val.{g+1} × GName := xU.down
      SModTr.triggerCall («Σ» := «Σ») (Helping.run mn)
        (Any.upcast (T := Option Namespace × SAny.t.{g})
          (some N, stack_help_arg_sany x.1 x.2)) ;;;
      Sch.yield_namespace (E := crisE.{g+1} «Σ») (Γ := Γ)
        («Σ» := «Σ») (α := α) (β := β) (some N) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1} × StackUnitMeta.{g})
        (((Vundef : val.{g+1})↑), ULift.up ()))
    (fun _N _xU _unit _ret => iprop(emp))

@[rocq_alias StackM.pop]
def pop (mn : String) : fbody.{g+1} «Σ» := fun arg =>
  atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (X := StackPopMeta.{g}) (X2 := StackListMeta.{g})
    (fun N γsU =>
      let γs : GName := γsU.down
      iprop(∃ s : val.{g+1},
        ⌜arg = ((([s] : List val.{g+1})↑) : Any.t.{g+1})⌝ ∗
        ∃ n : level, is_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) N n γs s))
    (fun N γsU =>
      let γs : GName := γsU.down
      Sch.yield_namespace (E := crisE.{g+1} «Σ») (Γ := Γ)
        («Σ» := «Σ») (α := α) (β := β) (some N) ;;;
      b <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
      (if b.down then
        SModTr.triggerCall («Σ» := «Σ») (Helping.help mn)
          (Any.upcast (T := HelpNamespace.{g}) (ULift.up (some N)))
      else
        Ret (E := crisE.{g+1} «Σ») (R := Any.t.{g+1})
          (Any.upcast (T := SchUnit.{g}) (ULift.up ()))) ;;;
      atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N
        (fun lU : StackListMeta.{g} =>
          let l := lU.down
          stack_content (Γ := Γ) («Σ» := «Σ») γs l)
        (fun lU (_ret : Any.t.{g+1}) =>
          let l := lU.down
          match l with
          | [] => stack_content (Γ := Γ) («Σ» := «Σ») γs []
          | _v :: l => stack_content (Γ := Γ) («Σ» := «Σ») γs l))
    (fun _N _γsU lU ret =>
      let l := lU.down
      iprop(⌜ret =
        (((match l with | [] => Vundef | v :: _ => v : val.{g+1})↑) : Any.t.{g+1})⌝))

@[rocq_alias StackM.fnsems]
def fnsems (mn : String) : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name StackHdr.new_stack.{g+1}),
        some (msk_scp scopes msk_true,
          (none, new_stack (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ)))),
     (fname.funid (fn_name StackHdr.push.{g+1}),
        some (msk_scp scopes msk_true,
          (none, push (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) mn))),
     (fname.funid (fn_name StackHdr.pop.{g+1}),
        some (msk_scp scopes msk_true,
          (none, pop (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) mn)))]

omit [SPropiProp.synG Γ α] [SPropBi.synG τ α] [schGS Γ «Σ» α] in
private theorem fnsems_lookup_mask (mn : String) {fno : fname}
    {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ) mn) fno = some (some x) →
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

@[rocq_alias StackM.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias StackM.Mod]
def Mod (mn : String) : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ) mn) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) mn (fno := fno)
                (x := y) hlookup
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

@[rocq_alias StackM.t]
def t (mn : String) : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (Mod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mn)

end StackM

namespace StackA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [SPropiProp.synG Γ α] [SPropBi.synG τ α] [STτ.t.{g+1} τ]
variable [schGS Γ «Σ» α] [memGS Γ.toGRA] [stackGS.{g} Γ.toGRA]

@[rocq_alias StackA.scopes]
def scopes : List String := []

@[rocq_alias StackA.new_stack]
def new_stack : fbody.{g+1} «Σ» :=
  StackM.new_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)

@[rocq_alias StackA.push]
def push : fbody.{g+1} «Σ» := fun arg =>
  atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (X := StackPushMeta.{g}) (X2 := StackListMeta.{g})
    (fun N xU =>
      let x : val.{g+1} × GName := xU.down
      let v : val.{g+1} := x.1
      let γs : GName := x.2
      iprop(∃ s : val.{g+1},
        ⌜arg = ((([s, v] : List val.{g+1})↑) : Any.t.{g+1})⌝ ∗
        ∃ n : level, is_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) N n γs s))
    (fun N xU =>
      let x : val.{g+1} × GName := xU.down
      atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N
        (fun lU : StackListMeta.{g} =>
          let l := lU.down
          stack_content (Γ := Γ) («Σ» := «Σ») x.2 l)
        (fun lU (_ret : Any.t.{g+1}) =>
          let l := lU.down
          stack_content (Γ := Γ) («Σ» := «Σ») x.2 (x.1 :: l)))
    (fun _N _xU _lU ret =>
      iprop(⌜ret = (((Vundef : val.{g+1})↑) : Any.t.{g+1})⌝))

@[rocq_alias StackA.pop]
def pop : fbody.{g+1} «Σ» := fun arg =>
  atomic_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (X := StackPopMeta.{g}) (X2 := StackListMeta.{g})
    (fun N γsU =>
      let γs : GName := γsU.down
      iprop(∃ s : val.{g+1},
        ⌜arg = ((([s] : List val.{g+1})↑) : Any.t.{g+1})⌝ ∗
        ∃ n : level, is_stack (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          (τ := τ) N n γs s))
    (fun N γsU =>
      let γs : GName := γsU.down
      atomic_update_sem (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N
        (fun lU : StackListMeta.{g} =>
          let l := lU.down
          stack_content (Γ := Γ) («Σ» := «Σ») γs l)
        (fun lU (_ret : Any.t.{g+1}) =>
          let l := lU.down
          match l with
          | [] => stack_content (Γ := Γ) («Σ» := «Σ») γs []
          | _v :: l => stack_content (Γ := Γ) («Σ» := «Σ») γs l))
    (fun _N _γsU lU ret =>
      let l := lU.down
      iprop(⌜ret =
        (((match l with | [] => Vundef | v :: _ => v : val.{g+1})↑) : Any.t.{g+1})⌝))

@[rocq_alias StackA.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name StackHdr.new_stack.{g+1}),
        some (msk_scp scopes msk_true,
          (none, new_stack (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ)))),
     (fname.funid (fn_name StackHdr.push.{g+1}),
        some (msk_scp scopes msk_true,
          (none, push (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ)))),
     (fname.funid (fn_name StackHdr.pop.{g+1}),
        some (msk_scp scopes msk_true,
          (none, pop (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ))))]

omit [SPropiProp.synG Γ α] [SPropBi.synG τ α] [schGS Γ «Σ» α] in
private theorem fnsems_lookup_mask {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (τ := τ)) fno = some (some x) →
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

@[rocq_alias StackA.initial_st]
def initial_st : initMap.{g+1} :=
  ∅

@[rocq_alias StackA.Mod]
def Mod : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) (fno := fno)
                (x := y) hlookup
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

@[rocq_alias StackA.t]
def t : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) (∅ : specmap.{g+1} «Σ»)
    (Mod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ))

end StackA

end

end CRIS
