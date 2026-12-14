/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.ProgramProof.ClightPlusModulegen
public import ClightPlus.Mem.ClightPlusMemA

@[expose] public section

/-! Startup obtains global ownership from memory initialization, supplies main's
precondition, and requires every permitted result to have the C entry return type.
-/
namespace ClightPlus.InitTemplate
open CRIS itreeS Iris BI Iris.Std
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]
variable (prog : Clight.program) (pre post : ProgramTemplate.Conditions («Σ» := «Σ») prog)
variable (main : ProgramTemplate.Function («Σ» := «Σ») prog)

def entry_pre (meta_arg : Any.t.{0}) : iProp «Σ» :=
  iprop(uninit ((1 : Iris.Std.Qp) / 2) ∗
    ((genv_permissions (get_public prog) (get_genv prog) (get_genv prog) Pos.P1 ∗
      equiv_prov Vnullptr Vnullptr m_null) ==∗ pre main meta_arg (([] : List val)↑)) ∗
    (∀ ret, post main meta_arg ret ==∗ ⌜∃ i : int, ret = ((Vint i)↑ : Any.t.{0})⌝))

def spec : fspec.{0} «Σ» :=
  fspec_simple (fun meta_arg : Any.t.{0} =>
    ((fun _ => entry_pre prog pre post main meta_arg),
      (fun ret => iprop(⌜∃ i : int, ret = ((Vint i)↑ : Any.t.{0})⌝))))

def N : SMod.t.{0} «Σ» :=
  ProgramTemplate.singleton fname.entry (spec prog pre post main)
    (InitI.Init_fun_mode («Σ» := «Σ») .N prog (get_genv prog))

theorem init_cancellable : SMod.cancellable (N («Σ» := «Σ») prog pre post main) :=
  ProgramTemplate.singleton_cancellable _ _ _
end
end ClightPlus.InitTemplate
