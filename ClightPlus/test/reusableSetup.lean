module
public import ClightPlus.Mem.ClightPlusMemLookup
public import ClightPlus.ProgramProof.ClightPlusFunctionEntry
public meta import Lean
@[expose] public section
open CRIS itreeS Iris BI Iris.Std

namespace ClightPlus
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]
-- An absent memory table cannot supply either exact contract.
example : PartialMap.get? (∅ : specmap.{0} «Σ»).1
    (fname.funid (fn_name MemName.load)) ≠ fsp_some (MemA.load_spec («Σ» := «Σ»)) := by
  change PartialMap.get? (∅ : gmap fname (fspec_rel.{0} «Σ»)) _ ≠ some _
  simp only [lookup_empty, ne_eq, reduceCtorEq, not_false_eq_true]
example : PartialMap.get? (∅ : specmap.{0} «Σ»).1
    (fname.funid (fn_name MemName.store)) ≠ fsp_some (MemA.store_spec («Σ» := «Σ»)) := by
  change PartialMap.get? (∅ : gmap fname (fspec_rel.{0} «Σ»)) _ ≠ some _
  simp only [lookup_empty, ne_eq, reduceCtorEq, not_false_eq_true]
example (genv : GEnv.t.{0}) {sp' : specmap.{0} «Σ»} (MEMORY : MemN.sp genv ⊆ sp')
    (wrong : fspec_rel.{0} «Σ») (DIFFERENT : fsp_some wrong ≠ fsp_some (MemA.load_spec («Σ» := «Σ»))) :
    PartialMap.get? sp'.1 (fname.funid (fn_name MemName.load)) ≠ fsp_some wrong := by
  rw [MemN.lookup_load_of_inclusion genv MEMORY]
  exact Ne.symm DIFFERENT
end ClightPlus

namespace ClightPlus
variable {«Σ» : GRA.{1}}
example (prog : Clight.program) (env : ModuleTemplate.Environment) (fn : fname)
    (mode : FailureMode.t) :
    PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») {prog with prog_defs := []} env mode).fnsems fn = none := by
  change PartialMap.get? (∅ : fnsemmap.{0} «Σ») fn = none
  exact lookup_empty
example (prog : Clight.program) (fn : fname) (mode : FailureMode.t) :
    PartialMap.get? (ProgramTemplate.raw («Σ» := «Σ») {prog with prog_defs := []} mode).fnsems fn = none := by
  change PartialMap.get? (∅ : fnsemmap.{0} «Σ») fn = none
  exact lookup_empty
-- Linking two internal definitions for the same symbol rejects the duplicate.
example (f g : Clight.function) : Ctypes.link_fundef (Ctypes.fundef.Internal f) (Ctypes.fundef.Internal g) = none := rfl
end ClightPlus

namespace ClightPlus
-- A membership witness cannot substitute a different compiled body at the same key.
example {«Σ» : GRA.{1}} (prog : Clight.program) (env : ModuleTemplate.Environment)
    (fn : fname) (body wrong : fbody.{0} «Σ») (DIFFERENT : body ≠ wrong)
    (HN : PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») prog env .N).fnsems fn =
      some (some (msk_real (msk_scp [] msk_true), (none, body)))) :
    PartialMap.get? (ModuleTemplate.raw («Σ» := «Σ») prog env .N).fnsems fn ≠
      some (some (msk_real (msk_scp [] msk_true), (none, wrong))) := by
  rw [HN]
  simpa only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and] using DIFFERENT
end ClightPlus

open Lean in
run_meta do
  let names := #[``ClightPlus.MemA.lookup_load, ``ClightPlus.MemA.lookup_store,
    ``ClightPlus.MemN.lookup_load_of_inclusion, ``ClightPlus.MemN.lookup_store_of_inclusion,
    ``ClightPlus.ModuleTemplate.sim_fun_intro, ``ClightPlus.ProgramTemplate.sim_fun_intro]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "Unexpected axiom in {name}: {ax}"
