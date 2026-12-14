module

public import ClightPlus.Compiler.ClightPlusgen
public import ClightPlus.ProofMode.CProofMode
public meta import Lean
public import ClightPlus.Mem.ClightPlusMemI

@[expose] public section

namespace ClightPlus.InterpreterModeTests

open CRIS itreeS FailureMode
open scoped itreeS.ITreeNotations

noncomputable section

variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

theorem div_zero (mode : t) :
    sem_div_c_mode (eff := eff) mode (Vint (Int.repr 3)) Ctypes.type_int32s
      (Vint Int.zero) Ctypes.type_int32s = fail mode := by
  simp only [sem_div_c_mode, sem_binarith_c_mode, sem_cast_c_mode, sem_cast_c_body_mode,
    Cop.classify_binarith, Cop.binarith_type, Cop.classify_cast, Ctypes.type_int32s,
    Cop.cast_int_int, Archi.ptr64, ite_true, bind_ret_l,
    sem_binarith_c_body_mode, sem_div_c_int, Int.eq, Int.zero, wordEq,
    FailureMode.unwrap]
  rfl

-- IEEE 754 binary64 encoding of 4294967295.0; conversion is checked from its bits.
theorem cast_out_of_range_none :
    Cop.cast_float_int Ctypes.Signed (BitVec.ofNat 64 0x41efffffffe00000) = none := by
  decide

theorem cast_out_of_range (mode : t) :
    sem_cast_c_mode (eff := eff) mode (Vfloat (BitVec.ofNat 64 0x41efffffffe00000))
      (Ctypes.Tfloat Ctypes.F64 Ctypes.noattr) Ctypes.type_int32s = fail mode := by
  change (i <- unwrap (E := eff) mode
    (Cop.cast_float_int Ctypes.Signed (BitVec.ofNat 64 0x41efffffffe00000)) ;;
    Ret (Vint (Cop.cast_int_int Ctypes.I32 Ctypes.Signed i))) = _
  rw [cast_out_of_range_none]
  cases mode <;>
    simp [unwrap, fail, triggerUB, triggerNB, unwrapU, unwrapN,
      impossibleU_bind, impossibleN_bind]

theorem add_three_four (mode : t) :
    sem_add_c_mode (eff := eff) mode [] (Vint (Int.repr 3)) Ctypes.type_int32s
      (Vint (Int.repr 4)) Ctypes.type_int32s = Ret (Vint (Int.repr 7)) := by
  simp only [sem_add_c_mode, sem_add_c_body_mode, sem_binarith_c_mode, sem_cast_c_mode,
    sem_cast_c_body_mode, Cop.classify_add, Cop.classify_binarith, Cop.binarith_type,
    Cop.classify_cast, Ctypes.type_int32s, Cop.cast_int_int, Ctypes.typeconv,
    Ctypes.remove_attributes, Ctypes.change_attributes, Archi.ptr64, ite_true, bind_ret_l,
    sem_binarith_c_body_mode,
    FailureMode.unwrap]
  congr 2
  apply word_ext
  simp only [Int.add, Int.repr, wordAdd, wordRepr, wordModulus]
  decide

/-- Exercise structural recursion through both operands. -/
theorem eval_add_three_four (mode : t) (genv : GEnv.t.{0}) :
    eval_expr_c_mode (eff := eff) genv [] [] [] mode
      (Clight.Ebinop Cop.Oadd
        (Clight.Econst_int (Int.repr 3) Ctypes.type_int32s)
        (Clight.Econst_int (Int.repr 4) Ctypes.type_int32s) Ctypes.type_int32s) =
      Ret (Vint (Int.repr 7)) := by
  simpa only [eval_expr_c_mode, bind_ret_l, Clight.typeof] using!
    (add_three_four (eff := eff) mode)

/-- Address-of/dereference follows the recursive callback through the lvalue helper. -/
theorem eval_addrof_deref_temp (mode : t) (genv : GEnv.t.{0})
    (id : ident) (b : block) (ofs : ptrofs) :
    eval_expr_c_mode (eff := eff) genv [] [] [(id, Vptr b ofs)] mode
      (Clight.Eaddrof
        (Clight.Ederef (Clight.Etempvar id (Clightdefs.tptr Ctypes.type_int32s))
          Ctypes.type_int32s) (Clightdefs.tptr Ctypes.type_int32s)) = Ret (Vptr b ofs) := by
  simp [eval_expr_c_mode, alist_find, is_ptr_val, FailureMode.unwrap, bind_ret_l]

variable {«Σ» : GRA.{1}}

theorem sfree_none (mode : t) :
    MemI.sfree_mode («Σ» := «Σ») mode (none, 4) =
      (cget mode (A := mem) MemI.v_mem ;;; fail mode) := rfl

-- These specialize the actual interpreter regressions to their respective failure events.
theorem div_zero_U :
    sem_div_c_mode (eff := eff) .U (Vint (Int.repr 3)) Ctypes.type_int32s
      (Vint Int.zero) Ctypes.type_int32s = triggerUB := div_zero .U

theorem div_zero_N :
    sem_div_c_mode (eff := eff) .N (Vint (Int.repr 3)) Ctypes.type_int32s
      (Vint Int.zero) Ctypes.type_int32s = triggerNB := div_zero .N

theorem cast_out_of_range_U :
    sem_cast_c_mode (eff := eff) .U (Vfloat (BitVec.ofNat 64 0x41efffffffe00000))
      (Ctypes.Tfloat Ctypes.F64 Ctypes.noattr) Ctypes.type_int32s = triggerUB :=
  cast_out_of_range .U

theorem cast_out_of_range_N :
    sem_cast_c_mode (eff := eff) .N (Vfloat (BitVec.ofNat 64 0x41efffffffe00000))
      (Ctypes.Tfloat Ctypes.F64 Ctypes.noattr) Ctypes.type_int32s = triggerNB :=
  cast_out_of_range .N

theorem sfree_none_U :
    MemI.sfree_mode («Σ» := «Σ») .U (none, 4) =
      (cgetU (T := mem) MemI.v_mem ;;; triggerUB) := rfl

theorem sfree_none_N :
    MemI.sfree_mode («Σ» := «Σ») .N (none, 4) =
      (cgetN (T := mem) MemI.v_mem ;;; triggerNB) := rfl

/-- The public Clight step tactic also exposes an N statement step. -/
theorem step_N (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
    (f : Clight.function) :
    ITree.iter (handle_runtime_env_mode (eff := eff) genv ce publics f .N)
      (Clight.Sskip, Clight.Kstop, [], []) = Ret (none, [], Vundef) := by
  clight_step1
  simp only [bind_ret_l, ITree.on_left]

#print axioms div_zero
#print axioms cast_out_of_range_none
#print axioms cast_out_of_range
#print axioms add_three_four
#print axioms sfree_none
#print axioms ClightPlus.eval_expr_c_unfold_syntax
#print axioms ClightPlus.compile.eq_def
#print axioms ClightPlus.MemI.Mod.eq_def

-- Reject admissions or any additional computation/foundational axioms in the new API,
-- its legacy unfolding equations, the syntax unfolding equation, and every regression above.
open Lean in
run_meta do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    let .str ns base := name | continue
    unless (`ClightPlus).isPrefixOf name do continue
    let isMode := base.endsWith "_mode"
    let isLegacyEquation := base.startsWith "eq_" &&
      match ns with
      | .str ns base => env.contains (.str ns (base ++ "_mode"))
      | _ => false
    let isTest := info.isTheorem && ns == `ClightPlus.InterpreterModeTests
    if isMode || isLegacyEquation || isTest ||
        name == ``ClightPlus.eval_expr_c_unfold_syntax then
      let axioms ← collectAxioms name
      unless axioms.all (allowed.contains ·) do
        throwError "unexpected assumptions in {name}: {axioms}"
      checked := checked + 1
  logInfo m!"Checked assumptions of {checked} interpreter declarations and regression tests."

end
end ClightPlus.InterpreterModeTests
