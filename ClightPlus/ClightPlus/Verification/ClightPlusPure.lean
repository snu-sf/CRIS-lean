module

public import ClightPlus.Verification.ClightPlusStmt

@[expose] public section

namespace ClightPlus.ClightPure
open CRIS itreeS Clight Ctypes Cop Clightdefs
open scoped itreeS.ITreeNotations
noncomputable section
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

macro "int_arith" : tactic => `(tactic|
  simp only [sem_add_c_mode, sem_add_c_body_mode, sem_sub_c_mode, sem_sub_c_body_mode,
    sem_cmp_c_mode, sem_cmp_c_body_mode, sem_binarith_c_mode, sem_cast_c_mode,
    sem_cast_c_body_mode, classify_add, classify_sub, classify_cmp, classify_binarith,
    binarith_type, classify_cast, tint, type_int32s, cast_int_int, typeconv,
    remove_attributes, change_attributes, Archi.ptr64, ite_true, bind_ret_l,
    sem_binarith_c_body_mode, FailureMode.unwrap])

theorem int_add (ce : cp_cenv) mode x y :
    sem_add_c_mode (eff := eff) mode ce (Vint x) tint (Vint y) tint =
      Ret (Vint (Int.add x y)) := by int_arith

theorem int_sub (ce : cp_cenv) mode x y :
    sem_sub_c_mode (eff := eff) mode ce (Vint x) tint (Vint y) tint =
      Ret (Vint (Int.sub x y)) := by int_arith

theorem ptr_add_int (ce : cp_cenv) mode b ofs n ty attr :
    sem_add_c_mode (eff := eff) mode ce (Vptr b ofs) (Tpointer ty attr)
      (Vint n) tint = Ret (Vptr b (Ptrofs.add ofs
        (Ptrofs.mul (Ptrofs.repr (sizeof ce ty)) (Ptrofs.of_ints n)))) := by rfl

theorem int_cmp mode c x y :
    sem_cmp_c_mode (eff := eff) mode c (Vint x) tint (Vint y) tint =
      Ret (Val.of_bool (Int.cmp c x y)) := by int_arith

theorem bool_int mode n :
    bool_val_c_mode (eff := eff) mode (Vint n) tint =
      Ret (!(Int.eq n Int.zero)) := rfl

theorem cast_int mode n :
    sem_cast_c_mode (eff := eff) mode (Vint n) tint tint = Ret (Vint n) := by int_arith

theorem int_not mode x :
    unary_op_c_mode (eff := eff) mode Onotbool (Vint x) tint =
      Ret (Val.of_bool (Int.eq x Int.zero)) := by
  simp only [unary_op_c_mode, bool_int, bind_ret_l, Bool.not_not]

theorem temp_int_sub genv ce e le mode id n delta
    (TEMP : alist_find id le = some (Vint n)) :
    eval_expr_c_mode (eff := eff) genv ce e le mode
      (Ebinop Osub (Etempvar id tint) (Econst_int delta tint) tint) =
      Ret (Vint (Int.sub n delta)) := by
  simp only [eval_expr_c_mode, TEMP, FailureMode.unwrap, bind_ret_l, typeof,
    binary_op_c_mode, int_sub]

theorem temp_ptr_add genv ce e le mode id b ofs delta ty attr
    (TEMP : alist_find id le = some (Vptr b ofs)) :
    eval_expr_c_mode (eff := eff) genv ce e le mode
      (Ebinop Oadd (Etempvar id (Tpointer ty attr)) (Econst_int delta tint)
        (Tpointer ty attr)) =
      Ret (Vptr b (Ptrofs.add ofs
        (Ptrofs.mul (Ptrofs.repr (sizeof ce ty)) (Ptrofs.of_ints delta)))) := by
  simp only [eval_expr_c_mode, TEMP, FailureMode.unwrap, bind_ret_l, typeof,
    binary_op_c_mode, ptr_add_int]

/-- Partial evaluation of signed int operations; no pointer or mixed comparison. -/
def int_bin : binary_operation → val → val → Option val
  | Oadd, Vint a, Vint b => some (Vint (Int.add a b))
  | Osub, Vint a, Vint b => some (Vint (Int.sub a b))
  | Oeq, Vint a, Vint b => some (Val.of_bool (Int.cmp Ceq a b))
  | Cop.One, Vint a, Vint b => some (Val.of_bool (Int.cmp Cne a b))
  | Olt, Vint a, Vint b => some (Val.of_bool (Int.cmp Clt a b))
  | Ogt, Vint a, Vint b => some (Val.of_bool (Int.cmp Cgt a b))
  | Ole, Vint a, Vint b => some (Val.of_bool (Int.cmp Cle a b))
  | Oge, Vint a, Vint b => some (Val.of_bool (Int.cmp Cge a b))
  | _, _, _ => none

def int_un : unary_operation → val → Option val
  | Onotbool, Vint n => some (Val.of_bool (Int.eq n Int.zero))
  | _, _ => none

/-- Loads, casts, calls and unsupported arithmetic are rejected. -/
def expr (le : cp_tenv) : Clight.expr → Option val
  | Econst_int n _ => some (Vint n)
  | Econst_long n _ => some (Vlong n)
  | Etempvar id _ => alist_find id le
  | Eunop op a _ =>
      if typeof a = tint then (expr le a).bind (int_un op) else none
  | Ebinop op a b _ =>
      if typeof a = tint ∧ typeof b = tint then
        (expr le a).bind fun va => (expr le b).bind fun vb => int_bin op va vb
      else none
  | _ => none

theorem int_bin_sound ce mode op x y v (CHECK : int_bin op x y = some v) :
    binary_op_c_mode (eff := eff) mode ce op x tint y tint = Ret v := by
  unfold int_bin at CHECK
  split at CHECK <;> cases CHECK
  · exact int_add _ _ _ _
  · exact int_sub _ _ _ _
  · exact int_cmp _ _ _ _
  · exact int_cmp _ _ _ _
  · exact int_cmp _ _ _ _
  · exact int_cmp _ _ _ _
  · exact int_cmp _ _ _ _
  · exact int_cmp _ _ _ _


theorem int_un_sound mode op x v (CHECK : int_un op x = some v) :
    unary_op_c_mode (eff := eff) mode op x tint = Ret v := by
  cases op <;> cases x <;> simp only [int_un] at CHECK <;> cases CHECK
  exact int_not _ _

theorem expr_sound genv ce e le mode a v (CHECK : expr le a = some v) :
    eval_expr_c_mode (eff := eff) genv ce e le mode a = Ret v := by
  induction a generalizing v with
  | Econst_int n ty => cases CHECK; rfl
  | Econst_long n ty => cases CHECK; rfl
  | Etempvar id ty => simp only [expr] at CHECK
                      simp only [eval_expr_c_mode, CHECK, FailureMode.unwrap]
  | Eunop op a ty ih =>
      simp only [expr] at CHECK
      split at CHECK
      next TY =>
        cases E : expr le a with
        | none => simp [E] at CHECK
        | some x =>
            simp only [E, Option.bind_some] at CHECK
            simp only [eval_expr_c_mode, ih _ E, bind_ret_l, TY]
            exact int_un_sound mode op x v CHECK
      next => simp at CHECK
  | Ebinop op a b ty iha ihb =>
      simp only [expr] at CHECK
      split at CHECK
      next TY =>
        cases E1 : expr le a with
        | none => simp [E1] at CHECK
        | some x =>
            cases E2 : expr le b with
            | none => simp [E1, E2] at CHECK
            | some y =>
                simp only [E1, E2, Option.bind_some] at CHECK
                simp only [eval_expr_c_mode, iha _ E1, ihb _ E2, bind_ret_l, TY.1, TY.2]
                exact int_bin_sound ce mode op x y v CHECK
      next => simp at CHECK
  | _ => simp [expr] at CHECK

end
end ClightPlus.ClightPure
