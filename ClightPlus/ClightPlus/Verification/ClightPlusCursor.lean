module
public import ClightPlus.Verification.ClightPlusPure
public import ClightPlus.Verification.ClightPlusBlockCheck
@[expose] public section
namespace ClightPlus.ClightCursor
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]
def advance count cursor ty attr delta := Ssequence
  (Sset count (Ebinop Osub (Etempvar count tint) (Econst_int delta tint) tint))
  (Sset cursor (Ebinop Oadd (Etempvar cursor (Tpointer ty attr))
    (Econst_int delta tint) (Tpointer ty attr)))
def next (ce : cp_cenv) (le : cp_tenv) (count cursor : ident) (ty : Ctypes.type)
    (b : block) (ofs : ptrofs) (n delta : int) : cp_tenv :=
  alist_add cursor (Vptr b (Ptrofs.add ofs
    (Ptrofs.mul (Ptrofs.repr (sizeof ce ty)) (Ptrofs.of_ints delta))))
    (alist_add count (Vint (Int.sub n delta)) le)
theorem run_advance genv ce publics fn mode e le k count cursor ty attr delta b ofs n
    (DIFF : cursor ≠ count) (COUNT : alist_find count le = some (Vint n))
    (CURSOR : alist_find cursor le = some (Vptr b ofs)) :
    ClightStmt.run (eff := eff) genv ce publics fn mode
      (advance count cursor ty attr delta, k, e, le) =
    ClightBlockCheck.taus 4 (ClightStmt.run genv ce publics fn mode
      (Sskip, k, e, next ce le count cursor ty b ofs n delta)) := by
  have CURSOR' : alist_find cursor (alist_add count (Vint (Int.sub n delta)) le) =
      some (Vptr b ofs) := by rw [alist_add_find_neq cursor count le _ DIFF, CURSOR]
  simp only [advance, ClightStmt.run_seq, ClightStmt.run_set,
    ClightPure.temp_int_sub genv ce e le mode count n delta COUNT, bind_ret_l,
    ClightStmt.run_skip_seq,
    ClightPure.temp_ptr_add genv ce e _ mode cursor b ofs delta ty attr CURSOR']
  rfl

end
end ClightPlus.ClightCursor
