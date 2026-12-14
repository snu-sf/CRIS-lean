module
public import ClightPlus.ProofMode.CProofMode
@[expose] public section
namespace ClightPlus
/-! Opt-in migration names. These unfold one operation on one selected side.
They can succeed without runtime progress and must not drive repeated stepping.
-/
macro "clSubS" : tactic => `(tactic| (cShowS; simp only [sem_sub_c_mode, sem_sub_c_body_mode]; cHideS))
macro "clSubT" : tactic => `(tactic| (cShowT; simp only [sem_sub_c_mode, sem_sub_c_body_mode]; cHideT))
macro "clCastS" : tactic => `(tactic| (cShowS; simp only [sem_cast_c_mode, sem_cast_c_body_mode]; cHideS))
macro "clCastT" : tactic => `(tactic| (cShowT; simp only [sem_cast_c_mode, sem_cast_c_body_mode]; cHideT))
macro "clCmpS" : tactic => `(tactic| (cShowS; simp only [sem_cmp_c_mode, sem_cmp_c_body_mode]; cHideS))
macro "clCmpT" : tactic => `(tactic| (cShowT; simp only [sem_cmp_c_mode, sem_cmp_c_body_mode]; cHideT))
macro "clBinarithS" : tactic => `(tactic| (cShowS; simp only [sem_binarith_c_mode, sem_binarith_c_body_mode]; cHideS))
macro "clBinarithT" : tactic => `(tactic| (cShowT; simp only [sem_binarith_c_mode, sem_binarith_c_body_mode]; cHideT))
macro "clDerefS" : tactic => `(tactic| (cShowS; simp only [deref_loc_c_mode]; cHideS))
macro "clDerefT" : tactic => `(tactic| (cShowT; simp only [deref_loc_c_mode]; cHideT))

/-- Resource-local pointer normalization; never a statement step. -/
macro "clPointerZero" : tactic => `(tactic|
  simp only [Vptrofs, Archi.ptr64, if_true, Val.subl,
    Ptrofs.of_int64_to_int64, Ptrofs.sub_zero_l])
end ClightPlus
