module
public import ClightPlus.Verification.ClightPlusVariadicExampleSupport
public import ClightPlus.Verification.ClightPlusScalar
@[expose] public section
namespace ClightPlus.VariadicPointerSupport
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std Iris.ProofMode ClightStmtSim ClightMemAccess
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable [clightmemGS «Σ»]
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

theorem wsim_set_load_allowed sp msk_s msk_t l chunk p q bytes v
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (READ : readable l chunk bytes v)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    genv ce publics fn_s fn_t id ptr ptr_ty ty k_s k_t e_s e_t ls lt
    (TEMP_S : alist_find ptr ls = some p) (TEMP_T : alist_find ptr lt = some p)
    (ACCESS : Ctypes.access_mode ty = Ctypes.By_value chunk)
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    iprop(owns l p q bytes ∗ Ist ∗ (owns l p q bytes ∗ Ist -∗
      sim (∅, ∅) g _ _ RR true true
        (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
          (VariadicStmt.run genv ce publics fn_s .N none (Clight.Sskip, k_s, e_s, alist_add id v ls))) ks)
        (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
          (VariadicStmt.run genv ce publics fn_t .U none (Clight.Sskip, k_t, e_t, alist_add id v lt))) kt))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (VariadicStmt.run genv ce publics fn_s .N none
        (Clight.Sset id (Clight.Ederef (Clight.Etempvar ptr ptr_ty) ty), k_s, e_s, ls))) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (VariadicStmt.run genv ce publics fn_t .U none
        (Clight.Sset id (Clight.Ederef (Clight.Etempvar ptr ptr_ty) ty), k_t, e_t, lt))) kt) := by
  iintro ⟨CELL, IST, CONT⟩
  ihave %PTR := owns_is_ptr l p q bytes $$ CELL
  iapply VariadicStmtSim.wsim_set
    (QQ := fun vs vt => iprop(⌜vs = v ∧ vt = v⌝ ∗ owns l p q bytes ∗ Ist))
  isplitl [CELL IST]
  · rw [ClightStmt.eval_load_temp genv ce .N ptr ptr_ty ty chunk p e_s ls TEMP_S PTR ACCESS,
      ClightStmt.eval_load_temp genv ce .U ptr ptr_ty ty chunk p e_t lt TEMP_T PTR ACCESS]
    iapply wsim_load_at_allowed (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T)
      (READ := READ) (SPEC := SPEC)
    isplitl [CELL]
    · iexact CELL
    · isplitl [IST]
      · iexact IST
      · iintro POST
        isplitl []
        · ipure_intro; exact ⟨rfl, rfl⟩
        · iexact POST
  · iintro %vs %vt ⟨%EQ, CELL, IST⟩
    rcases EQ with ⟨rfl, rfl⟩
    iapply CONT
    iframe

theorem store_temp sp msk_s msk_t l chunk p bytes v stored
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.store))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.store))
    (LEN : bytes.length = size_chunk_nat chunk)
    (ALIGN : size_chunk chunk ∣ Ptrofs.unsigned l.offset)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.store)) =
      fsp_some (MemA.store_spec («Σ» := «Σ»)))
    genv ce publics fn_s fn_t ptr ptr_ty ty a k_s k_t e_s e_t ls lt
    (TEMP_S : alist_find ptr ls = some p) (TEMP_T : alist_find ptr lt = some p)
    (EVAL_S : eval_expr_c_mode (eff := crisE «Σ») genv ce e_s ls .N a = Ret v)
    (EVAL_T : eval_expr_c_mode (eff := crisE «Σ») genv ce e_t lt .U a = Ret v)
    (ACCESS : access_mode ty = By_value chunk)
    (CAST_S : sem_cast_c_mode (eff := crisE «Σ») .N v (typeof a) ty = Ret stored)
    (CAST_T : sem_cast_c_mode (eff := crisE «Σ») .U v (typeof a) ty = Ret stored)
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : VariadicStmt.result → itree (crisE «Σ») R_s)
    (kt : VariadicStmt.result → itree (crisE «Σ») R_t) :
    iprop(ClightMemAccess.owns l p 1 bytes ∗ Ist ∗
      (ClightMemAccess.owns l p 1 (encode_val chunk stored) ∗ Ist -∗
        sim (∅, ∅) g _ _ RR true true
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
            (VariadicStmt.run genv ce publics fn_s .N none (Sskip, k_s, e_s, ls))) ks)
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
            (VariadicStmt.run genv ce publics fn_t .U none (Sskip, k_t, e_t, lt))) kt))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (VariadicStmt.run genv ce publics fn_s .N none
        (Sassign (Ederef (Etempvar ptr ptr_ty) ty) a, k_s, e_s, ls))) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (VariadicStmt.run genv ce publics fn_t .U none
        (Sassign (Ederef (Etempvar ptr ptr_ty) ty) a, k_t, e_t, lt))) kt) := by
  iintro ⟨CELL, IST, CONT⟩
  ihave %PTR := ClightMemAccess.owns_is_ptr l p 1 bytes $$ CELL
  simp only [typeof] at CAST_S CAST_T
  simp only [VariadicStmt.run_assign, eval_lvalue_c_mode, _eval_lvalue_c_mode,
    eval_expr_c_mode, TEMP_S, TEMP_T, FailureMode.unwrap, bind_ret_l, PTR, if_true, typeof,
    EVAL_S, EVAL_T, CAST_S, CAST_T, assign_loc_c_mode, ACCESS, exec_bind, bind_bind]
  iapply wsim_bind (QQ := fun (_ _ : Unit) =>
    iprop(ClightMemAccess.owns l p 1 (encode_val chunk stored) ∗ Ist))
  isplitl [CELL IST]
  · iapply ClightMemAccess.wsim_store_at_allowed (IMG := IMG) (CALL_S := CALL_S)
      (CALL_T := CALL_T) (LEN := LEN) (ALIGN := ALIGN) (SPEC := SPEC)
    isplitl [CELL]
    · iexact CELL
    · isplitl [IST]
      · iexact IST
      · iintro POST; iexact POST
  · iintro %u %v POST
    cases u; cases v
    simp only [exec_tau, bind_tau]
    iapply wsim_tau_src
    iapply wsim_tau_tgt
    iapply CONT $$ POST

end
end ClightPlus.VariadicPointerSupport
