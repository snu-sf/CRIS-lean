module
public import ClightPlus.Verification.ClightPlusMemAccess
public import ClightPlus.Verification.ClightPlusPointerFacts
public import ClightPlus.Verification.ClightPlusProofAuto
@[expose] public section
namespace ClightPlus.ClightExprContext
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
variable (sp_s sp_t : specmap.{0} «Σ») (msk_s msk_t : emask.{0} «Σ»)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

theorem pure_value {R_s R_t : Type} (ts : itree (crisE «Σ») R_s)
    (tt : itree (crisE «Σ») R_t) vs vt (EVAL_S : ts = Ret vs) (EVAL_T : tt = Ret vt)
    (RR : retr_type «Σ» R_s R_t) ps pt :
    RR vs vt ⊢ sim Ep g _ _ RR ps pt (exec_s ts) (exec_t tt) := by
  rw [EVAL_S, EVAL_T, exec_ret, exec_ret]
  exact wsim_ret _ _ _ _ _ _ _ _ _ _ _ _

variable [clightmemGS «Σ»]
theorem load_head sp l chunk p q bytes v
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (READ : ClightMemAccess.readable l chunk bytes v)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    {R_s R_t : Type} (ts : itree (crisE «Σ») R_s) (tt : itree (crisE «Σ») R_t)
    (ks : val → itree (crisE «Σ») R_s) (kt : val → itree (crisE «Σ») R_t)
    (HEAD_S : ts = ITree.bind (FailureMode.ccall .N MemName.load (chunk, p)) ks)
    (HEAD_T : tt = ITree.bind (FailureMode.ccall .U MemName.load (chunk, p)) kt)
    (RR : retr_type «Σ» R_s R_t) ps pt :
    iprop(ClightMemAccess.owns l p q bytes ∗ Ist ∗
      (ClightMemAccess.owns l p q bytes ∗ Ist -∗ sim (∅, ∅) g _ _ RR false false
        (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (ks v))
        (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (kt v)))) ⊢
    sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s ts)
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t tt) := by
  iintro ⟨CELL, IST, CONT⟩
  rw [HEAD_S, HEAD_T, exec_bind, exec_bind]
  iapply wsim_bind (QQ := fun vs vt =>
    iprop(⌜vs = v ∧ vt = v⌝ ∗ ClightMemAccess.owns l p q bytes ∗ Ist))
  isplitl [CELL IST]
  · iapply ClightMemAccess.wsim_load_at_allowed (IMG := IMG) (CALL_S := CALL_S)
      (CALL_T := CALL_T) (READ := READ) (SPEC := SPEC)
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

/-- Expression cuts require a caller-selected result and resource footprint. -/
macro "clSetExpr " P:term:max v:term:max : tactic => `(tactic|
  iapply ClightStmtSim.wsim_set (QQ := fun vs vt => iprop(⌜vs = $v ∧ vt = $v⌝ ∗ $P)))

macro "clCallExpr " P:term:max v:term:max : tactic => `(tactic|
  iapply ClightStmtSim.wsim_call (QQ := fun vs vt => iprop(⌜vs = $v ∧ vt = $v⌝ ∗ $P)))

/-- Used only on isolated expression equalities, never on an Iris simulation goal. -/
macro "clExprLoadCertificate" : tactic => `(tactic|
  (simp only [eval_exprlist_c_mode, eval_expr_c_mode, _eval_lvalue_c_mode,
      binary_op_c_mode, typeof, bind_ret_l, FailureMode.unwrap, if_true,
      ClightPointerFacts.sem_add_ptr_zero, deref_loc_c_mode, bind_bind, *] <;> rfl))

macro "clLoadHead " l:term:max chunk:term:max p:term:max q:term:max bytes:term:max v:term:max : tactic => `(tactic|
  (_clClosedInputs (($l : ClightMemAccess.layout), ($chunk : memory_chunk), ($p : val),
      ($q : Iris.Std.Qp), ($bytes : List memval), ($v : val))
   iapply ClightExprContext.load_head (l := $l) (chunk := $chunk) (p := $p)
    (q := $q) (bytes := $bytes) (v := $v)
    (HEAD_S := by clExprLoadCertificate) (HEAD_T := by clExprLoadCertificate)
    (READ := by clCert) (IMG := by first | assumption | clScoped)
    (CALL_S := by first | assumption | clScoped)
    (CALL_T := by first | assumption | clScoped)
    (SPEC := by first | assumption | rfl)))

macro "clExprPureCertificate" : tactic => `(tactic|
  first | rfl |
    (simp only [bind_ret_l, sem_cmp_c_mode, sem_cmp_c_body_mode,
      sem_binarith_c_mode, sem_binarith_c_body_mode, sem_cast_c_mode,
      sem_cast_c_body_mode, classify_cmp, classify_binarith, binarith_type,
      classify_cast, typeconv, remove_attributes, change_attributes,
      tint, type_int32s, cast_int_int, Archi.ptr64, if_true, FailureMode.unwrap] <;> rfl))

macro "clExprRet " v:term:max : tactic => `(tactic|
  iapply ClightExprContext.pure_value (vs := $v) (vt := $v)
    (EVAL_S := by clExprPureCertificate) (EVAL_T := by clExprPureCertificate))

end
end ClightPlus.ClightExprContext
