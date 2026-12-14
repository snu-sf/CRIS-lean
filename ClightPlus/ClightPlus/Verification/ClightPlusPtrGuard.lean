module
public import ClightPlus.Verification.ClightPlusMemAccess
@[expose] public section
namespace ClightPlus.ClightPtrGuard
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)

variable [clightmemGS «Σ»]
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

inductive witness where
  | Null
  | Live (m : metadata) (tg : tag) (q : Iris.Std.Qp) (ofs : ptrofs)
def outcome : witness → Bool
  | .Null => false
  | .Live .. => true

def testable (w : witness) (v : val) : iProp «Σ» :=
  match w with
  | .Null => iprop(⌜v = Vnullptr⌝)
  | .Live m tg q ofs => iprop(⌜(∃ b i, v = Vptr b i) ∧ weak_valid m ofs⌝ ∗
      is_alive m tg q (Val.subl v (Vptrofs ofs)))

def nonzero_live (m : metadata) (tg : tag) (q : Iris.Std.Qp) (ofs : ptrofs) (v : val) : iProp «Σ» :=
  iprop(⌜is_ptr_val v = true ∧ v ≠ Vnullptr ∧ weak_valid m ofs⌝ ∗
    is_alive m tg q (Val.subl v (Vptrofs ofs)))

theorem wsim_bool sp msk_s msk_t w v ty attr
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.non_null))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.non_null))
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.non_null)) =
      fsp_some (MemA.non_null_spec («Σ» := «Σ»)))
    (RR : retr_type «Σ» Bool Bool) ps pt :
    iprop(testable w v ∗ Ist ∗ (testable w v ∗ Ist -∗ RR (outcome w) (outcome w))) ⊢
    sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (bool_val_c_mode .N v (Tpointer ty attr)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (bool_val_c_mode .U v (Tpointer ty attr))) := by
  cases w with
  | Null =>
      simp only [outcome]
      iintro ⟨TEST, IST, POST⟩
      iunfold testable in TEST
      icases TEST with %EQ
      subst v
      simp only [bool_val_c_mode, bool_val_c_body_mode, classify_bool, typeconv,
        remove_attributes, change_attributes, Vnullptr, Archi.ptr64, ite_true,
        Int64.eq, wordEq, decide_true, Bool.not_true, exec_ret]
      iapply wsim_ret
      iapply POST
      isplitl []
      · iunfold testable
        ipure_intro; simp [Vnullptr, Archi.ptr64]
      · iexact IST
  | Live m tg q ofs =>
      simp only [outcome]
      iintro ⟨TEST, IST, POST⟩
      iunfold testable in TEST
      icases TEST with ⟨%VALID, LIVE⟩
      rcases VALID with ⟨⟨b, i, rfl⟩, VALID⟩
      simp only [bool_val_c_mode, bool_val_c_body_mode, classify_bool, typeconv,
        remove_attributes, change_attributes, Archi.ptr64, ite_true, Bool.not_true,
        Bool.false_eq_true, ite_false]
      iapply ClightExternalCall.wsim_ccall (x := (Vptr b i, m, q, tg, ofs))
        (Q := fun result => iprop(⌜result = true⌝ ∗ is_alive m tg q (Val.subl (Vptr b i) (Vptrofs ofs))))
        (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (SPEC := SPEC)
      · intro ret
        iintro ⟨%EQ, LIVE⟩
        iexists true
        isplitl []
        · ipure_intro; exact EQ
        · isplitl []
          · ipure_intro; rfl
          · iexact LIVE
      · isplitl [LIVE]
        · isplitl []
          · ipure_intro; exact ⟨rfl, VALID⟩
          · iexact LIVE
        · isplitl [IST]
          · iexact IST
          · iintro %r ⟨⟨%EQ, LIVE⟩, IST⟩
            subst r
            iapply POST
            isplitl [LIVE]
            · iunfold testable
              isplitl []
              · ipure_intro; exact ⟨⟨b, i, rfl⟩, VALID⟩
              · iexact LIVE
            · iexact IST

theorem wsim_bool_nonzero sp msk_s msk_t m tg q ofs v ty attr
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.non_null))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.non_null))
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.non_null)) =
      fsp_some (MemA.non_null_spec («Σ» := «Σ»)))
    (RR : retr_type «Σ» Bool Bool) ps pt :
    iprop(nonzero_live m tg q ofs v ∗ Ist ∗ (nonzero_live m tg q ofs v ∗ Ist -∗ RR true true)) ⊢
    sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (bool_val_c_mode .N v (Tpointer ty attr)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (bool_val_c_mode .U v (Tpointer ty attr))) := by
  iintro ⟨TEST, IST, POST⟩
  iunfold nonzero_live in TEST
  icases TEST with ⟨%FACTS, LIVE⟩
  rcases FACTS with ⟨PTR, NONZERO, VALID⟩
  cases v <;> simp only [is_ptr_val, Archi.ptr64] at PTR <;> try contradiction
  · rename_i i
    have NE : i ≠ Int64.zero := by
      intro EQ
      apply NONZERO
      simp only [Vnullptr, Archi.ptr64, ite_true, EQ]
    have EQ := Int64.eq_false i Int64.zero NE
    simp only [bool_val_c_mode, bool_val_c_body_mode, classify_bool, typeconv,
      remove_attributes, change_attributes, Archi.ptr64, ite_true, EQ, Bool.not_false, exec_ret]
    iapply wsim_ret
    iapply POST
    isplitl [LIVE]
    · iunfold nonzero_live
      isplitl []
      · ipure_intro; exact ⟨by simp [is_ptr_val, Archi.ptr64], NONZERO, VALID⟩
      · iexact LIVE
    · iexact IST
  · rename_i b i
    iapply wsim_bool (w := witness.Live m tg q ofs) (IMG := IMG) (CALL_S := CALL_S)
      (CALL_T := CALL_T) (SPEC := SPEC)
    isplitl [LIVE]
    · iunfold testable
      isplitl []
      · ipure_intro; exact ⟨⟨b, i, rfl⟩, VALID⟩
      · iexact LIVE
    · isplitl [IST]
      · iexact IST
      · iintro ⟨TEST, IST⟩
        iunfold testable in TEST
        icases TEST with ⟨_, LIVE⟩
        iunfold outcome
        iapply POST
        isplitl [LIVE]
        · iunfold nonzero_live
          isplitl []
          · ipure_intro; exact ⟨rfl, NONZERO, VALID⟩
          · iexact LIVE
        · iexact IST

theorem wsim_if_load sp msk_s msk_t l p q bytes v w
    (IMG : img_msk msk_s)
    (LOAD_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (LOAD_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (TEST_S : ClightCall.allowed msk_s (fn_name MemName.non_null))
    (TEST_T : ClightCall.allowed msk_t (fn_name MemName.non_null))
    (READ : ClightMemAccess.readable l Mptr bytes v)
    (LOAD_SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    (TEST_SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.non_null)) =
      fsp_some (MemA.non_null_spec («Σ» := «Σ»)))
    genv ce publics fn_s fn_t a ty attr yes_s yes_t no_s no_t k_s k_t e_s e_t ls lt
    (TYPE : typeof a = Tpointer ty attr)
    (EVAL_S : eval_expr_c_mode (eff := crisE «Σ») genv ce e_s ls .N a =
      FailureMode.ccall .N MemName.load (Mptr, p))
    (EVAL_T : eval_expr_c_mode (eff := crisE «Σ») genv ce e_t lt .U a =
      FailureMode.ccall .U MemName.load (Mptr, p))
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(ClightMemAccess.owns l p q bytes ∗ testable w v ∗ Ist ∗
      (ClightMemAccess.owns l p q bytes ∗ testable w v ∗ Ist -∗
        sim (∅, ∅) g _ _ RR true true
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
            (ClightStmt.run genv ce publics fn_s .N (if outcome w then yes_s else no_s, k_s, e_s, ls))) ks)
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
            (ClightStmt.run genv ce publics fn_t .U (if outcome w then yes_t else no_t, k_t, e_t, lt))) kt))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
        (ClightStmt.run genv ce publics fn_s .N (Sifthenelse a yes_s no_s, k_s, e_s, ls))) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
        (ClightStmt.run genv ce publics fn_t .U (Sifthenelse a yes_t no_t, k_t, e_t, lt))) kt) := by
  iintro ⟨CELL, TEST, IST, CONT⟩
  iapply ClightStmtSim.wsim_if (QQ := fun bs bt =>
    iprop(⌜bs = outcome w ∧ bt = outcome w⌝ ∗ ClightMemAccess.owns l p q bytes ∗ testable w v ∗ Ist))
  isplitl [CELL TEST IST]
  · rw [EVAL_S, EVAL_T, TYPE, exec_bind, exec_bind]
    iapply wsim_bind (QQ := fun vs vt =>
      iprop(⌜vs = v ∧ vt = v⌝ ∗ ClightMemAccess.owns l p q bytes ∗ testable w v ∗ Ist))
    isplitl [CELL TEST IST]
    · iapply ClightMemAccess.wsim_load_at_allowed (IMG := IMG) (CALL_S := LOAD_S)
        (CALL_T := LOAD_T) (READ := READ) (SPEC := LOAD_SPEC)
      isplitl [CELL]
      · iexact CELL
      · isplitl [IST]
        · iexact IST
        · iintro ⟨CELL, IST⟩
          isplitl []
          · ipure_intro; exact ⟨rfl, rfl⟩
          · iframe
    · iintro %vs %vt ⟨%EQ, CELL, TEST, IST⟩
      rcases EQ with ⟨rfl, rfl⟩
      iapply wsim_bool (w := w) (IMG := IMG) (CALL_S := TEST_S) (CALL_T := TEST_T) (SPEC := TEST_SPEC)
      isplitl [TEST]
      · iexact TEST
      · isplitl [IST]
        · iexact IST
        · iintro ⟨TEST, IST⟩
          isplitl []
          · ipure_intro; exact ⟨rfl, rfl⟩
          · iframe
  · iintro %bs %bt ⟨%EQ, RES⟩
    rcases EQ with ⟨rfl, rfl⟩
    iapply CONT $$ RES

theorem wsim_if_load_nonzero sp msk_s msk_t l p q bytes v m tg qv ofs
    (IMG : img_msk msk_s)
    (LOAD_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (LOAD_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (TEST_S : ClightCall.allowed msk_s (fn_name MemName.non_null))
    (TEST_T : ClightCall.allowed msk_t (fn_name MemName.non_null))
    (READ : ClightMemAccess.readable l Mptr bytes v)
    (LOAD_SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    (TEST_SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.non_null)) =
      fsp_some (MemA.non_null_spec («Σ» := «Σ»)))
    genv ce publics fn_s fn_t a ty attr yes_s yes_t no_s no_t k_s k_t e_s e_t ls lt
    (TYPE : typeof a = Tpointer ty attr)
    (EVAL_S : eval_expr_c_mode (eff := crisE «Σ») genv ce e_s ls .N a =
      FailureMode.ccall .N MemName.load (Mptr, p))
    (EVAL_T : eval_expr_c_mode (eff := crisE «Σ») genv ce e_t lt .U a =
      FailureMode.ccall .U MemName.load (Mptr, p))
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(ClightMemAccess.owns l p q bytes ∗ nonzero_live m tg qv ofs v ∗ Ist ∗
      (ClightMemAccess.owns l p q bytes ∗ nonzero_live m tg qv ofs v ∗ Ist -∗
        sim (∅, ∅) g _ _ RR true true
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
            (ClightStmt.run genv ce publics fn_s .N (if true then yes_s else no_s, k_s, e_s, ls))) ks)
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
            (ClightStmt.run genv ce publics fn_t .U (if true then yes_t else no_t, k_t, e_t, lt))) kt))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
        (ClightStmt.run genv ce publics fn_s .N (Sifthenelse a yes_s no_s, k_s, e_s, ls))) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
        (ClightStmt.run genv ce publics fn_t .U (Sifthenelse a yes_t no_t, k_t, e_t, lt))) kt) := by
  iintro ⟨CELL, TEST, IST, CONT⟩
  iapply ClightStmtSim.wsim_if (QQ := fun bs bt =>
    iprop(⌜bs = true ∧ bt = true⌝ ∗ ClightMemAccess.owns l p q bytes ∗ nonzero_live m tg qv ofs v ∗ Ist))
  isplitl [CELL TEST IST]
  · rw [EVAL_S, EVAL_T, TYPE, exec_bind, exec_bind]
    iapply wsim_bind (QQ := fun vs vt =>
      iprop(⌜vs = v ∧ vt = v⌝ ∗ ClightMemAccess.owns l p q bytes ∗ nonzero_live m tg qv ofs v ∗ Ist))
    isplitl [CELL TEST IST]
    · iapply ClightMemAccess.wsim_load_at_allowed (IMG := IMG) (CALL_S := LOAD_S)
        (CALL_T := LOAD_T) (READ := READ) (SPEC := LOAD_SPEC)
      isplitl [CELL]
      · iexact CELL
      · isplitl [IST]
        · iexact IST
        · iintro ⟨CELL, IST⟩
          isplitl []
          · ipure_intro; exact ⟨rfl, rfl⟩
          · iframe
    · iintro %vs %vt ⟨%EQ, CELL, TEST, IST⟩
      rcases EQ with ⟨rfl, rfl⟩
      iapply wsim_bool_nonzero (m := m) (tg := tg) (q := qv) (ofs := ofs) (IMG := IMG) (CALL_S := TEST_S) (CALL_T := TEST_T) (SPEC := TEST_SPEC)
      isplitl [TEST]
      · iexact TEST
      · isplitl [IST]
        · iexact IST
        · iintro ⟨TEST, IST⟩
          isplitl []
          · ipure_intro; exact ⟨rfl, rfl⟩
          · iframe
  · iintro %bs %bt ⟨%EQ, RES⟩
    rcases EQ with ⟨rfl, rfl⟩
    iapply CONT $$ RES

end
end ClightPlus.ClightPtrGuard
