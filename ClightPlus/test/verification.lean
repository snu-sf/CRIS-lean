module
public import ClightPlus.Verification.ClightPlusProofAuto
public import ClightPlus.Verification
public import ClightPlus.Verification.ClightPlusExprContext
public import ClightPlus.Verification.ClightPlusFunctionAuto
public import ClightPlus.Verification.ClightPlusAllocationTactics
public import ClightPlus.Verification.ClightPlusLegacySteps
@[expose] public section
namespace ClightPlus.VerificationTests
open CRIS itreeS Clight Ctypes Clightdefs Cop Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section

def stop : statement := Sreturn none
def purePrefix : statement := Ssequence (Sset 1 (Econst_int (Int.repr 7) tint)) stop

theorem prefix_check e le :
    ClightBlockCheck.check 3 (purePrefix, Kstop, e, le) =
      some (stop, Kstop, e, alist_add 1 (Vint (Int.repr 7)) le) := rfl

example : ClightPure.expr [] (Ebinop Olt (Econst_int Int.zero tuint)
    (Econst_int Int.one tuint) tint) = none := rfl
example : ClightBlockCheck.step (Scall none (Econst_int Int.zero tint) [], Kstop, [], []) =
    none := rfl
example : ClightBlockCheck.step (Scontinue, Kloop2 Sskip Sskip Kstop, [], []) = none := rfl

-- These are framework regressions, not ports of application proofs.
example : ClightPure.expr [] (Ederef (Econst_long Int64.zero (tptr tint)) tint) = none := rfl
example : ClightPure.expr [] (Ebinop Odiv (Econst_int Int.one tint)
    (Econst_int Int.zero tint) tint) = none := rfl
example : ClightBlockCheck.step (Sgoto 1, Kstop, [], []) = none := rfl
example : ClightBlockCheck.step (Sbreak, Kswitch Kstop, [], []) =
    some (Sskip, Kstop, [], []) := rfl
example : ClightBlockCheck.step (Scontinue, Kloop1 Sskip Sskip Kstop, [], []) =
    some (Sskip, Kloop2 Sskip Sskip Kstop, [], []) := rfl
example : ClightBlockCheck.step (Sreturn none, Kstop, [], []) = none := rfl
example : (8 : _root_.Int) ∣ 32 := by clCert
example p (PTR : is_ptr_val p = true) : decode_val Mptr (encode_val Mptr p) = p := by clCert
example p (PTR : is_ptr_val p = false) : decode_val Mptr (encode_val Mptr p) = Vundef := by clCert
example (P : Prop) (H : P) : P := by
  fail_if_success clCert
  exact H
example (p : val) : p = p := by
  fail_if_success have : is_ptr_val p = true := by clCert
  rfl


def emptyFunction : function := ⟨Ctypes.Tvoid, cc_default, [], [], [], Sreturn none⟩
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

variable [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
variable {R_s R_t : Type} (RR : retr_type.{0,0,0} «Σ» R_s R_t) (ps pt : Bool)
variable (sp_s sp_t : specmap.{0} «Σ») (msk_s msk_t : emask.{0} «Σ»)
variable (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
variable (fn_s fn_t : function) (mode_s mode_t : FailureMode.t)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "run_s" => ClightStmt.run genv ce publics fn_s mode_s
local notation "run_t" => ClightStmt.run genv ce publics fn_t mode_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist


theorem next_prefix e le
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (stop, Kstop, e, alist_add 1 (Vint (Int.repr 7)) le))) ks)
      (ITree.bind (exec_t (run_t (stop, Kstop, e, alist_add 1 (Vint (Int.repr 7)) le))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (purePrefix, Kstop, e, le))) ks)
      (ITree.bind (exec_t (run_t (purePrefix, Kstop, e, le))) kt) := by
  iintro CONT
  fail_if_success clNext 2
  clNext
  iexact CONT

set_option linter.unusedTactic false in
theorem until_prefix e le
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (stop, Kstop, e, alist_add 1 (Vint (Int.repr 7)) le))) ks)
      (ITree.bind (exec_t (run_t (stop, Kstop, e, alist_add 1 (Vint (Int.repr 7)) le))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (purePrefix, Kstop, e, le))) ks)
      (ITree.bind (exec_t (run_t (purePrefix, Kstop, e, le))) kt) := by
  iintro CONT
  clAutoSteps until stop
  fail_if_success clAutoSteps until stop
  clNext
  iexact CONT

theorem return_adapter (vs : R_s) (vt : R_t) :
    RR vs vt ⊢ sim Ep g _ _ RR ps pt (exec_s (Ret vs)) (exec_t (Ret vt)) := by
  iintro POST
  clRet
  iexact POST


theorem raw_return_adapter (vs : R_s) (vt : R_t) :
    RR vs vt ⊢ sim Ep g _ _ RR ps pt (Ret vs) (Ret vt) := by
  iintro POST
  clRet
  iexact POST

example mode p (PTR : is_ptr_val p = true) :
    cast_to_ptr_mode (eff := crisE «Σ») mode p = Ret p := by clCert

example (P : Prop) (H : ¬P) : ¬P := by
  fail_if_success clCert
  exact H


theorem tau_adapter (ts : itree (crisE «Σ») R_s) (tt : itree (crisE «Σ») R_t) :
    sim Ep g _ _ RR true true (exec_s ts) (exec_t tt) ⊢
    sim Ep g _ _ RR ps pt (exec_s (Tau ts)) (exec_t (Tau tt)) := by
  iintro CONT
  fail_if_success clTau 2
  clTau
  iexact CONT

theorem zero_taus_preserve_flags (ts : itree (crisE «Σ») R_s) (tt : itree (crisE «Σ») R_t) :
    sim Ep g _ _ RR ps pt (exec_s ts) (exec_t tt) ⊢
    sim Ep g _ _ RR ps pt (exec_s (ClightBlockCheck.taus 0 ts))
      (exec_t (ClightBlockCheck.taus 0 tt)) := by
  iintro CONT
  fail_if_success clTaus
  simp only [ClightBlockCheck.taus]
  iexact CONT

theorem asymmetric_boundary e le
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec_s (run_s (stop, Kstop, e, le))) ks)
      (ITree.bind (exec_t (run_t (purePrefix, Kstop, e, le))) kt) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec_s (run_s (stop, Kstop, e, le))) ks)
      (ITree.bind (exec_t (run_t (purePrefix, Kstop, e, le))) kt) := by
  iintro CONT
  fail_if_success clNext
  iexact CONT

theorem expression_return (v : val) (P : retr_type «Σ» val val) :
    P v v ⊢ sim Ep g _ _ P ps pt (exec_s (Ret v)) (exec_t (Ret v)) := by
  iintro POST
  clExprRet v
  iexact POST

theorem certified_set id n ks kt e_s e_t ls lt k_s k_t :
    sim Ep g R_s R_t RR true true
      (ITree.bind (exec_s (run_s (Sskip, k_s, e_s, alist_add id (Vint n) ls))) ks)
      (ITree.bind (exec_t (run_t (Sskip, k_t, e_t, alist_add id (Vint n) lt))) kt) ⊢
    sim Ep g R_s R_t RR ps pt
      (ITree.bind (exec_s (run_s (Sset id (Econst_int n tint), k_s, e_s, ls))) ks)
      (ITree.bind (exec_t (run_t (Sset id (Econst_int n tint), k_t, e_t, lt))) kt) := by
  iintro CONT
  clSetPure
  iexact CONT

theorem constant_block (id : ident) (n : int) e_s e_t :
    ClightBlock.triple (Γ := Γ) (β := β) (τ := τ) fl_s fl_t Ist g
      sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t mode_s mode_t e_s e_t
      (fun _ _ => iprop(True)) (Sset id (Econst_int n tint)) (Sset id (Econst_int n tint))
      (ClightBlock.normal (fun ls lt => iprop(⌜alist_find id ls = some (Vint n) ∧
        alist_find id lt = some (Vint n)⌝))) := by
  apply ClightTypedBlock.set_pure (value_s := fun _ => Vint n) (value_t := fun _ => Vint n)
  · intro le; rfl
  · intro le; rfl
  · intro ls lt
    iintro _
    ipure_intro
    exact ⟨alist_add_find_eq _ _ _, alist_add_find_eq _ _ _⟩

theorem function_entry_adapter :
    sim Ep g _ _ (fun _ _ => iprop(True)) ps pt
      (exec_s (ITree.bind (ClightStmt.run genv ce publics emptyFunction .N
        (emptyFunction.fn_body, Kstop, [], [])) (ClightFunction.finish ce .N [])))
      (exec_t (ITree.bind (ClightStmt.run genv ce publics emptyFunction .U
        (emptyFunction.fn_body, Kstop, [], [])) (ClightFunction.finish ce .U []))) ⊢
    sim Ep g _ _ (fun _ _ => iprop(True)) ps pt
      (exec_s (interp_function_mode genv ce publics emptyFunction (function_entry_c_mode .N) .N []))
      (exec_t (interp_function_mode genv ce publics emptyFunction (function_entry_c_mode .U) .U [])) := by
  iintro CONT
  clEnterFunction emptyFunction [] []
  iexact CONT


theorem loop_break (P : iProp «Σ») e_s e_t ls lt :
    P ⊢ sim (∅, ∅) g _ _ (ClightBlock.normal (fun _ _ => P)) false false
      (exec_s (run_s (Sloop Sbreak Sskip, Kdelim, e_s, ls)))
      (exec_t (run_t (Sloop Sbreak Sskip, Kdelim, e_t, lt))) := by
  apply ClightLoopBlock.loop (Inv := fun _ _ => P) (Inc := fun _ _ => iprop(False))
  · intro g0 Ep ps pt ls lt
    simp only [ClightStmtControl.break_delim, exec_ret]
    iintro PRE
    iapply wsim_ret
    iunfold ClightLoopBlock.phase_post
    iunfold ClightBlock.normal
    isplitl []
    · ipure_intro; exact ⟨rfl, rfl⟩
    · iexact PRE
  · intro g0 Ep ps pt ls lt
    iintro FALSE
    icases FALSE with ⟨⟩


theorem apply_block_adapter (P : ClightBlock.pre «Σ») (F : iProp «Σ»)
    s_s s_t (Q : retr_type «Σ» ClightStmt.result ClightStmt.result) e_s e_t
    (BLOCK : ClightBlock.triple (Γ := Γ) (β := β) (τ := τ) fl_s fl_t Ist g
      sp_s sp_t msk_s msk_t genv ce publics fn_s fn_t mode_s mode_t e_s e_t P s_s s_t Q)
    ls lt k_s k_t (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(P ls lt ∗ F ∗ (F -∗ ∀ xs xt, Q xs xt -∗
      sim (∅, ∅) g _ _ RR false false
        (ITree.bind (exec_s (ClightStmtControl.finish genv ce publics fn_s mode_s e_s xs k_s)) ks)
        (ITree.bind (exec_t (ClightStmtControl.finish genv ce publics fn_t mode_t e_t xt k_t)) kt))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec_s (run_s (s_s, k_s, e_s, ls))) ks)
      (ITree.bind (exec_t (run_t (s_t, k_t, e_t, lt))) kt) := by
  iintro ⟨PRE, FRAME, CONT⟩
  clApplyBlockAuto BLOCK with [PRE]
  · iexact PRE
  · iapply CONT $$ FRAME


variable [clightmemGS «Σ»]

omit [stateGS «Σ»] in
theorem borrow_restore_frame m p bytes (F : iProp «Σ») :
    iprop(points_to p m bytes 1 ∗ F) ⊢ iprop(points_to p m bytes 1 ∗ F) := by
  iintro ⟨POINTS, FRAME⟩
  clBorrowHalf POINTS as HALF CLOSE
  clRestoreHalf CLOSE HALF
  iframe

omit [stateGS «Σ»] in
theorem offset_restore_frame m p tg ql ofs q bytes (F : iProp «Σ») :
    iprop(is_alive m tg ql p ∗ points_to (Val.addl p (Vptrofs ofs)) m bytes q ∗ F) ⊢
    iprop(is_alive m tg ql p ∗ points_to (Val.addl p (Vptrofs ofs)) m bytes q ∗ F) := by
  iintro ⟨LIVE, POINTS, FRAME⟩
  ihave ⟨CELL, CLOSE⟩ := ClightPointerOps.open_offset p m tg ql ofs q bytes $$ [LIVE POINTS]
  · iframe
  · ihave ⟨LIVE, POINTS⟩ := CLOSE $$ CELL
    iframe

omit [stateGS «Σ»] in
theorem live_facts_preserve m tg q b :
    (is_alive m tg q (Vptr b Ptrofs.zero) : iProp «Σ») ⊢
    iprop(⌜m.blk = some b ∧ weak_valid m Ptrofs.zero⌝ ∗ is_alive m tg q (Vptr b Ptrofs.zero)) := by
  iintro LIVE
  clLive LIVE
  isplitl []
  · ipure_intro; assumption
  · iexact LIVE

example : ¬ ClightCall.allowed (msk := fun _ _ => false) (fn_name MemName.load) ( «Σ» := «Σ») := by
  intro H
  have BAD := H (Any.upcast ())
  cases BAD

example (Inv : ClightBlock.pre «Σ») (Post : retr_type «Σ» ClightStmt.result ClightStmt.result)
    ls lt vs vt :
    ClightLoopBlock.phase_post false Inv Post (some ct_continue, ls, vs) (some ct_continue, lt, vt) =
      iprop(False) := rfl

example ce mode le v : ClightFunction.finish (eff := crisE «Σ») ce mode [] (none, le, v) = Ret v :=
  ClightFunction.finish_return_no_locals _ _ _ _


omit [clightmemGS «Σ»] in
theorem opaque_call_adapter {X : Type} (PQ : X → (Any.t → iProp «Σ») × (Any.t → iProp «Σ»))
    (x : X) fn arg (ks : Any.t → itree (crisE «Σ») R_s) (kt : Any.t → itree (crisE «Σ») R_t) :
    iprop((PQ x).1 arg ∗ Ist ∗ (∀ ret, (PQ x).2 ret ∗ Ist -∗
      sim Ep g _ _ RR true true (ks ret) (kt ret))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (SModTr.HoareCall (fsp_some (fspec_simple PQ)) none fn arg) ks)
      (ITree.bind (SModTr.triggerCall fn arg) kt) := by
  iintro ⟨PRE, IST, CONT⟩
  cOpaqueCallS x with [PRE] as (ret) POST IST
  · iexact PRE
  · iapply CONT $$ %ret
    iframe

omit [stateGS «Σ»] in
theorem auto_readable l chunk bytes v p q (READ : ClightMemAccess.readable l chunk bytes v) :
    ClightMemAccess.owns («Σ» := «Σ») l p q bytes ⊢ ClightTypedLoad.cell chunk p v := by
  iintro OWN
  fail_if_success clApplyAuto (ClightTypedLoad.owns_cell (l := l) (q := q) (bytes := bytes)
    (READ := ?_))
  clApplyAuto (ClightTypedLoad.owns_cell (l := l) (q := q) (bytes := bytes))
  iexact OWN

theorem expression_load sp l chunk p q bytes v genv ce e_s e_t ls lt id ptr_ty ty
    (READ : ClightMemAccess.readable l chunk bytes v)
    (IMG : img_msk msk_s)
    (CS : ClightCall.allowed msk_s (fn_name MemName.load))
    (CT : ClightCall.allowed msk_t (fn_name MemName.load))
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    (TEMP_S : alist_find id ls = some p) (TEMP_T : alist_find id lt = some p)
    (PTR : is_ptr_val p = true) (ACCESS : access_mode ty = By_value chunk) :
    iprop(ClightMemAccess.owns l p q bytes ∗ Ist) ⊢
    sim Ep g _ _ (fun vs vt => iprop(⌜vs = v ∧ vt = v⌝ ∗ ClightMemAccess.owns l p q bytes ∗ Ist)) ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
        (eval_expr_c_mode genv ce e_s ls .N (Ederef (Etempvar id ptr_ty) ty)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
        (eval_expr_c_mode genv ce e_t lt .U (Ederef (Etempvar id ptr_ty) ty))) := by
  iintro ⟨CELL, IST⟩
  clLoadHead l chunk p q bytes v
  isplitl [CELL]
  · iexact CELL
  · isplitl [IST]
    · iexact IST
    · iintro ⟨CELL, IST⟩
      clExprRet v
      isplitl []
      · ipure_intro; exact ⟨rfl, rfl⟩
      · iframe


-- The inputs are intentionally used only by a rejected tactic application.
set_option linter.unusedVariables false in
theorem denied_load (l : ClightMemAccess.layout) (p v : val) (q : Iris.Std.Qp) bytes sp
    (READ : ClightMemAccess.readable l Mptr bytes v)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»))) :
    sim Ep g val val (fun _ _ => iprop(True)) ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp (fun _ _ => false)
        (ITree.bind (FailureMode.ccall .N MemName.load (Mptr, p)) Ret))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_true
        (ITree.bind (FailureMode.ccall .U MemName.load (Mptr, p)) Ret)) ⊢
    sim Ep g val val (fun _ _ => iprop(True)) ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp (fun _ _ => false)
        (ITree.bind (FailureMode.ccall .N MemName.load (Mptr, p)) Ret))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_true
        (ITree.bind (FailureMode.ccall .U MemName.load (Mptr, p)) Ret)) := by
  iintro CONT
  fail_if_success clLoadHead l Mptr p q bytes v
  iexact CONT


end
end ClightPlus.VerificationTests

open Lean in
run_meta do
  let env ← getEnv
  -- Existing ClightDecompose uses the itree extensionality axiom. No new axioms are allowed.
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound, ``itreeS.bisim_is_eq]
  let prefixes := #[
    "ClightPlus.ClightBlock.",
    "ClightPlus.ClightBlockCheck.",
    "ClightPlus.ClightBoolean.",
    "ClightPlus.ClightBuiltinCall.",
    "ClightPlus.ClightCall.",
    "ClightPlus.ClightCallEval.",
    "ClightPlus.ClightCursor.",
    "ClightPlus.ClightExprContext.",
    "ClightPlus.ClightExprSim.",
    "ClightPlus.ClightExternalCall.",
    "ClightPlus.ClightFunction.",
    "ClightPlus.ClightFunctionSim.",
    "ClightPlus.ClightLoop.",
    "ClightPlus.ClightLoopBlock.",
    "ClightPlus.ClightMemAccess.",
    "ClightPlus.ClightMemoryView.",
    "ClightPlus.ClightPointerFacts.",
    "ClightPlus.ClightPointerOps.",
    "ClightPlus.ClightProofAuto.",
    "ClightPlus.ClightPtrGuard.",
    "ClightPlus.ClightPure.",
    "ClightPlus.ClightPureSteps.",
    "ClightPlus.ClightResourceView.",
    "ClightPlus.ClightResources.",
    "ClightPlus.ClightScalar.",
    "ClightPlus.ClightStmt.",
    "ClightPlus.ClightStmtControl.",
    "ClightPlus.ClightStmtSim.",
    "ClightPlus.ClightTypedBlock.",
    "ClightPlus.ClightTypedLoad.",
    "ClightPlus.VerificationTests."]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if prefixes.any (name.toString.startsWith ·) then
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom in {name}: {ax}"
      checked := checked + 1
  logInfo m!"Checked assumptions of {checked} verification declarations."
