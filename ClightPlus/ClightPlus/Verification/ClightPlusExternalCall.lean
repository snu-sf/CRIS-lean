module
public import ClightPlus.Verification.ClightPlusBuiltinCall
public import ClightPlus.Verification.ClightPlusCall
public import ClightPlus.ProofMode.ClightPlusHoareCall
@[expose] public section
namespace ClightPlus.ClightExternalCall
open CRIS itreeS Clight Ctypes Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
section Evaluation
variable {eff : CRIS.iEvent.{0}} [callE.{0} -< eff] [coreE.{0} -< eff]

theorem external_body genv publics mode tys ty cc args symbol name sig ext_tys ext_ty ext_cc
    (TYPE : Tfunction ext_tys ext_ty ext_cc = Tfunction tys ty cc) :
    scall_c_body_main_mode (eff := eff) genv publics mode tys ty cc args symbol
      (Any.upcast (Gfun (Ctypes.fundef.External (F := function) (EF_external name sig)
        ext_tys ext_ty ext_cc) : globdef Clight.fundef Ctypes.type)) =
      FailureMode.ccall mode ExtCallName.external_call (name, sig, args) :=
  ClightBuiltinCall.body genv publics mode tys ty cc args symbol _ ext_tys ext_ty ext_cc TYPE

theorem internal_body genv publics mode tys ty cc args symbol fn
    (TYPE : type_of_function fn = Tfunction tys ty cc) :
    scall_c_body_main_mode (eff := eff) genv publics mode tys ty cc args symbol
      (Any.upcast (Gfun (Ctypes.fundef.Internal fn) : globdef Clight.fundef Ctypes.type)) =
      FailureMode.ccall mode (fnsig symbol (fntyp (List val) val)) args := by
  simp only [scall_c_body_main_mode, Any.upcast_downcast, FailureMode.unwrap,
    bind_ret_l, type_of_fundef, TYPE, if_true]

/-- Preserve the interpreter's order: evaluate the tail before casting the head. -/
theorem args_cons genv ce e le mode a args ty tys :
    eval_exprlist_c_mode (eff := eff) genv ce e le mode (a :: args) (Tcons ty tys) =
      (v <- eval_expr_c_mode genv ce e le mode a ;;
       vs <- eval_exprlist_c_mode genv ce e le mode args tys ;;
       v' <- sem_cast_c_mode mode v (typeof a) ty ;;
       Ret (v' :: vs)) := rfl
end Evaluation
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]


theorem exec_ccall {A R : Type} (sp : specmap «Σ») (msk : emask «Σ»)
    mode (fn : fnsig_t A R) (arg : A) :
    exec (Γ := Γ) (β := β) (τ := τ) sp msk (FailureMode.ccall mode fn arg) =
      Tau (ret <- SB.sandbox msk
        (SModTr.HoareCall (PartialMap.get? sp.1 (fname.funid (fn_name fn))) none
          (fn_name fn) (Any.upcast arg)) ;;
        exec (Γ := Γ) (β := β) (τ := τ) sp msk
          (FailureMode.unwrap mode (Any.downcast (T := R) ret))) := by
  simp only [exec, FailureMode.ccall, trigger_vis, bind_vis, SRed.vis_call,
    SBRed.tau, SBRed.bind, bind_ret_l]

variable [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

/-- A simple specification must certify that its dynamic return has the advertised type. -/
theorem wsim_ccall {A R X : Type} (fn : fnsig_t A R) (arg : A)
    (PQ : X → (Any.t.{0} → iProp «Σ») × (Any.t.{0} → iProp «Σ»))
    (x : X) (Q : R → iProp «Σ») sp msk_s msk_t
    (IMG : img_msk msk_s) (CALL_S : ClightCall.allowed msk_s (fn_name fn))
    (CALL_T : ClightCall.allowed msk_t (fn_name fn))
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name fn)) = fsp_some (fspec_simple PQ))
    (TYPED : ∀ ret, (PQ x).2 ret ⊢ iprop(∃ v : R, ⌜ret = Any.upcast v⌝ ∗ Q v))
    (RR : retr_type «Σ» R R) ps pt :
    iprop((PQ x).1 (Any.upcast arg) ∗ Ist ∗
      (∀ v, Q v ∗ Ist -∗ RR v v)) ⊢
    sim Ep g R R RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (FailureMode.ccall .N fn arg))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (FailureMode.ccall .U fn arg)) := by
  rw [exec_ccall, exec_ccall, ClightCall.sandbox_hoare_call _ _ _ _ _ IMG CALL_S]
  have EMPTY : PartialMap.get? (∅ : specmap «Σ»).1 (fname.funid (fn_name fn)) = none :=
    Iris.Std.lookup_empty
  rw [EMPTY]
  change _ ⊢ sim Ep g R R RR ps pt _
    (Tau (ITree.bind (SB.sandbox msk_t (SModTr.triggerCall (fn_name fn) (Any.upcast arg))) _))
  have CALL : SB.sandbox msk_t (SModTr.triggerCall (fn_name fn) (Any.upcast arg)) =
      SModTr.triggerCall (fn_name fn) (Any.upcast arg) := by
    unfold SModTr.triggerCall
    simp only [trigger_vis, SBRed.vis, SBRed.ret, CALL_T _, Bool.true_or, Bool.cond_true]
  rw [CALL]
  iintro ⟨PRE, IST, POST⟩
  iapply wsim_tau_src
  iapply wsim_tau_tgt
  iapply wsim_hoare_call_simple_src (PQ := PQ) (meta_arg := x) (SPEC := SPEC)
  isplitl [PRE]
  · iexact PRE
  · isplitl [IST]
    · iexact IST
    · iintro %ret ⟨RESULT, IST⟩
      ihave ⟨%v, %EQ, RESULT⟩ := TYPED ret $$ RESULT
      subst ret
      simp only [Any.upcast_downcast, FailureMode.unwrap, exec_ret]
      iapply wsim_ret
      iapply POST
      iframe

theorem wsim_global sp_s sp_t msk_s msk_t genv ce publics id idx symbol name sig ext_tys ext_ty ext_cc
    tys ty cc args_s args_t ls lt
    (VALID : valid_ident id = true)
    (ID : (CEnv.load_genvenv genv).id2blk (string_of_ident id) = some idx)
    (GD : genv[idx]? = some (symbol, Any.upcast
      (Gfun (Ctypes.fundef.External (F := function) (EF_external name sig) ext_tys ext_ty ext_cc) : globdef Clight.fundef Ctypes.type)))
    (TYPE : Tfunction ext_tys ext_ty ext_cc = Tfunction tys ty cc)
    (QA : retr_type «Σ» (List val) (List val)) (RR : retr_type «Σ» val val) ps pt :
    iprop(sim Ep g _ _ QA ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s (eval_exprlist_c_mode genv ce [] ls .N args_s tys))
      (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t (eval_exprlist_c_mode genv ce [] lt .U args_t tys)) ∗
      (∀ vs vt, QA vs vt -∗ sim (∅, ∅) g _ _ RR false false
        (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s (FailureMode.ccall .N ExtCallName.external_call (name, sig, vs)))
        (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t (FailureMode.ccall .U ExtCallName.external_call (name, sig, vt))))) ⊢
    sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
        (scall_c_mode genv ce publics .N [] ls (Evar id (Tfunction tys ty cc)) args_s))
      (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
        (scall_c_mode genv ce publics .U [] lt (Evar id (Tfunction tys ty cc)) args_t)) := by
  rw [ClightCallEval.scall_global genv ce publics .N ls id idx symbol _ tys ty cc args_s VALID ID GD,
    ClightCallEval.scall_global genv ce publics .U lt id idx symbol _ tys ty cc args_t VALID ID GD]
  simp only [exec_bind]
  iintro ⟨ARGS, CALL⟩
  iapply wsim_bind (QQ := QA)
  isplitl [ARGS]
  · iexact ARGS
  · iintro %vs %vt POST
    rw [external_body (TYPE := TYPE), external_body (TYPE := TYPE)]
    iapply CALL $$ POST

theorem wsim_internal sp_s sp_t msk_s msk_t genv ce publics id idx symbol fn
    tys ty cc args_s args_t ls lt
    (VALID : valid_ident id = true)
    (ID : (CEnv.load_genvenv genv).id2blk (string_of_ident id) = some idx)
    (GD : genv[idx]? = some (symbol, Any.upcast
      (Gfun (Ctypes.fundef.Internal fn) : globdef Clight.fundef Ctypes.type)))
    (TYPE : type_of_function fn = Tfunction tys ty cc)
    (QA : retr_type «Σ» (List val) (List val)) (RR : retr_type «Σ» val val) ps pt :
    iprop(sim Ep g _ _ QA ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s (eval_exprlist_c_mode genv ce [] ls .N args_s tys))
      (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t (eval_exprlist_c_mode genv ce [] lt .U args_t tys)) ∗
      (∀ vs vt, QA vs vt -∗ sim (∅, ∅) g _ _ RR false false
        (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s (FailureMode.ccall .N (fnsig symbol (fntyp (List val) val)) vs))
        (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t (FailureMode.ccall .U (fnsig symbol (fntyp (List val) val)) vt)))) ⊢
    sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
        (scall_c_mode genv ce publics .N [] ls (Evar id (Tfunction tys ty cc)) args_s))
      (exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
        (scall_c_mode genv ce publics .U [] lt (Evar id (Tfunction tys ty cc)) args_t)) := by
  rw [ClightCallEval.scall_global genv ce publics .N ls id idx symbol _ tys ty cc args_s VALID ID GD,
    ClightCallEval.scall_global genv ce publics .U lt id idx symbol _ tys ty cc args_t VALID ID GD]
  simp only [exec_bind]
  iintro ⟨ARGS, CALL⟩
  iapply wsim_bind (QQ := QA)
  isplitl [ARGS]
  · iexact ARGS
  · iintro %vs %vt POST
    rw [internal_body (TYPE := TYPE), internal_body (TYPE := TYPE)]
    iapply CALL $$ POST

end
end ClightPlus.ClightExternalCall
