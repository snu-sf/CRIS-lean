module
public import ClightPlus.Verification.ClightPlusStmtSim
@[expose] public section
namespace ClightPlus.ClightCall
open CRIS itreeS Iris BI Iris.Std
variable {«Σ» : GRA.{1}}

def allowed (msk : emask.{0} «Σ») (fn : String) : Prop :=
  ∀ arg, msk _ (subevent (E := callE.{0}) (F := crisE.{0} «Σ»)
    Any.t.{0} (callE.Call fn arg)) = true

theorem scoped_imaginary scopes : img_msk (msk_scp ( «Σ» := «Σ») scopes msk_true) := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem scoped_allowed scopes fn : allowed (msk_scp («Σ» := «Σ») scopes msk_true) fn :=
  fun _ => rfl

theorem real_allowed msk fn (CALL : allowed («Σ» := «Σ») msk fn) :
    allowed (msk_real msk) fn := CALL

theorem sandbox_hoare_call msk fspo omsk fn arg
    (IMG : img_msk msk) (CALL : allowed («Σ» := «Σ») msk fn) :
    SB.sandbox msk (SModTr.HoareCall fspo omsk fn arg) =
      SModTr.HoareCall fspo omsk fn arg := by
  rcases IMG with ⟨TAKE, CHOOSE, ASSUME, RES, GUAR⟩
  unfold allowed at CALL
  cases fspo <;>
    simp only [SModTr.HoareCall, SModTr.chooseFSpec, SModTr.chooseAny,
      SModTr.takeAny, SModTr.triggerCall, SModTr.triggerGuarantee, SModTr.triggerAssume,
      trigger_vis, bind_vis, SBRed.vis, SBRed.ret, bind_ret_l,
      TAKE, CHOOSE, ASSUME, GUAR, CALL, Bool.true_or, Bool.cond_true]

macro "clScoped" : tactic => `(tactic|
  first | exact ClightCall.scoped_imaginary _ | exact ClightCall.scoped_allowed _ _ |
    exact ClightCall.real_allowed _ _ (ClightCall.scoped_allowed _ _))
end ClightPlus.ClightCall
