module

public import ClightPlus.Verification.ClightPlusVariadicFunctionSim

@[expose] public section

namespace ClightPlus.VariadicFunctionCPS
open CRIS itreeS Clight Ctypes Clightdefs Iris BI Iris.Std Iris.ProofMode ClightStmtSim
noncomputable section

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Inv : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
variable (sp_s sp_t : specmap.{0} «Σ») (msk_s msk_t : emask.{0} «Σ»)
local notation "exec_s" => exec (Γ := Γ) (β := β) (τ := τ) sp_s msk_s
local notation "exec_t" => exec (Γ := Γ) (β := β) (τ := τ) sp_t msk_t
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Inv

/-- The two actual statement results have returned normally. Their temporary
maps need not agree. All ownership stays inside the supplied return relation. -/
def returned (RR : retr_type «Σ» val val) :
    retr_type «Σ» VariadicStmt.result VariadicStmt.result :=
  fun rs rt => iprop(⌜rs.1 = none ∧ rt.1 = none⌝ ∗ RR rs.2.2 rt.2.2)

theorem returned_intro (RR : retr_type «Σ» val val) ls lt vs vt :
    RR vs vt ⊢ returned RR (none,ls,vs) (none,lt,vt) := by
  iintro POST
  iunfold returned
  isplitl []
  · ipure_intro; exact ⟨rfl,rfl⟩
  · iexact POST

/-- Hoare/CPS composition at the actual C-function boundary. The premise is
an open local body simulation, not a new claim about an unproved C body.
Each client must discharge it with its checked execution lemma. Actual entry
is certified on both sides; cleanup is proved for the empty local environment.
There is no assumption that a callback, allocation or return value succeeds. -/
theorem wsim_fixed_no_locals
    (genv : GEnv.t.{0}) (ce : cp_cenv) (publics : List String)
    (fn_s fn_t : function) (mode_s mode_t : FailureMode.t)
    args_s args_t le_s le_t
    (FIXED_S : fn_s.fn_callconv.cc_vararg = none)
    (FIXED_T : fn_t.fn_callconv.cc_vararg = none)
    (ENTRY_S : Variadic.function_entry (eff := crisE «Σ») mode_s ce fn_s args_s = Ret ([],le_s))
    (ENTRY_T : Variadic.function_entry (eff := crisE «Σ») mode_t ce fn_t args_t = Ret ([],le_t))
    (RR : retr_type «Σ» val val) ps pt :
    sim Ep g _ _ (returned RR) ps pt
      (exec_s (VariadicStmt.run genv ce publics fn_s mode_s none
        (fn_s.fn_body,Kstop,[],le_s)))
      (exec_t (VariadicStmt.run genv ce publics fn_t mode_t none
        (fn_t.fn_body,Kstop,[],le_t))) ⊢
    sim Ep g _ _ RR ps pt
      (exec_s (Variadic.interp_function genv ce publics fn_s mode_s args_s))
      (exec_t (Variadic.interp_function genv ce publics fn_t mode_t args_t)) := by
  iintro BODY
  iapply VariadicFunctionSim.wsim_fixed_entry
    (FIXED_S := FIXED_S) (FIXED_T := FIXED_T) (ENTRY_S := ENTRY_S) (ENTRY_T := ENTRY_T)
  iapply wsim_bind (QQ := returned RR)
  isplitl [BODY]
  · iexact BODY
  · iintro %rs %rt RES
    iunfold returned in RES
    icases RES with ⟨%NORMAL,POST⟩
    rcases rs with ⟨cs,ls,vs⟩
    rcases rt with ⟨ct,lt,vt⟩
    dsimp only at NORMAL
    rcases NORMAL with ⟨rfl,rfl⟩
    simp only [ClightFunction.finish_return_no_locals,exec_ret]
    iapply wsim_ret
    iexact POST

end
end ClightPlus.VariadicFunctionCPS
