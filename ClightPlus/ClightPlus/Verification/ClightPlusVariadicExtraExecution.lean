module

public import ClightPlus.Verification.ClightPlusVariadicStmt
public import ClightPlus.ProofMode.CProofMode

@[expose] public section
namespace ClightPlus
open CRIS itreeS

/-!
Execution rules for the Argv and Coverage
proofs. The iterator and its frame remain those of Variadic.step. Unfolding a
non-call step reaches the existing scalar expression/memory interpreter;
Scall and Sbuiltin retain their actual variadic operations.
-/

public meta section

/-- Unfold the current step, keeping the recursive continuation behind
`VariadicStmt.resume` until its result is known. -/
macro "cvStep1" : tactic =>
  `(tactic|
    (clight_show
     clight_hide
     try simp only [VariadicStmt.resume]
     rw [VariadicStmt.run_unfold]
     try unfold Variadic.step
     try (first | unfold handle_runtime_env | unfold handle_runtime_env_mode)
     try simp only [FailureMode.fail_U, FailureMode.fail_N,
       FailureMode.unwrap_U, FailureMode.unwrap_N,
       FailureMode.ccall_U, FailureMode.ccall_N]))

macro "cvStepsS" : tactic =>
  `(tactic|
    (cShowS
     repeat (cvStep1; cStepsS)
     cShowS
     try resolve_cenv
     cHideS))

macro "cvStepsT" : tactic =>
  `(tactic|
    (cShowT
     repeat (cvStep1; cStepsT)
     cShowT
     try resolve_cenv
     cHideT))

end
end ClightPlus
