module
public import ClightPlus.Verification.ClightPlusFunction
public import ClightPlus.Verification.ClightPlusProofTactics
public import ClightPlus.ProofMode.CProofMode
@[expose] public section
namespace ClightPlus
open CRIS itreeS Lean

macro "clFoldExec" : tactic => `(tactic| try simp only [← ClightStmtSim.exec_unfold])

/-- Check entry certificates before exposing allocation, body and actual cleanup. -/
macro "clEnterFunction " fn:term:max args:term:max le:term:max : tactic => `(tactic|
  (first
    | (rw [ClightFunction.enter_no_locals (f := $fn) (args := $args) (le := $le)
          (mode := FailureMode.t.N) (IDS := by rfl) (ARGS := by rfl) (LOCALS := by rfl),
        ClightFunction.enter_no_locals (f := $fn) (args := $args) (le := $le)
          (mode := FailureMode.t.U) (IDS := by rfl) (ARGS := by rfl) (LOCALS := by rfl)])
    | (rw [ClightFunction.enter (f := $fn) (args := $args) (le := $le)
          (mode := FailureMode.t.N) (IDS := by rfl) (ARGS := by rfl),
        ClightFunction.enter (f := $fn) (args := $args) (le := $le)
          (mode := FailureMode.t.U) (IDS := by rfl) (ARGS := by rfl)])
   try simp only [ClightStmtSim.exec_bind, SRed.bind, SBRed.bind, bind_bind]
   clFoldExec))
end ClightPlus
