module
public import ClightPlus.Verification.ClightPlusBlock
public import ClightPlus.Verification.ClightPlusPureSteps
public import ClightPlus.Verification.ClightPlusMemoryView
public meta import Lean
@[expose] public section
namespace ClightPlus
open CRIS itreeS ClightStmtSim ClightBlockCheck

/-- Finish a return while leaving its logical postcondition. -/
macro "clRet" : tactic => `(tactic|
  (try simp only [ClightStmtSim.exec_ret, itreeS.bind_ret_l]
   iapply CRIS.wsim_ret))

open Lean Elab Tactic in
/-- Consume exactly n paired Tau steps. Failure restores the original goal. -/
elab "clTau" n:(num)? : tactic => do
  let saved ← saveState
  try
    let n := n.map (·.getNat) |>.getD 1
    evalTactic (← `(tactic| try simp only [ClightStmtSim.exec_tau, itreeS.bind_tau]))
    for _ in [:n] do evalTactic (← `(tactic| iapply CRIS.wsim_tau_src))
    for _ in [:n] do evalTactic (← `(tactic| iapply CRIS.wsim_tau_tgt))
  catch e => saved.restore; throw e

/-- Positive checked Tau bundles; a zero bundle cannot establish progress. -/
macro "clTaus" : tactic => `(tactic|
  (try simp only [ClightBlockCheck.exec_taus, ClightBlockCheck.bind_taus]
   iapply ClightBlockCheck.taus_src
   iapply ClightBlockCheck.taus_tgt))

macro "clApplyBlock " rule:term : tactic => `(tactic|
  iapply ClightBlock.apply_block (BLOCK := $rule))

macro "clApplyBlock " rule:term " with " "[" hs:ident* "]" : tactic => `(tactic|
  (iapply ClightBlock.apply_block (BLOCK := $rule)
   isplitl [$hs*]))

/-- Conversion certificates are explicit pure subgoals; no loads are executed. -/
macro "clSetPure" : tactic => `(tactic|
  iapply ClightPureSteps.set (EVAL_S := by rfl) (EVAL_T := by rfl))

macro "clReturnPure" : tactic => `(tactic|
  iapply ClightPureSteps.return_value (EVAL_S := by rfl) (EVAL_T := by rfl)
    (CAST_S := by rfl) (CAST_T := by rfl))
open Lean Iris.ProofMode
/-- Borrow only the named full points-to resource; retain its linear closing wand. -/
macro "clBorrowHalf " src:ident " as " borrowed:ident close:ident : tactic => do
  let b ← `(Iris.ProofMode.icasesPatAlts| $borrowed:ident)
  let c ← `(Iris.ProofMode.icasesPatAlts| $close:ident)
  `(tactic| ihave ⟨$b, $c⟩ := ClightMemoryView.borrow_half _ _ _ $$ $src:ident)

macro "clRestoreHalf " close:ident borrowed:ident : tactic => do
  `(tactic| ihave $borrowed:ident := $close:ident $$ $borrowed:ident)

end ClightPlus
