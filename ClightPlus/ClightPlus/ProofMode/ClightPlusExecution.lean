module
public import ClightPlus.ProofMode.CProofMode
public meta import Lean
@[expose] public section
namespace ClightPlus
open CRIS itreeS
variable {«Σ» : GRA.{1}} {A B : Type}

-- The Clight iterator leaves on_left after a step; expose the selected branch.
instance onLeftNormS_inl (a : A) (k : A → itree (crisE.{0} «Σ») B) :
    CProgNormS (ITree.on_left (Sum.inl a) k) (k a) where
  eq := by simp only [ITree.on_left]
instance onLeftNormT_inl (a : A) (k : A → itree (crisE.{0} «Σ») B) :
    CProgNormT (ITree.on_left (Sum.inl a) k) (k a) where
  eq := by simp only [ITree.on_left]
instance onLeftNormS_inr (b : B) (k : A → itree (crisE.{0} «Σ») B) :
    CProgNormS (ITree.on_left (Sum.inr b) k) (Ret b) where
  eq := by simp only [ITree.on_left]
instance onLeftNormT_inr (b : B) (k : A → itree (crisE.{0} «Σ») B) :
    CProgNormT (ITree.on_left (Sum.inr b) k) (Ret b) where
  eq := by simp only [ITree.on_left]
end ClightPlus

open Lean Meta Elab Tactic in
elab "cProgress " tac:tacticSeq : tactic => do
  let saved ← saveState
  let before ← getGoals
  let typesBefore ← before.mapM fun g => do instantiateMVars (← g.getType)
  try
    evalTactic tac
    let after ← getGoals
    let typesAfter ← after.mapM fun g => do instantiateMVars (← g.getType)
    if typesBefore == typesAfter then
      throwError "tactic made no progress"
  catch e =>
    saved.restore
    throw e
