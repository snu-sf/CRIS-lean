/-
Copyright (c) 2022 Lars König. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König
-/
module

public meta import Iris.Std.Tactic
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Tactic.Util

public meta section

namespace Iris.Std
open Lean Lean.Elab.Tactic Lean.Meta

private structure ShelvedMVar where
  key : Name
  mvar : MVarId

private initialize shelvedMVarsRef : IO.Ref (Array ShelvedMVar) ← IO.mkRef #[]

private def getShelveKey : TacticM Name := do
  return (← Lean.Elab.Term.getDeclName?).getD .anonymous

private def mvarHasDecl (mvar : MVarId) : TacticM Bool := do
  return ((← getMCtx).findDecl? mvar).isSome

private def goalIsPending (goal : MVarId) : TacticM Bool := do
  return (← mvarHasDecl goal) && !(← goal.isAssignedOrDelayedAssigned)

private def cleanDeadShelvedMVars : TacticM (Array ShelvedMVar) := do
  let entries ← shelvedMVarsRef.get
  let entries ← entries.filterM fun entry => mvarHasDecl entry.mvar
  shelvedMVarsRef.set entries
  return entries

/-- Register a metavariable to be made active by a later `unshelve`.

This is intentionally defined in `Iris.Std`, not in the Iris proofmode layer.
Tactics that choose to keep metavariables out of Lean's active goal list can
call this helper, and the standalone `unshelve` tactic will expose those
metavariables as ordinary goals later in the same declaration. -/
def registerShelvedMVar (mvar : MVarId) : TacticM Unit := do
  unless (← mvar.isAssignedOrDelayedAssigned) do
    let some _ := (← getMCtx).findDecl? mvar
      | return
    let key ← getShelveKey
    let entries ← cleanDeadShelvedMVars
    unless entries.any (fun entry => entry.key == key && entry.mvar == mvar) do
      shelvedMVarsRef.set (entries.push { key, mvar })

/-- Register multiple metavariables to be made active by a later `unshelve`. -/
def registerShelvedMVars (mvars : Array MVarId) : TacticM Unit := do
  for mvar in mvars do
    registerShelvedMVar mvar

private def takeShelvedMVars : TacticM (Array ShelvedMVar) := do
  let key ← getShelveKey
  let entries ← shelvedMVarsRef.get
  let mut shelved := #[]
  let mut remaining := #[]
  for entry in entries do
    if entry.key == key then
      if ← goalIsPending entry.mvar then
        shelved := shelved.push entry
    else
      remaining := remaining.push entry
  shelvedMVarsRef.set remaining
  return shelved

private def getPendingGoals : TacticM (Array MVarId) := do
  let mut goals := #[]
  for goal in ← getGoals do
    if ← goalIsPending goal then
      goals := goals.push goal
  return goals

/-- Make previously shelved metavariables active as ordinary Lean goals. -/
def unshelveCore : TacticM Unit := do
  let shelved ← takeShelvedMVars
  if shelved.isEmpty then
    throwError "unshelve: no shelved goals"
  let goals ← getPendingGoals
  setGoals (goals.toList ++ (shelved.map (·.mvar)).toList)

elab "unshelve" : tactic => unshelveCore

end Iris.Std
