/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.WSim
public meta import Iris.Std.DelabRule
public meta import CRIS.Lib.AList

@[expose] public section

/-! # Pretty-printing notations for MSim

Lean port of `theories/simulations/msim/SimNotations.v`.

The Coq file used long separator bars in proof-mode goals because Coq Iris's
IPM rendered the intuitionistic/spatial contexts with matching bars.  Iris-Lean
uses `⊢`-headed proof-mode displays.  The simulation delaborators below keep
the Coq file's case split over the intuitionistic/spatial context shape and over
the goal shape, but replace the Coq-only long bars by short Lean-style separator
labels such as `⊢□`, `⊢∗`, `⊢isim`, `⊢params`, and `⊢wsim`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Std Iris.ProofMode
open Lean Lean.Expr Lean.Meta Lean.PrettyPrinter.Delaborator
open Lean.PrettyPrinter.Delaborator.SubExpr
open scoped itreeS.ITreeNotations

/-! ## Map notations -/

/-- CRIS/stdpp notation for the disabled-on-conflict map union. -/
scoped infixl:65 " +# " => union_with_uwnd

/-- CRIS notation for maps whose RHS entries are wrapped in `some`. -/
scoped syntax "{[" term " # " term (" ; " term " # " term)* "]}" : term

scoped macro_rules
  | `({[ $k # $v $[ ; $ks # $vs ]* ]}) =>
      `(Iris.Std.PartialMap.ofList [($k, some $v), $[($ks, some $vs)],*])

/--
CRIS notation for maps from function names to `fspec_to_rel` entries.

Lean's `@` is also a term-level explicit-application marker, so non-atomic keys
or specifications should be parenthesized, e.g. `{[(fname.funid "f") @ fsp]}`.
-/
scoped syntax "{[" term:arg " @ " term:arg (" ; " term:arg " @ " term:arg)* "]}" : term

scoped macro_rules
  | `({[ $k @ $v $[ ; $ks @ $vs ]* ]}) =>
      `(Iris.Std.PartialMap.ofList [($k, fspec_to_rel $v), $[($ks, fspec_to_rel $vs)],*])

delab_rule union_with_uwnd
  | `($_ $m1 $m2) => `($m1 +# $m2)

delab_rule Iris.Std.PartialMap.ofList
  | `($_ [($k, some $v), $[($ks, some $vs)],*]) =>
      `({[ $k # $v $[ ; $ks # $vs ]* ]})
  | `($_ [($k, fspec_to_rel $v), $[($ks, fspec_to_rel $vs)],*]) =>
      `({[ ($k) @ ($v) $[ ; ($ks) @ ($vs) ]* ]})

public meta section

/-! ## Simulation proof-mode display -/

syntax crisISimFullBody :=
  ppDedent(ppLine "⊢isim")
  ppDedent(ppLine term:arg)
  ppDedent(ppLine)
  ppDedent(ppLine term:arg)
  ppDedent(ppLine "{" ppHardSpace term ppHardSpace "}")

syntax crisISimSepBody :=
  ppDedent(ppLine "⊢isim")
  ppDedent(ppLine term:arg " ∗ " "ISIM")

syntax crisISimWandBody :=
  ppDedent(ppLine "⊢isim")
  ppDedent(ppLine term:arg " -∗ " "ISIM")

syntax crisWSimFullBody :=
  ppDedent(ppLine "⊢params")
  ppDedent(ppLine term:arg ppHardSpace term:arg ppHardSpace term:arg
    ppHardSpace term:arg ppHardSpace term:arg)
  ppDedent(ppLine "⊢wsim")
  ppDedent(ppLine term:arg)
  ppDedent(ppLine)
  ppDedent(ppLine term:arg)
  ppDedent(ppLine "{" ppHardSpace term ppHardSpace "}")

syntax crisWSimSepBody :=
  ppDedent(ppLine "⊢wsim")
  ppDedent(ppLine term:arg " ∗ " "WSIM")

syntax crisWSimWandBody :=
  ppDedent(ppLine "⊢wsim")
  ppDedent(ppLine term:arg " -∗ " "WSIM")

syntax crisSimGoalBoth :=
  ppDedent(ppLine irisHyp)*
  ppDedent(ppLine "⊢□")
  ppDedent(ppLine irisHyp)*
  ppDedent(ppLine "⊢∗")
  (crisISimFullBody <|>
   crisISimSepBody <|>
   crisISimWandBody <|>
   crisWSimFullBody <|>
   crisWSimSepBody <|>
   crisWSimWandBody)

syntax crisSimGoalInt :=
  ppDedent(ppLine irisHyp)*
  ppDedent(ppLine "⊢□")
  (crisISimFullBody <|>
   crisISimSepBody <|>
   crisISimWandBody <|>
   crisWSimFullBody <|>
   crisWSimSepBody <|>
   crisWSimWandBody)

syntax crisSimGoalSp :=
  ppDedent(ppLine irisHyp)*
  ppDedent(ppLine "⊢∗")
  (crisISimFullBody <|>
   crisISimSepBody <|>
   crisISimWandBody <|>
   crisWSimFullBody <|>
   crisWSimSepBody <|>
   crisWSimWandBody)

syntax crisSimGoalEmpInt :=
  ppDedent(ppLine "⊢□")
  (crisISimFullBody <|>
   crisISimSepBody <|>
   crisISimWandBody <|>
   crisWSimFullBody <|>
   crisWSimSepBody <|>
   crisWSimWandBody)

syntax crisSimGoalEmpSp :=
  ppDedent(ppLine "⊢∗")
  (crisISimFullBody <|>
   crisISimSepBody <|>
   crisISimWandBody <|>
   crisWSimFullBody <|>
   crisWSimSepBody <|>
   crisWSimWandBody)

inductive EmptyContextLine where
  | int
  | sp

inductive SimGoalView where
  | isimFull
      (itrSrc itrTgt RR : Expr)
  | isimSep
      (P : Expr)
  | isimWand
      (P : Expr)
  | wsimFull
      (Ew E grel ps pt itrSrc itrTgt RR : Expr)
  | wsimSep
      (P : Expr)
  | wsimWand
      (P : Expr)

def SimGoalView.emptyContextLine : SimGoalView → EmptyContextLine
  | .isimSep .. | .isimWand .. => .int
  | _ => .sp

def delabTerm (e : Expr) : DelabM Term :=
  Lean.PrettyPrinter.delab e

def delabIPropTerm (e : Expr) : DelabM Term := do
  unpackIprop (← delabTerm e)

def matchPair? (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  guard <| e.isAppOfArity ``Prod.mk 4
  let args := e.getAppArgs
  some (args[2]!, args[3]!)

def matchISimFull? (e : Expr) : Option SimGoalView := do
  let e := e.consumeMData
  guard <| e.isAppOfArity ``isim 14
  let args := e.getAppArgs
  some <| .isimFull args[12]! args[13]! args[9]!

def matchWSimFull? (e : Expr) : Option SimGoalView := do
  let e := e.consumeMData
  guard <| e.isAppOfArity ``wsim 19
  let args := e.getAppArgs
  let (Ew, E) ← matchPair? args[10]!
  some <| .wsimFull Ew E args[11]! args[15]! args[16]!
    args[17]! args[18]! args[14]!

def matchSep? (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  guard <| e.isAppOfArity ``BIBase.sep 4
  let args := e.getAppArgs
  some (args[2]!, args[3]!)

def matchWand? (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  guard <| e.isAppOfArity ``BIBase.wand 4
  let args := e.getAppArgs
  some (args[2]!, args[3]!)

def matchSimGoal? (e : Expr) : Option SimGoalView :=
  matchISimFull? e <|> matchWSimFull? e <|>
    (do
      let (P, sim) ← matchSep? e
      if (matchISimFull? sim).isSome then
        some <| .isimSep P
      else if (matchWSimFull? sim).isSome then
        some <| .wsimSep P
      else
        none) <|>
    (do
      let (P, sim) ← matchWand? e
      if (matchISimFull? sim).isSome then
        some <| .isimWand P
      else if (matchWSimFull? sim).isSome then
        some <| .wsimWand P
      else
        none)

abbrev IrisHypStx := TSyntax ``Iris.ProofMode.irisHyp

structure SimHyps where
  names : NameMap Nat := {}
  intuitionistic : Array IrisHypStx := #[]
  spatial : Array IrisHypStx := #[]

partial def delabSimHypotheses {u prop bi s}
    (hyps : @Hyps u prop bi s) (acc : SimHyps) : DelabM SimHyps := do
  match hyps with
  | .emp _ => pure acc
  | .hyp _ name _ p ty _ =>
      let idx := acc.names.find? name
      let name' := match idx with
        | none => name
        | some 0 => name.appendAfter "✝"
        | some n => name.appendAfter <| "✝" ++ n.toSuperscriptString
      let nextIdx := idx.map (· + 1) |>.getD 0
      let acc := { acc with names := acc.names.insert name nextIdx }
      let ty ← delabIPropTerm ty
      if Iris.ProofMode.isTrue p then
        let stx ← `(irisHyp| □$(mkIdent name') : $ty:term)
        pure { acc with intuitionistic := acc.intuitionistic.push stx }
      else
        let stx ← `(irisHyp| ∗$(mkIdent name') : $ty:term)
        pure { acc with spatial := acc.spatial.push stx }
  | .sep _ _ _ _ lhs rhs =>
      delabSimHypotheses lhs (← delabSimHypotheses rhs acc)

def delabSimContextISimFull
    (emptyLine : EmptyContextLine)
    (intuitionistic spatial : Array IrisHypStx)
    (body : TSyntax ``crisISimFullBody) : DelabM Syntax := do
  if !intuitionistic.isEmpty && !spatial.isEmpty then
    `(crisSimGoalBoth| $intuitionistic.reverse* ⊢□
      $spatial.reverse* ⊢∗ $body:crisISimFullBody)
  else if !intuitionistic.isEmpty then
    `(crisSimGoalInt| $intuitionistic.reverse* ⊢□ $body:crisISimFullBody)
  else if !spatial.isEmpty then
    `(crisSimGoalSp| $spatial.reverse* ⊢∗ $body:crisISimFullBody)
  else
    match emptyLine with
    | .int => `(crisSimGoalEmpInt| ⊢□ $body:crisISimFullBody)
    | .sp => `(crisSimGoalEmpSp| ⊢∗ $body:crisISimFullBody)

def delabSimContextISimSep
    (emptyLine : EmptyContextLine)
    (intuitionistic spatial : Array IrisHypStx)
    (body : TSyntax ``crisISimSepBody) : DelabM Syntax := do
  if !intuitionistic.isEmpty && !spatial.isEmpty then
    `(crisSimGoalBoth| $intuitionistic.reverse* ⊢□
      $spatial.reverse* ⊢∗ $body:crisISimSepBody)
  else if !intuitionistic.isEmpty then
    `(crisSimGoalInt| $intuitionistic.reverse* ⊢□ $body:crisISimSepBody)
  else if !spatial.isEmpty then
    `(crisSimGoalSp| $spatial.reverse* ⊢∗ $body:crisISimSepBody)
  else
    match emptyLine with
    | .int => `(crisSimGoalEmpInt| ⊢□ $body:crisISimSepBody)
    | .sp => `(crisSimGoalEmpSp| ⊢∗ $body:crisISimSepBody)

def delabSimContextISimWand
    (emptyLine : EmptyContextLine)
    (intuitionistic spatial : Array IrisHypStx)
    (body : TSyntax ``crisISimWandBody) : DelabM Syntax := do
  if !intuitionistic.isEmpty && !spatial.isEmpty then
    `(crisSimGoalBoth| $intuitionistic.reverse* ⊢□
      $spatial.reverse* ⊢∗ $body:crisISimWandBody)
  else if !intuitionistic.isEmpty then
    `(crisSimGoalInt| $intuitionistic.reverse* ⊢□ $body:crisISimWandBody)
  else if !spatial.isEmpty then
    `(crisSimGoalSp| $spatial.reverse* ⊢∗ $body:crisISimWandBody)
  else
    match emptyLine with
    | .int => `(crisSimGoalEmpInt| ⊢□ $body:crisISimWandBody)
    | .sp => `(crisSimGoalEmpSp| ⊢∗ $body:crisISimWandBody)

def delabSimContextWSimFull
    (emptyLine : EmptyContextLine)
    (intuitionistic spatial : Array IrisHypStx)
    (body : TSyntax ``crisWSimFullBody) : DelabM Syntax := do
  if !intuitionistic.isEmpty && !spatial.isEmpty then
    `(crisSimGoalBoth| $intuitionistic.reverse* ⊢□
      $spatial.reverse* ⊢∗ $body:crisWSimFullBody)
  else if !intuitionistic.isEmpty then
    `(crisSimGoalInt| $intuitionistic.reverse* ⊢□ $body:crisWSimFullBody)
  else if !spatial.isEmpty then
    `(crisSimGoalSp| $spatial.reverse* ⊢∗ $body:crisWSimFullBody)
  else
    match emptyLine with
    | .int => `(crisSimGoalEmpInt| ⊢□ $body:crisWSimFullBody)
    | .sp => `(crisSimGoalEmpSp| ⊢∗ $body:crisWSimFullBody)

def delabSimContextWSimSep
    (emptyLine : EmptyContextLine)
    (intuitionistic spatial : Array IrisHypStx)
    (body : TSyntax ``crisWSimSepBody) : DelabM Syntax := do
  if !intuitionistic.isEmpty && !spatial.isEmpty then
    `(crisSimGoalBoth| $intuitionistic.reverse* ⊢□
      $spatial.reverse* ⊢∗ $body:crisWSimSepBody)
  else if !intuitionistic.isEmpty then
    `(crisSimGoalInt| $intuitionistic.reverse* ⊢□ $body:crisWSimSepBody)
  else if !spatial.isEmpty then
    `(crisSimGoalSp| $spatial.reverse* ⊢∗ $body:crisWSimSepBody)
  else
    match emptyLine with
    | .int => `(crisSimGoalEmpInt| ⊢□ $body:crisWSimSepBody)
    | .sp => `(crisSimGoalEmpSp| ⊢∗ $body:crisWSimSepBody)

def delabSimContextWSimWand
    (emptyLine : EmptyContextLine)
    (intuitionistic spatial : Array IrisHypStx)
    (body : TSyntax ``crisWSimWandBody) : DelabM Syntax := do
  if !intuitionistic.isEmpty && !spatial.isEmpty then
    `(crisSimGoalBoth| $intuitionistic.reverse* ⊢□
      $spatial.reverse* ⊢∗ $body:crisWSimWandBody)
  else if !intuitionistic.isEmpty then
    `(crisSimGoalInt| $intuitionistic.reverse* ⊢□ $body:crisWSimWandBody)
  else if !spatial.isEmpty then
    `(crisSimGoalSp| $spatial.reverse* ⊢∗ $body:crisWSimWandBody)
  else
    match emptyLine with
    | .int => `(crisSimGoalEmpInt| ⊢□ $body:crisWSimWandBody)
    | .sp => `(crisSimGoalEmpSp| ⊢∗ $body:crisWSimWandBody)

def delabSimGoal
    (view : SimGoalView)
    (intuitionistic spatial : Array IrisHypStx) : DelabM Syntax := do
  match view with
  | .isimFull itrSrc itrTgt RR => do
      let itrSrc ← delabTerm itrSrc
      let itrTgt ← delabTerm itrTgt
      let RR ← delabTerm RR
      let body ←
        `(crisISimFullBody| ⊢isim $itrSrc:term $itrTgt:term { $RR:term })
      delabSimContextISimFull view.emptyContextLine intuitionistic spatial body
  | .isimSep P => do
      let P ← delabIPropTerm P
      let body ←
        `(crisISimSepBody| ⊢isim $P:term ∗ ISIM)
      delabSimContextISimSep view.emptyContextLine intuitionistic spatial body
  | .isimWand P => do
      let P ← delabIPropTerm P
      let body ←
        `(crisISimWandBody| ⊢isim $P:term -∗ ISIM)
      delabSimContextISimWand view.emptyContextLine intuitionistic spatial body
  | .wsimFull Ew E grel ps pt itrSrc itrTgt RR => do
      let ewStx ← delabTerm Ew
      let eStx ← delabTerm E
      let grelStx ← delabTerm grel
      let psStx ← delabTerm ps
      let ptStx ← delabTerm pt
      let itrSrc ← delabTerm itrSrc
      let itrTgt ← delabTerm itrTgt
      let RR ← delabTerm RR
      let body ←
        `(crisWSimFullBody| ⊢params
          $ewStx:term $eStx:term $grelStx:term $psStx:term $ptStx:term
          ⊢wsim $itrSrc:term $itrTgt:term { $RR:term })
      delabSimContextWSimFull view.emptyContextLine intuitionistic spatial body
  | .wsimSep P => do
      let P ← delabIPropTerm P
      let body ←
        `(crisWSimSepBody| ⊢wsim $P:term ∗ WSIM)
      delabSimContextWSimSep view.emptyContextLine intuitionistic spatial body
  | .wsimWand P => do
      let P ← delabIPropTerm P
      let body ←
        `(crisWSimWandBody| ⊢wsim $P:term -∗ WSIM)
      delabSimContextWSimWand view.emptyContextLine intuitionistic spatial body

@[delab app.Iris.ProofMode.Entails']
def delabCrisSimGoal : Delab := do
  let expr ← instantiateMVars <| ← getExpr
  let some { hyps, goal, .. } := parseIrisGoal? expr | failure
  let some view := matchSimGoal? goal | failure
  let hyps ← delabSimHypotheses hyps {}
  return ⟨← delabSimGoal view hyps.intuitionistic hyps.spatial⟩

end

end CRIS
