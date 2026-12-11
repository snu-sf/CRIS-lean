/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProofMode
public import CRIS.IrisCompat.BI

/-! Proof-mode support for CRIS's discrete basic updates and tactic syntax. -/

public section

namespace CRIS

open Iris Iris.BI Iris.ProofMode

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIPlainly PROP]
  [BIBUpdatePlainly PROP] [BIAffine PROP]

@[ipm_backtrack]
instance elimModal_bupd_plain_goal p io (P Q : PROP) [Plain Q] :
    ElimModal True p io false iprop(|==> P) P Q Q where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    bupd_frame_right.trans <| (BIUpdate.mono wand_elim_right).trans bupd_elim_plain

@[ipm_backtrack]
instance elimModal_bupd_plain p io (P Q : PROP) [Plain P] :
    ElimModal True p io p iprop(|==> P) P Q Q where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_mono bupd_elim_plain)).trans
    wand_elim_right

end CRIS

end

public meta section

open Lean Iris.ProofMode

macro "ipure_intro" : tactic => `(tactic| ipureintro)
macro "iemp_intro" : tactic => `(tactic| iempintro)
macro "isimpl" : tactic => `(tactic| ieval (try dsimp only))
macro "isimpl" "in" sels:(colGt selPat)+ : tactic =>
  `(tactic| ieval (try dsimp only) at $sels*)
macro "ieval" "(" t:Lean.Parser.Tactic.tacticSeq ")" "in" sels:(colGt selPat)+ : tactic =>
  `(tactic| ieval ($t) at $sels*)
macro "iunfold" hs:ident,+ "in" sels:(colGt selPat)+ : tactic =>
  `(tactic| iunfold $hs,* at $sels*)

macro "icases" colGt h:pmTerm "as" pat:icasesPat : tactic => `(tactic| icases $h with $pat)
macro "imod" colGt h:pmTerm "as" pat:icasesPat : tactic => `(tactic| imod $h with $pat)

macro "!#" : introPat => `(introPat| !>)

private def unpackWitnesses (xs : TSyntaxArray ``binderIdent) (pat : TSyntax `icasesPat) :
    MacroM (TSyntax `icasesPat) := do
  let mut parts ← xs.mapM fun x =>
    match x with
    | `(binderIdent| $id:ident) => `(icasesPatAlts| %$id:ident)
    | _ => `(icasesPatAlts| %_)
  parts := parts.push (← `(icasesPatAlts| $pat:icasesPat))
  `(icasesPat| ⟨$parts,*⟩)

macro:max "icases" colGt h:pmTerm "as" "(" xs:binderIdent+ ")" pat:icasesPat : tactic => do
  `(tactic| icases $h with $(← unpackWitnesses xs pat):icasesPat)
macro:max "imod" colGt h:pmTerm "as" "(" xs:binderIdent+ ")" pat:icasesPat : tactic => do
  `(tactic| imod $h with $(← unpackWitnesses xs pat):icasesPat)

macro "ihave" colGt pat:icasesPat " : " P:term : tactic => do
  let spec ← match (← iCasesPat.parse pat).case with
    | .pure _ => `(specPat| [-])
    | .intuitionistic _ => `(specPat| [#])
    | _ => `(specPat| [])
  `(tactic| ihave $pat : $P $$ $spec)
