/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import CRIS.Library.Helping.HelpingTactics

open CRIS itreeS Paco
open scoped itreeS.ITreeNotations

namespace CRIS

variable {«Σ» : GRA.{g+2}} [stateGS «Σ»]
variable {R : Type r} (lhs : itree (crisE.{g+1} «Σ») R)
variable (k : ULift.{g+2,0} Bool → itree (crisE.{g+1} «Σ») R)

-- The only matching branch must expose k false, even when k true differs.
example (h : lhs = k (ULift.up false)) :
    paco4 (@_srel «Σ») Bot4 R false lhs
      (y <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
       k y) := by
  _helpingPrehelpZero
  guard_target = lhs = k (ULift.up false)
  exact h

-- The true flag must fail before applying the branch's lemma.
example (h : paco4 (@_srel «Σ») Bot4 R true lhs
      (y <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
       k y)) :
    paco4 (@_srel «Σ») Bot4 R true lhs
      (y <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (ULift.{g+2,0} Bool) (coreE.Choose (ULift.{g+2,0} Bool)) ;;
       k y) := by
  fail_if_success _helpingPrehelpZero
  exact h

-- The right-hand side must have a syntactic bind.
example (h : paco4 (@_srel «Σ») Bot4 R false lhs lhs) :
    paco4 (@_srel «Σ») Bot4 R false lhs lhs := by
  fail_if_success _helpingPrehelpZero
  exact h

-- An incompatible bind head fails inside the committed branch.
example (h : paco4 (@_srel «Σ») Bot4 R false lhs
      (y <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (ULift.{g+2,0} Bool) (coreE.Take (ULift.{g+2,0} Bool)) ;;
       k y)) :
    paco4 (@_srel «Σ») Bot4 R false lhs
      (y <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (ULift.{g+2,0} Bool) (coreE.Take (ULift.{g+2,0} Bool)) ;;
       k y) := by
  fail_if_success _helpingPrehelpZero
  exact h

-- A non-paco4 target must not be changed.
example : True := by
  fail_if_success _helpingPrehelpZero
  trivial

end CRIS
