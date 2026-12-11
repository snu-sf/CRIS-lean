/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.ProofMode.BiEnrichedProset

namespace CRIS.ProofMode.Test

open Iris Iris.BI CRIS

/- The BiProset resources share Iris's proof-state display, but use `⊗` to
distinguish them from ordinary spatial (`∗`) hypotheses. -/

/-- trace: PROP : Type u_1
inst✝ : BI PROP
X : BiProset PROP
x y : X.proset_ob
⊢
  ∗_Hemp : emp
  ⊗HX : x
  ⊗HY : y
  ⊢ X.proset_tensor x y -/
#guard_msgs (whitespace := lax) in
example [BI PROP] (X : BiProset PROP) (x y : X) :
    (emp : PROP) ⊢ X.proset_hom (X.proset_tensor x y)
      (X.proset_tensor x y) := by
  iintro _Hemp
  jIntros (X) ⟨HX, HY⟩
  trace_state
  jFrame

end CRIS.ProofMode.Test
