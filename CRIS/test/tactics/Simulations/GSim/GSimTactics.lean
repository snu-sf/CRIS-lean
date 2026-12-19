/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import CRIS.Simulations.GSim.GSimTactics

namespace CRIS.Test.GSimTactics

open itreeS Paco

variable (r rg : GSimRel.{0,0,0}) (x y : Nat)
  (ks kt : Nat → itree coreE.{0} Nat)

-- The source branch changes only the source program.
example (h : gpaco7 (@_gsim.{0,0,0}) (cpn7 (@_gsim.{0,0,0})) r rg Nat Nat Eq
    smj_top smj_top (ks x) (ITree.bind (Ret y) kt)) :
    gpaco7 (@_gsim.{0,0,0}) (cpn7 (@_gsim.{0,0,0})) r rg Nat Nat Eq
      smj_top smj_top (ITree.bind (Ret x) ks) (ITree.bind (Ret y) kt) := by
  gcNormS
  exact h

-- The target branch leaves the pending source bind alone.
example (h : gpaco7 (@_gsim.{0,0,0}) (cpn7 (@_gsim.{0,0,0})) r rg Nat Nat Eq
    smj_top smj_top (ITree.bind (Ret x) ks) (kt y)) :
    gpaco7 (@_gsim.{0,0,0}) (cpn7 (@_gsim.{0,0,0})) r rg Nat Nat Eq
      smj_top smj_top (ITree.bind (Ret x) ks) (ITree.bind (Ret y) kt) := by
  gcNormT
  exact h

-- Pattern abstraction replaces all occurrences of the selected tree. The
-- first goal is the replacement equality, followed by the modified relation.
example (h : gpaco7 (@_gsim.{0,0,0}) (cpn7 (@_gsim.{0,0,0})) r rg Nat Nat Eq
    smj_top smj_top (ks x) (ks x)) :
    gpaco7 (@_gsim.{0,0,0}) (cpn7 (@_gsim.{0,0,0})) r rg Nat Nat Eq
      smj_top smj_top (ITree.bind (Ret x) ks) (ITree.bind (Ret x) ks) := by
  greplace_t
  · exact itreeS.bind_ret_l x ks
  exact h

-- Equalities with two program arguments still fail the gpaco7 head check.
example : ks x = ks x := by
  fail_if_success greplace_s
  fail_if_success greplace_t
  fail_if_success gcNormS
  fail_if_success gcNormT
  rfl

end CRIS.Test.GSimTactics
