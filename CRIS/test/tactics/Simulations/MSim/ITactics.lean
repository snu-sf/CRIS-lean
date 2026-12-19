module

import CRIS.Simulations.MSim.ITactics

namespace CRIS

open Iris Iris.Discrete BI Iris.Std itreeS

universe g rs rt

variable {sigma : GRA.{g+1}} [stateGS sigma]
variable (fls flt : GMap fname (fbody.{g} sigma))
variable (grel : isim_rel.{g,rs,rt} sigma)
variable {Rs : Type rs} {Rt : Type rt}
variable (RR : retr_type.{g,rs,rt} sigma Rs Rt)
variable (ps pt : Bool)
variable (iS : itree (crisE.{g} sigma) Rs) (iT : itree (crisE.{g} sigma) Rt)

-- The invariant is the third explicit argument of isim. It can be a compound
-- expression, and the selection must leave the continuation available.
example (P Q : iProp sigma) :
    iprop(P ∗ Q ∗ ((P ∗ Q) -∗ isim fls flt iprop(P ∗ Q) grel RR ps pt iS iT)) ⊢
      isim fls flt iprop(P ∗ Q) grel RR ps pt iS iT := by
  iintro ⟨HP, HQ, K⟩
  iIst INV with [HP HQ]
  · iframe
  iapply K
  iexact INV

-- Having a local term named Ist does not make a non-simulation goal eligible.
example (Ist : iProp sigma) : Ist ⊢ Ist := by
  iintro H
  fail_if_success iIst INV with [H]
  iexact H

end CRIS
