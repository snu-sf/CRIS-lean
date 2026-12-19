module

import CRIS.Simulations.MSim.TacticsCommon

namespace CRIS

open Iris.Std

variable (fl fl' fl'' : GMap fname Nat) (k : fname) (x : Nat)

-- eassumption closes a lookup without any module or map decomposition.
example (_h : PartialMap.get? fl k = some x) :
    PartialMap.get? fl k = some x := by
  prove_inline_cond

-- The opaque extension hint must project to a subset, invoke the subset
-- branch on the smaller map, then use the lookup from that map.
example (ctx : contextuality) (_h : PartialMap.get? fl k = some x)
    (_sub : fl ⊆ fl') (_ext : ISim.fnsem_ext ctx fl' fl'') :
    PartialMap.get? fl'' k = some x := by
  prove_inline_cond

-- An inclusion can itself lead to an opaque extension. An unrelated
-- inclusion gets tried first and must be allowed to fail.
example (ctx : contextuality) (other : GMap fname Nat)
    (_h : PartialMap.get? fl k = some x) (_ext : ISim.fnsem_ext ctx fl fl')
    (_sub : fl' ⊆ fl'') (_other : other ⊆ fl'') :
    PartialMap.get? fl'' k = some x := by
  prove_inline_cond

-- A self-inclusion and a cycle provide no lookup. Neither can be reused
-- recursively to justify an unknown entry in an abstract map.
example (_sub : fl ⊆ fl') (_back : fl' ⊆ fl) (_self : fl ⊆ fl)
    (h : ∀ key, PartialMap.get? fl key = some x) :
    PartialMap.get? fl k = some x := by
  fail_if_success prove_inline_cond
  exact h k

-- The direct insert branch succeeds without inspecting the opaque tail.
example : PartialMap.get? (PartialMap.insert fl k x) k = some x := by
  prove_inline_cond

end CRIS
