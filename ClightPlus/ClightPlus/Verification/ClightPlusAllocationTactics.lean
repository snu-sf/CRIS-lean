module
public import ClightPlus.Verification.ClightPlusOpaqueCalls
public import ClightPlus.Verification.ClightPlusFunctionSim
@[expose] public section
namespace ClightPlus
open Lean

/-- Opaque allocation protocol, with explicit precondition resource selection. -/
macro "cOpaqueSalloc " size:term " with " "[" hs:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic =>
  `(tactic| cOpaqueCallS $size with [$hs*] as ($ret) $post $ist)

macro "cOpaqueSfree" " with " "[" hs:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic =>
  `(tactic| cOpaqueCallS () with [$hs*] as ($ret) $post $ist)
end ClightPlus
